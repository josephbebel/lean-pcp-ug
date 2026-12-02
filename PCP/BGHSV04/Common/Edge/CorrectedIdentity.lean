import PCP.BGHSV04.Robustness.TailDistance
import PCP.Composition.Soundness
import PCP.Polynomial.SchwartzZippel

/-!
# Claim 8.3 with univariate edge residuals

This file proves Claim 8.3 of Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of
Proximity*, in the case where the evaluation points are `Fin 1 → F`. Each table read by the edge
test is replaced by a closest polynomial of degree `≤ d` on every layer
(`edgeClosestPolynomialTables_of_lineProximity`). The two edge residuals
`p₀' - edgeRule₀(a', b₀', b₁')` and `p₁' - edgeRule₁(a', b₀', b₁')` may depend on the layer, but on
each layer they are univariate polynomials of degree `≤ d`. If one of them is nonzero, the
Schwartz–Zippel bound gives that the corrected tables satisfy the edge rule with probability at
most `d / |F|` (`edgeConsistency_eventProb_le_of_univariate_identity` over all layers, and
`..._at` on one layer). Combined with the closeness of the tables, this gives the lower bound
`(1 - 41ε) / 5` on the expected edge distance
(`algebraicTestFieldView_edgeDistance_avg_ge_claim83_of_univariate_identity`), or
`(1 / l) · (1 - 41ε) / 5` when the residual is known to be nonzero on a single layer
(`algebraicTestFieldView_edgeDistance_avg_ge_claim83_at`).
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.ALMSS

noncomputable section

set_option maxHeartbeats 5000000 in
/-- If on each layer the line restrictions of the five edge tables are `8ε`-close to degree-`d`
functions, then there are corrected tables given on each layer by univariate polynomials of
degree `≤ d`, each differing from the original table with probability at most `8ε`. -/
theorem edgeClosestPolynomialTables_of_lineProximity
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l d : ℕ} [Nonempty (Fin l)] {ε : ℝ}
    (p₀ p₁ a b₀ b₁ : (Fin l × (Fin 1 → F)) → F)
    (hprox₀ : ∀ i : Fin l,
      distanceToCode
        {v : F → F | lowDegreeLineAccepts d v}
        (fun t : F => p₀ (i, fun _ => t)) ≤ 8 * ε)
    (hprox₁ : ∀ i : Fin l,
      distanceToCode
        {v : F → F | lowDegreeLineAccepts d v}
        (fun t : F => p₁ (i, fun _ => t)) ≤ 8 * ε)
    (hproxa : ∀ i : Fin l,
      distanceToCode
        {v : F → F | lowDegreeLineAccepts d v}
        (fun t : F => a (i, fun _ => t)) ≤ 8 * ε)
    (hproxb₀ : ∀ i : Fin l,
      distanceToCode
        {v : F → F | lowDegreeLineAccepts d v}
        (fun t : F => b₀ (i, fun _ => t)) ≤ 8 * ε)
    (hproxb₁ : ∀ i : Fin l,
      distanceToCode
        {v : F → F | lowDegreeLineAccepts d v}
        (fun t : F => b₁ (i, fun _ => t)) ≤ 8 * ε) :
    ∃ (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
      (q₀ q₁ qa qb₀ qb₁ : Fin l → Polynomial F),
      (∀ x, p₀' x = (q₀ x.1).eval (x.2 0)) ∧
      (∀ x, p₁' x = (q₁ x.1).eval (x.2 0)) ∧
      (∀ x, a' x = (qa x.1).eval (x.2 0)) ∧
      (∀ x, b₀' x = (qb₀ x.1).eval (x.2 0)) ∧
      (∀ x, b₁' x = (qb₁ x.1).eval (x.2 0)) ∧
      (∀ i, (q₀ i).natDegree ≤ d) ∧
      (∀ i, (q₁ i).natDegree ≤ d) ∧
      (∀ i, (qa i).natDegree ≤ d) ∧
      (∀ i, (qb₀ i).natDegree ≤ d) ∧
      (∀ i, (qb₁ i).natDegree ≤ d) ∧
      Probability.eventProb (fun x => p₀ x ≠ p₀' x) ≤ 8 * ε ∧
      Probability.eventProb (fun x => p₁ x ≠ p₁' x) ≤ 8 * ε ∧
      Probability.eventProb (fun x => a x ≠ a' x) ≤ 8 * ε ∧
      Probability.eventProb (fun x => b₀ x ≠ b₀' x) ≤ 8 * ε ∧
      Probability.eventProb (fun x => b₁ x ≠ b₁' x) ≤ 8 * ε := by
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t => fun _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        rfl }
  have hselect : ∀ (w : (Fin l × (Fin 1 → F)) → F),
      (∀ i : Fin l,
        distanceToCode
          {v : F → F | lowDegreeLineAccepts d v}
          (fun t : F => w (i, fun _ => t)) ≤ 8 * ε) →
      ∃ (w' : (Fin l × (Fin 1 → F)) → F) (q : Fin l → Polynomial F),
        (∀ x, w' x = (q x.1).eval (x.2 0)) ∧
        (∀ i, (q i).natDegree ≤ d) ∧
        Probability.eventProb (fun x => w x ≠ w' x) ≤ 8 * ε := by
    intro w hw
    let q : Fin l → Polynomial F := fun i =>
      bestPoly (fun t : F => w (i, fun _ => t)) d
    let w' : (Fin l × (Fin 1 → F)) → F := fun x =>
      (q x.1).eval (x.2 0)
    have hq : ∀ i, (q i).natDegree ≤ d := by
      intro i
      exact bestPoly_natDegree_le _ _
    have hfiber : ∀ i : Fin l,
        Probability.eventProb (fun x : Fin 1 → F => w (i, x) ≠ w' (i, x)) ≤ 8 * ε := by
      intro i
      have hdist := hw i
      rw [lowDegreeLineDistance_eq_bestPoly] at hdist
      rw [relativeDistance_eq_eventProb_eval_ne] at hdist
      have hdist' : Probability.eventProb (fun t : F =>
          w (i, eOne t) ≠ (q i).eval t) ≤ 8 * ε := by
        simpa [q, eOne, ne_comm] using hdist
      have htransport : Probability.eventProb (fun t : F =>
          w (i, eOne t) ≠ (q i).eval t) =
          Probability.eventProb (fun x : Fin 1 → F => w (i, x) ≠ w' (i, x)) := by
        exact Probability.eventProb_equiv eOne _ _ (fun _ => Iff.rfl)
      rw [← htransport]
      exact hdist'
    have hprod := Probability.eventProb_prod_le_of_right_fiber_bound
      (fun x : Fin l × (Fin 1 → F) => w x ≠ w' x) hfiber
    exact ⟨w', q, by intro x; rfl, hq, hprod⟩
  rcases hselect p₀ hprox₀ with ⟨p₀', q₀, hp₀, hq₀, hc₀⟩
  rcases hselect p₁ hprox₁ with ⟨p₁', q₁, hp₁, hq₁, hc₁⟩
  rcases hselect a hproxa with ⟨a', qa, hpa, hqa, hca⟩
  rcases hselect b₀ hproxb₀ with ⟨b₀', qb₀, hpb₀, hqb₀, hcb₀⟩
  rcases hselect b₁ hproxb₁ with ⟨b₁', qb₁, hpb₁, hqb₁, hcb₁⟩
  exact ⟨p₀', p₁', a', b₀', b₁', q₀, q₁, qa, qb₀, qb₁,
    hp₀, hp₁, hpa, hpb₀, hpb₁, hq₀, hq₁, hqa, hqb₀, hqb₁,
    hc₀, hc₁, hca, hcb₀, hcb₁⟩

/-- Schwartz–Zippel for the edge test: if the edge residuals of the corrected tables are
univariate polynomials `q₀ i`, `q₁ i` of degree `≤ d` and, on every layer `i`, one of them is
nonzero, then over a uniform layer and point the corrected view satisfies the edge rule with
probability at most `d / |F|`. -/
theorem edgeConsistency_eventProb_le_of_univariate_identity
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l d : ℕ} [Nonempty (Fin l)]
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
    (q₀ q₁ : Fin l → Polynomial F)
    (hpoly₀ : ∀ (i : Fin l) (x : Fin 1 → F),
      (q₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hpoly₁ : ∀ (i : Fin l) (x : Fin 1 → F),
      (q₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hdeg₀ : ∀ i, (q₀ i).natDegree ≤ d)
    (hdeg₁ : ∀ i, (q₁ i).natDegree ≤ d)
    (hnonzero : ∀ i, q₀ i ≠ 0 ∨ q₁ i ≠ 0) :
    Probability.eventProb (fun x : Fin l × (Fin 1 → F) =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∈
        edgeConsistencyCode edgeRule₀ edgeRule₁ x) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
  let E : (Fin l × (Fin 1 → F)) → Prop := fun x =>
    edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∈
      edgeConsistencyCode edgeRule₀ edgeRule₁ x
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t => fun _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext i
        have hi : i = 0 := Fin.eq_zero i
        subst i
        rfl }
  have hfiber : ∀ i : Fin l,
      Probability.eventProb (fun x : Fin 1 → F => E (i, x)) ≤
        (d : ℝ) / (Fintype.card F : ℝ) := by
    intro i
    rcases hnonzero i with hq₀ | hq₁
    · have hroot := PCP.polynomial_zero_eventProb_le_natDegree_div_card
        (q₀ i) hq₀
      have hroot' : Probability.eventProb (fun t : F => (q₀ i).eval t = 0) ≤
          (d : ℝ) / (Fintype.card F : ℝ) :=
        hroot.trans (div_le_div_of_nonneg_right
          (by exact_mod_cast hdeg₀ i) (Nat.cast_nonneg _))
      have hmono : ∀ t : F, E (i, eOne t) →
          (q₀ i).eval t = 0 := by
        intro t ht
        have hcode : p₀' (i, eOne t) =
            edgeRule₀ (i, eOne t) (a' (i, eOne t)) (b₀' (i, eOne t))
              (b₁' (i, eOne t)) := by
          simpa [E, edgeConsistencyView, edgeConsistencyCode] using ht.1
        have hpoly := hpoly₀ i (eOne t)
        rw [hcode] at hpoly
        have ht0 : (eOne t) 0 = t := rfl
        simpa [ht0] using hpoly
      have htransport :
          Probability.eventProb (fun t : F => E (i, eOne t)) =
            Probability.eventProb (fun x : Fin 1 → F => E (i, x)) := by
        exact Probability.eventProb_equiv eOne _ _ (fun _ => Iff.rfl)
      calc
        Probability.eventProb (fun x : Fin 1 → F => E (i, x)) =
            Probability.eventProb (fun t : F => E (i, eOne t)) := htransport.symm
        _ ≤ Probability.eventProb (fun t : F => (q₀ i).eval t = 0) :=
          Probability.eventProb_mono hmono
        _ ≤ _ := hroot'
    · have hroot := PCP.polynomial_zero_eventProb_le_natDegree_div_card
        (q₁ i) hq₁
      have hroot' : Probability.eventProb (fun t : F => (q₁ i).eval t = 0) ≤
          (d : ℝ) / (Fintype.card F : ℝ) :=
        hroot.trans (div_le_div_of_nonneg_right
          (by exact_mod_cast hdeg₁ i) (Nat.cast_nonneg _))
      have hmono : ∀ t : F, E (i, eOne t) →
          (q₁ i).eval t = 0 := by
        intro t ht
        have hcode : p₁' (i, eOne t) =
            edgeRule₁ (i, eOne t) (a' (i, eOne t)) (b₀' (i, eOne t))
              (b₁' (i, eOne t)) := by
          simpa [E, edgeConsistencyView, edgeConsistencyCode] using ht.2
        have hpoly := hpoly₁ i (eOne t)
        rw [hcode] at hpoly
        have ht0 : (eOne t) 0 = t := rfl
        simpa [ht0] using hpoly
      have htransport :
          Probability.eventProb (fun t : F => E (i, eOne t)) =
            Probability.eventProb (fun x : Fin 1 → F => E (i, x)) := by
        exact Probability.eventProb_equiv eOne _ _ (fun _ => Iff.rfl)
      calc
        Probability.eventProb (fun x : Fin 1 → F => E (i, x)) =
            Probability.eventProb (fun t : F => E (i, eOne t)) := htransport.symm
        _ ≤ Probability.eventProb (fun t : F => (q₁ i).eval t = 0) :=
          Probability.eventProb_mono hmono
        _ ≤ _ := hroot'
  exact Probability.eventProb_prod_le_of_right_fiber_bound E hfiber

set_option maxHeartbeats 5000000 in
/-- The single-layer form of `edgeConsistency_eventProb_le_of_univariate_identity`: if one of the
residuals `q₀ i`, `q₁ i` on layer `i` is nonzero, the corrected view on layer `i` satisfies the edge
rule with probability at most `d / |F|`. -/
theorem edgeConsistency_eventProb_le_of_univariate_identity_at
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {l d : ℕ} [Nonempty (Fin l)]
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
    (q₀ q₁ : Fin l → Polynomial F)
    (i : Fin l)
    (hpoly₀ : ∀ (x : Fin 1 → F),
      (q₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hpoly₁ : ∀ (x : Fin 1 → F),
      (q₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hdeg₀ : (q₀ i).natDegree ≤ d)
    (hdeg₁ : (q₁ i).natDegree ≤ d)
    (hnonzero : q₀ i ≠ 0 ∨ q₁ i ≠ 0) :
    Probability.eventProb (fun x : Fin 1 → F =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
        edgeConsistencyCode edgeRule₀ edgeRule₁ (i, x)) ≤
      (d : ℝ) / (Fintype.card F : ℝ) := by
  let E : (Fin 1 → F) → Prop := fun x =>
    edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
      edgeConsistencyCode edgeRule₀ edgeRule₁ (i, x)
  let eOne : F ≃ (Fin 1 → F) :=
    { toFun := fun t => fun _ => t
      invFun := fun x => x 0
      left_inv := by
        intro t
        rfl
      right_inv := by
        intro x
        funext j
        have hj : j = 0 := Fin.eq_zero j
        subst j
        rfl }
  rcases hnonzero with hq₀ | hq₁
  · have hroot := PCP.polynomial_zero_eventProb_le_natDegree_div_card
      (q₀ i) hq₀
    have hroot' : Probability.eventProb (fun t : F => (q₀ i).eval t = 0) ≤
        (d : ℝ) / (Fintype.card F : ℝ) :=
      hroot.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast hdeg₀) (Nat.cast_nonneg _))
    have hmono : ∀ t : F, E (eOne t) → (q₀ i).eval t = 0 := by
      intro t ht
      have hcode : p₀' (i, eOne t) =
          edgeRule₀ (i, eOne t) (a' (i, eOne t)) (b₀' (i, eOne t))
            (b₁' (i, eOne t)) := by
        simpa [E, edgeConsistencyView, edgeConsistencyCode] using ht.1
      have hpoly := hpoly₀ (eOne t)
      rw [hcode] at hpoly
      have ht0 : (eOne t) 0 = t := rfl
      simpa [ht0] using hpoly
    have htransport :
        Probability.eventProb (fun t : F => E (eOne t)) =
          Probability.eventProb E := by
      exact Probability.eventProb_equiv eOne _ _ (fun _ => Iff.rfl)
    calc
      Probability.eventProb E = Probability.eventProb (fun t : F => E (eOne t)) :=
        htransport.symm
      _ ≤ Probability.eventProb (fun t : F => (q₀ i).eval t = 0) :=
        Probability.eventProb_mono hmono
      _ ≤ _ := hroot'
  · have hroot := PCP.polynomial_zero_eventProb_le_natDegree_div_card
      (q₁ i) hq₁
    have hroot' : Probability.eventProb (fun t : F => (q₁ i).eval t = 0) ≤
        (d : ℝ) / (Fintype.card F : ℝ) :=
      hroot.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast hdeg₁) (Nat.cast_nonneg _))
    have hmono : ∀ t : F, E (eOne t) → (q₁ i).eval t = 0 := by
      intro t ht
      have hcode : p₁' (i, eOne t) =
          edgeRule₁ (i, eOne t) (a' (i, eOne t)) (b₀' (i, eOne t))
            (b₁' (i, eOne t)) := by
        simpa [E, edgeConsistencyView, edgeConsistencyCode] using ht.2
      have hpoly := hpoly₁ (eOne t)
      rw [hcode] at hpoly
      have ht0 : (eOne t) 0 = t := rfl
      simpa [ht0] using hpoly
    have htransport :
        Probability.eventProb (fun t : F => E (eOne t)) =
          Probability.eventProb E := by
      exact Probability.eventProb_equiv eOne _ _ (fun _ => Iff.rfl)
    calc
      Probability.eventProb E = Probability.eventProb (fun t : F => E (eOne t)) :=
        htransport.symm
      _ ≤ Probability.eventProb (fun t : F => (q₁ i).eval t = 0) :=
        Probability.eventProb_mono hmono
      _ ≤ _ := hroot'

/-- For a nonnegative `f` on a product, `1 / |α|` times the average of the fibre `f i` is at most
the average of `f`. -/
theorem finiteProductAverage_ge_selectedFiber
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → β → ℝ) (i : α) (hf : ∀ a b, 0 ≤ f a b) :
    (1 / (Fintype.card α : ℝ)) * Probability.avg (f i) ≤
      Probability.avg (fun p : α × β => f p.1 p.2) := by
  let g : α → ℝ := fun a => Probability.avg (f a)
  have hg : ∀ a, 0 ≤ g a := by
    intro a
    exact Probability.avg_nonneg (fun b => hf a b)
  have hsum : g i ≤ ∑ a : α, g a := by
    exact Finset.single_le_sum (fun a _ => hg a) (Finset.mem_univ i)
  have hcard : (0 : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact Nat.cast_nonneg _
  rw [Probability.avg_prod_eq_avg_avg f]
  change (1 / (Fintype.card α : ℝ)) * g i ≤ Probability.avg g
  calc
    (1 / (Fintype.card α : ℝ)) * g i =
        g i / (Fintype.card α : ℝ) := by ring
    _ ≤ (∑ a : α, g a) / (Fintype.card α : ℝ) :=
      div_le_div_of_nonneg_right hsum hcard
    _ = Probability.avg g := by rfl

set_option maxHeartbeats 5000000 in
/-- Claim 8.3 on one layer `i`: if the five tables read by the edge test on layer `i` differ from
corrected tables with probability at most `8ε` each, and the corrected tables satisfy the edge
rule on layer `i` with probability at most `ε`, then the expected distance of the edge test's view
from acceptance is at least `(1 / l) · (1 - 41ε) / 5`. -/
theorem algebraicTestFieldView_edgeDistance_avg_ge_claim83_at
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ} {ε : ℝ} [Nonempty (Fin l)]
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (i : Fin l)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
    (hclose₀ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 0) ≠ p₀' (i, x)) ≤
      8 * ε)
    (hclose₁ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 1) ≠ p₁' (i, x)) ≤
      8 * ε)
    (hclose₂ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (assignmentSlot i) ≠ a' (i, x)) ≤
      8 * ε)
    (hclose₃ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (gamma₀ i x) (assignmentSlot (nextLayer i)) ≠
        b₀' (i, x)) ≤ 8 * ε)
    (hclose₄ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (gamma₁ i x) (assignmentSlot (nextLayer i)) ≠
        b₁' (i, x)) ≤ 8 * ε)
    (hidentity : Probability.eventProb (fun x : Fin 1 → F =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
        edgeConsistencyCode edgeRule₀ edgeRule₁ (i, x)) ≤ ε) :
    (1 / (Fintype.card (Fin l) : ℝ)) * ((1 - 41 * ε) / 5) ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q : edgeQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl q)))) := by
  let p₀ : (Fin 1 → F) → F := fun x =>
    bundledFieldOracle assignment constraint x (constraintSlot i 0 0)
  let p₁ : (Fin 1 → F) → F := fun x =>
    bundledFieldOracle assignment constraint x (constraintSlot i 0 1)
  let a : (Fin 1 → F) → F := fun x =>
    bundledFieldOracle assignment constraint x (assignmentSlot i)
  let b₀ : (Fin 1 → F) → F := fun x =>
    bundledFieldOracle assignment constraint (gamma₀ i x) (assignmentSlot (nextLayer i))
  let b₁ : (Fin 1 → F) → F := fun x =>
    bundledFieldOracle assignment constraint (gamma₁ i x) (assignmentSlot (nextLayer i))
  have hfixed := edgeConsistency_expectedDistance_ge_claim83
    (fun x : Fin 1 → F => edgeRule₀ (i, x))
    (fun x : Fin 1 → F => edgeRule₁ (i, x))
    p₀ p₁ a b₀ b₁
    (fun x : Fin 1 → F => p₀' (i, x))
    (fun x : Fin 1 → F => p₁' (i, x))
    (fun x : Fin 1 → F => a' (i, x))
    (fun x : Fin 1 → F => b₀' (i, x))
    (fun x : Fin 1 → F => b₁' (i, x))
    hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hidentity
  let edgeDist : (Fin l × (Fin 1 → F)) → ℝ := fun z =>
    edgeConsistencyDistance edgeRule₀ edgeRule₁
      (fun x => bundledFieldOracle assignment constraint x.2
        (constraintSlot x.1 0 0))
      (fun x => bundledFieldOracle assignment constraint x.2
        (constraintSlot x.1 0 1))
      (fun x => bundledFieldOracle assignment constraint x.2 (assignmentSlot x.1))
      (fun x => bundledFieldOracle assignment constraint (gamma₀ x.1 x.2)
        (assignmentSlot (nextLayer x.1)))
      (fun x => bundledFieldOracle assignment constraint (gamma₁ x.1 x.2)
        (assignmentSlot (nextLayer x.1))) z
  have hfixed' : (1 - 41 * ε) / 5 ≤
      Probability.avg (fun x : Fin 1 → F => edgeDist (i, x)) := by
    simpa [p₀, p₁, a, b₀, b₁, edgeDist, edgeConsistencyDistance,
      edgeConsistencyCode, edgeConsistencyView] using hfixed
  have hweighted := mul_le_mul_of_nonneg_left hfixed'
    (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card (Fin l) : ℝ))
  have hnonneg : ∀ j x, 0 ≤ edgeDist (j, x) := by
    intro j x
    exact distanceToCode_nonneg _ _
  have hfiber := finiteProductAverage_ge_selectedFiber
    (fun j x => edgeDist (j, x)) i hnonneg
  have htransport :
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q : edgeQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl q)))) =
        Probability.avg edgeDist := by
    simpa [edgeDist] using
      (algebraicTestFieldView_edgeDistance_avg_eq assignment constraint direction pivot nodes
        nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁)
  calc
    _ ≤ (1 / (Fintype.card (Fin l) : ℝ)) *
        Probability.avg (fun x : Fin 1 → F => edgeDist (i, x)) := hweighted
    _ ≤ Probability.avg (fun z : Fin l × (Fin 1 → F) => edgeDist z) := hfiber
    _ = _ := htransport.symm

set_option maxHeartbeats 5000000 in
/-- Claim 8.3 with univariate residuals: if the five edge tables are `8ε`-close to corrected
tables whose residuals are univariate polynomials of degree `≤ d`, one of which is nonzero on
every layer, and `d / |F| ≤ ε`, then the expected distance of the edge test's view from acceptance
is at least `(1 - 41ε) / 5`. -/
theorem algebraicTestFieldView_edgeDistance_avg_ge_claim83_of_univariate_identity
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ} [Nonempty (Fin l)]
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin 1 → F)) → F → F → F → F)
    (p₀' p₁' a' b₀' b₁' : (Fin l × (Fin 1 → F)) → F)
    (q₀ q₁ : Fin l → Polynomial F)
    (hclose₀ : Probability.eventProb (fun x : Fin l × (Fin 1 → F) =>
      bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin 2) 0) ≠ p₀' x) ≤ 8 * ε)
    (hclose₁ : Probability.eventProb (fun x : Fin l × (Fin 1 → F) =>
      bundledFieldOracle assignment constraint x.2
          (constraintSlot x.1 (0 : Fin 2) 1) ≠ p₁' x) ≤ 8 * ε)
    (hclose₂ : Probability.eventProb (fun x : Fin l × (Fin 1 → F) =>
      bundledFieldOracle assignment constraint x.2 (assignmentSlot x.1) ≠ a' x) ≤ 8 * ε)
    (hclose₃ : Probability.eventProb (fun x : Fin l × (Fin 1 → F) =>
      bundledFieldOracle assignment constraint (gamma₀ x.1 x.2)
          (assignmentSlot (nextLayer x.1)) ≠ b₀' x) ≤ 8 * ε)
    (hclose₄ : Probability.eventProb (fun x : Fin l × (Fin 1 → F) =>
      bundledFieldOracle assignment constraint (gamma₁ x.1 x.2)
          (assignmentSlot (nextLayer x.1)) ≠ b₁' x) ≤ 8 * ε)
    (hpoly₀ : ∀ (i : Fin l) (x : Fin 1 → F),
      (q₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hpoly₁ : ∀ (i : Fin l) (x : Fin 1 → F),
      (q₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x) (a' (i, x)) (b₀' (i, x)) (b₁' (i, x)))
    (hdeg₀ : ∀ i, (q₀ i).natDegree ≤ d)
    (hdeg₁ : ∀ i, (q₁ i).natDegree ≤ d)
    (hnonzero : ∀ i, q₀ i ≠ 0 ∨ q₁ i ≠ 0)
    (hdegree : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    (1 - 41 * ε) / 5 ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          {view : edgeQuerySlot F l → F |
            algebraicEdgeAccepts pivot edgeRule₀ edgeRule₁ r view}
          (fun q : edgeQuerySlot F l =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl q)))) := by
  let i₀ : Fin l := Classical.choice (inferInstance : Nonempty (Fin l))
  let : Nonempty (edgeQuerySlot F l) := ⟨(i₀, 0, 0)⟩
  have hidentity : Probability.eventProb (fun x : Fin l × (Fin 1 → F) =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' x ∈
        edgeConsistencyCode edgeRule₀ edgeRule₁ x) ≤ ε := by
    exact (edgeConsistency_eventProb_le_of_univariate_identity
      edgeRule₀ edgeRule₁ p₀' p₁' a' b₀' b₁' q₀ q₁
      hpoly₀ hpoly₁ hdeg₀ hdeg₁ hnonzero).trans hdegree
  exact algebraicTestFieldView_edgeDistance_avg_ge_claim83
    assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁
    edgeRule₀ edgeRule₁ p₀' p₁' a' b₀' b₁'
    hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hidentity

end

end
end PCP.BGHSV04
