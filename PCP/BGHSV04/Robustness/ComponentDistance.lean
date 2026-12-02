import PCP.BGHSV04.Bundle.Physical.FieldDistance
import PCP.BGHSV04.Common.Identity.Alternative
import PCP.BGHSV04.Common.Edge.SelectedLayer

/-!
# Claims 8.2 and 8.3 on a single component, without the factor `1/l`

The bundled §8.2 verifier reads one whole bundle symbol per queried point, so the failure of a
single component `i` of the `l` components already changes a constant fraction of the queried
symbols.  Distances measured on the `l`-component index sets `edgeQuerySlot F l` and
`identityQuerySlot F l` do not see this: a single bad component occupies only a `1 / l` fraction
of them, so the forms of Claims 8.2 and 8.3 stated there lose a factor `l`.

This file restates the two claims on the index set of the violating component alone, `Fin 5 × F`
for the Edge test and `F` for the Identity test, where there is no such loss: the Edge distance is
at least `(1 - 41ε)/5` and the Identity distance at least `1 - 9ε`.  Together with
`bundledPhysicalAlgebraicEdgeDistance_ge_componentDistance` and
`bundledPhysicalAlgebraicIdentityDistance_ge_componentDistance` these give the `Θ(1)` Edge and
Identity terms of the robustness threshold of the bundled verifier.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

set_option maxHeartbeats 2000000 in
/-- The Edge distance of a single component as an average over the line.

At a fixed `i`, the component's index set `Fin 5 × F` is the product of the `|F|` line parameters
with the five Edge roles, so its distance to the component code is the average over the line of
the five-symbol Edge-Consistency distances.  This is the fixed-`i` analogue of
`algebraicTestFieldView_edgeDistance_eq_avg`, which averages over `Fin l × F` instead. -/
theorem algebraicTestFieldView_edgeComponentDistance_eq_avg
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l n h : ℕ}
    (assignment : Fin l → (Fin (n + 1) → F) → F)
    (constraint : Fin l → Fin (n + 2) → Fin 2 → (Fin (n + 1) → F) → F)
    (direction : Y → (Fin (n + 1) → F))
    (pivot : Y → Fin (n + 1))
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin (n + 1) → F) → (Fin (n + 1) → F))
    (edgeRule₀ edgeRule₁ :
      (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l) :
    distanceToCode
        (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
        (fun q : Fin 5 × F =>
          algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
            gamma₀ gamma₁ r (Sum.inr (Sum.inl (i, q.1, q.2)))) =
      Probability.avg (fun t : F =>
        edgeConsistencyDistance edgeRule₀ edgeRule₁
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint z.2
              (constraintSlot z.1 (0 : Fin (n + 1 + 1)) 0))
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint z.2
              (constraintSlot z.1 (0 : Fin (n + 1 + 1)) 1))
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint z.2 (assignmentSlot z.1))
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint (gamma₀ z.1 z.2)
              (assignmentSlot (nextLayer z.1)))
          (fun z : Fin l × (Fin (n + 1) → F) =>
            bundledFieldOracle assignment constraint (gamma₁ z.1 z.2)
              (assignmentSlot (nextLayer z.1)))
          (i, lastCoordinateFiberPoint r.edgeFiber t)) := by
  classical
  let C : F → Set (Fin 5 → F) := fun t =>
    edgeConsistencyCode edgeRule₀ edgeRule₁
      (i, lastCoordinateFiberPoint r.edgeFiber t)
  have hC : ∀ t : F, (C t).Nonempty := by
    intro t
    exact edgeConsistencyCode_nonempty edgeRule₀ edgeRule₁
      (i, lastCoordinateFiberPoint r.edgeFiber t)
  have hCprod : (productCode C).Nonempty := by
    choose c hc using hC
    exact ⟨fun p => c p.1 p.2, fun t => hc t⟩
  let e : (Fin 5 × F) ≃ (F × Fin 5) :=
    { toFun := fun q => (q.2, q.1)
      invFun := fun p => (p.2, p.1)
      left_inv := by
        intro q
        rcases q with ⟨k, t⟩
        rfl
      right_inv := by
        intro p
        rcases p with ⟨t, k⟩
        rfl }
  let fieldView : (Fin 5 × F) → F := fun q =>
    algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
      gamma₀ gamma₁ r (Sum.inr (Sum.inl (i, q.1, q.2)))
  have hcode :
      bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i =
        {w : (Fin 5 × F) → F |
          PCP.RobustLTC.MProduct.reindexWord e w ∈ productCode C} := by
    ext w
    simp [bundledPhysicalAlgebraicEdgeComponentCode, productCode, C,
      PCP.RobustLTC.MProduct.reindexWord, e]
  have hdist := PCP.RobustLTC.MProduct.distanceToCode_reindex_eq
    e (productCode C) hCprod fieldView
  have hproduct := distanceToCode_product_eq_avg C hC
    (PCP.RobustLTC.MProduct.reindexWord e fieldView)
  calc
    distanceToCode
        (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i) fieldView =
        distanceToCode
          {w : (Fin 5 × F) → F |
            PCP.RobustLTC.MProduct.reindexWord e w ∈ productCode C} fieldView := by
          rw [hcode]
    _ = distanceToCode (productCode C)
          (PCP.RobustLTC.MProduct.reindexWord e fieldView) := hdist
    _ = Probability.avg (fun t : F =>
          distanceToCode (C t)
            (fun k : Fin 5 =>
              PCP.RobustLTC.MProduct.reindexWord e fieldView (t, k))) := hproduct
    _ = _ := by
      apply congrArg Probability.avg
      funext t
      congr 1

set_option maxHeartbeats 5000000 in
/-- **Claim 8.3 at the violating component, without the factor `1/l`.**

If the five oracles read by the Edge test at component `i` are each `8ε`-close to `p₀', p₁', a',
b₀', b₁'`, and the resulting Edge-Consistency view lies in the Edge code with probability at most
`ε`, then the expected distance of the verifier's view on the component's index set `Fin 5 × F`
to the component code is at least `(1 - 41ε)/5`.

`algebraicTestFieldView_edgeDistance_avg_ge_claim83_at` loses a factor `1 / l` only because it
measures the same failure on the full `l`-component index set. -/
theorem algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_at
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h : ℕ} {ε : ℝ}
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
    (1 - 41 * ε) / 5 ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
          (fun q : Fin 5 × F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl (i, q.1, q.2))))) := by
  classical
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) :=
    ⟨{ lowLine := Classical.choice inferInstance
       edgeFiber := fun _ => 0
       zeroLine := ⟨0, ⟨i, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
       identityFiber := fun _ => 0 }⟩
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
      (fun x : Fin l × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint x.2 (constraintSlot x.1 0 0))
      (fun x : Fin l × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint x.2 (constraintSlot x.1 0 1))
      (fun x : Fin l × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint x.2 (assignmentSlot x.1))
      (fun x : Fin l × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint (gamma₀ x.1 x.2)
          (assignmentSlot (nextLayer x.1)))
      (fun x : Fin l × (Fin 1 → F) =>
        bundledFieldOracle assignment constraint (gamma₁ x.1 x.2)
          (assignmentSlot (nextLayer x.1))) z
  have hfixed' : (1 - 41 * ε) / 5 ≤
      Probability.avg (fun x : Fin 1 → F => edgeDist (i, x)) := by
    simpa [p₀, p₁, a, b₀, b₁, edgeDist, edgeConsistencyDistance,
      edgeConsistencyCode, edgeConsistencyView] using hfixed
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
        subst hj
        rfl }
  have hpoint : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      distanceToCode
          (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
          (fun q : Fin 5 × F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl (i, q.1, q.2)))) =
        Probability.avg (fun x : Fin 1 → F => edgeDist (i, x)) := by
    intro r
    have hfiberPoint : ∀ t : F,
        lastCoordinateFiberPoint r.edgeFiber t = (fun _ : Fin 1 => t) := by
      intro t
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rfl
      · exact Fin.elim0 k
    calc
      _ = Probability.avg (fun t : F => edgeDist (i, lastCoordinateFiberPoint r.edgeFiber t)) := by
          simpa [edgeDist] using
            (algebraicTestFieldView_edgeComponentDistance_eq_avg assignment constraint direction
              pivot nodes nextLayer gamma₀ gamma₁ edgeRule₀ edgeRule₁ r i)
      _ = Probability.avg (fun t : F => edgeDist (i, (fun _ : Fin 1 => t))) := by
          apply congrArg Probability.avg
          funext t
          rw [hfiberPoint t]
      _ = Probability.avg (fun x : Fin 1 → F => edgeDist (i, x)) :=
          Probability.avg_equiv eOne (fun x : Fin 1 → F => edgeDist (i, x))
  calc
    (1 - 41 * ε) / 5 ≤ Probability.avg (fun x : Fin 1 → F => edgeDist (i, x)) := hfixed'
    _ = Probability.avg (fun _ : AlgebraicTestRandom F Y l 0 h pivot =>
          Probability.avg (fun x : Fin 1 → F => edgeDist (i, x))) := by
        rw [Probability.avg_const]
    _ = _ := by
        apply congrArg Probability.avg
        funext r
        exact (hpoint r).symm

set_option maxHeartbeats 5000000 in
/-- The same bound as `algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_at`, under the
hypotheses of `algebraicTestFieldView_edgeDistance_avg_ge_claim83_at_of_univariate_identity`. -/
theorem algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_at_of_univariate_identity
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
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
    (q₀ q₁ : Fin l → Polynomial F)
    (hclose₀ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 0) ≠
        p₀' (i, x)) ≤ 8 * ε)
    (hclose₁ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (constraintSlot i 0 1) ≠
        p₁' (i, x)) ≤ 8 * ε)
    (hclose₂ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint x (assignmentSlot i) ≠
        a' (i, x)) ≤ 8 * ε)
    (hclose₃ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (gamma₀ i x)
          (assignmentSlot (nextLayer i)) ≠ b₀' (i, x)) ≤ 8 * ε)
    (hclose₄ : Probability.eventProb (fun x : Fin 1 → F =>
      bundledFieldOracle assignment constraint (gamma₁ i x)
          (assignmentSlot (nextLayer i)) ≠ b₁' (i, x)) ≤ 8 * ε)
    (hpoly₀ : ∀ (x : Fin 1 → F),
      (q₀ i).eval (x 0) =
        p₀' (i, x) - edgeRule₀ (i, x) (a' (i, x))
          (b₀' (i, x)) (b₁' (i, x)))
    (hpoly₁ : ∀ (x : Fin 1 → F),
      (q₁ i).eval (x 0) =
        p₁' (i, x) - edgeRule₁ (i, x) (a' (i, x))
          (b₀' (i, x)) (b₁' (i, x)))
    (hdeg₀ : (q₀ i).natDegree ≤ d)
    (hdeg₁ : (q₁ i).natDegree ≤ d)
    (hnonzero : q₀ i ≠ 0 ∨ q₁ i ≠ 0)
    (hdegree : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    (1 - 41 * ε) / 5 ≤
      Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode
          (bundledPhysicalAlgebraicEdgeComponentCode pivot edgeRule₀ edgeRule₁ r i)
          (fun q : Fin 5 × F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inl (i, q.1, q.2))))) := by
  let : Nonempty (Fin l) := ⟨i⟩
  have hidentity := edgeConsistency_eventProb_le_of_univariate_identity_at
    edgeRule₀ edgeRule₁ p₀' p₁' a' b₀' b₁' q₀ q₁ i hpoly₀ hpoly₁ hdeg₀ hdeg₁ hnonzero
  have hidentity' : Probability.eventProb (fun x : Fin 1 → F =>
      edgeConsistencyView p₀' p₁' a' b₀' b₁' (i, x) ∈
        edgeConsistencyCode edgeRule₀ edgeRule₁ (i, x)) ≤ ε :=
    hidentity.trans hdegree
  exact algebraicTestFieldView_edgeComponentDistance_avg_ge_claim83_at
    assignment constraint direction pivot nodes nextLayer gamma₀ gamma₁
    edgeRule₀ edgeRule₁ i p₀' p₁' a' b₀' b₁'
    hclose₀ hclose₁ hclose₂ hclose₃ hclose₄ hidentity'

set_option maxHeartbeats 5000000 in
/-- **Claim 8.2 at the violating component, without the factor `1/(2l)`.**

If the polynomials `P i j b` have total degree at most `d`, satisfy
`commonTwoIndexTerminalAlternative ε constraint P`, and `d/|F| ≤ ε`, then there are a component `i`
and an index `b` at which the expected distance of the verifier's Identity view on the line `F` to
the zero word is at least `1 - 9ε`.

`commonTwoIndex_terminalAlternative_identityFieldDistance` measures the same `(i, b)` on the full
`Fin l × Fin 2 × F` index set and therefore loses `1 / (2l)`.  (At `n = 0` the Identity fiber
point is `fun _ => t`, so the per-component distance does not depend on the random string.) -/
theorem commonTwoIndex_terminalAlternative_identityComponentFieldDistance
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y] [Nonempty Y]
    {l h d : ℕ} {ε : ℝ}
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (nextLayer : Fin l → Fin l)
    (gamma₀ gamma₁ : Fin l → (Fin 1 → F) → (Fin 1 → F))
    (P : Fin l → Fin (1 + 1) → Fin 2 → MvPolynomial (Fin 1) F)
    (hdegree : ∀ i j b, (P i j b).totalDegree ≤ d)
    (hterminal : commonTwoIndexTerminalAlternative ε constraint P)
    (hroot : (d : ℝ) / (Fintype.card F : ℝ) ≤ ε) :
    ∃ (i : Fin l) (b : Fin 2),
      1 - 9 * ε ≤
        Probability.avg (fun r : AlgebraicTestRandom F Y l 0 h pivot =>
          distanceToCode ({fun _ => 0} : Set (F → F))
            (fun t : F =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))) := by
  classical
  obtain ⟨i, b, hcomponent⟩ :=
    commonTwoIndex_terminalAlternative_identityComponentDistance
      (l := l) (d := d) (ε := ε) constraint P hdegree hterminal hroot
  refine ⟨i, b, ?_⟩
  let : Nonempty (PCP.BGHSV04.canonicalLineCarrier (F := F) pivot) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    exact ⟨⟨y, ⟨fun _ => 0, by simp⟩⟩⟩
  let : Nonempty (AlgebraicTestRandom F Y l 0 h pivot) :=
    ⟨{ lowLine := Classical.choice inferInstance
       edgeFiber := fun _ => 0
       zeroLine := ⟨0, ⟨i, ⟨0, ⟨fun _ => 0, by simp⟩⟩⟩⟩
       identityFiber := fun _ => 0 }⟩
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
        subst hj
        rfl }
  have hpoint : ∀ r : AlgebraicTestRandom F Y l 0 h pivot,
      distanceToCode ({fun _ => 0} : Set (F → F))
          (fun t : F =>
            algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
              gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t))))) =
        distanceToCode ({fun _ => 0} : Set ((Fin 1 → F) → F))
          (fun z : Fin 1 → F => constraint i (Fin.last 1) b z) := by
    intro r
    have hfiberPoint : ∀ t : F,
        lastCoordinateFiberPoint r.identityFiber t = (fun _ : Fin 1 => t) := by
      intro t
      funext j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rfl
      · exact Fin.elim0 k
    have hleft := distanceToZeroCode_eq_avg_identityTestDistance
      (fun t : F =>
        algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
          gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t)))))
    have hright := distanceToZeroCode_eq_avg_identityTestDistance
      (fun z : Fin 1 → F => constraint i (Fin.last 1) b z)
    rw [hleft, hright]
    have hsame : ∀ t : F,
        identityTestDistance
            (fun t : F =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t))))) t =
          identityTestDistance
            (fun z : Fin 1 → F => constraint i (Fin.last 1) b z) (eOne t) := by
      intro t
      change identityTestDistance
          (fun t : F =>
            constraint i (Fin.last 1) b (lastCoordinateFiberPoint r.identityFiber t)) t =
        identityTestDistance
          (fun z : Fin 1 → F => constraint i (Fin.last 1) b z) (fun _ : Fin 1 => t)
      simp [identityTestDistance, hfiberPoint t]
    calc
      Probability.avg (fun t : F =>
          identityTestDistance
            (fun t : F =>
              algebraicTestFieldView assignment constraint direction pivot nodes nextLayer
                gamma₀ gamma₁ r (Sum.inr (Sum.inr (Sum.inr (i, b, t))))) t) =
          Probability.avg (fun t : F =>
            identityTestDistance
              (fun z : Fin 1 → F => constraint i (Fin.last 1) b z) (eOne t)) := by
        apply congrArg Probability.avg
        funext t
        exact hsame t
      _ = _ :=
        Probability.avg_equiv eOne
          (fun z : Fin 1 → F =>
            identityTestDistance (fun z : Fin 1 → F => constraint i (Fin.last 1) b z) z)
  calc
    1 - 9 * ε ≤ distanceToCode ({fun _ => 0} : Set ((Fin 1 → F) → F))
        (fun z : Fin 1 → F => constraint i (Fin.last 1) b z) := hcomponent
    _ = Probability.avg (fun _ : AlgebraicTestRandom F Y l 0 h pivot =>
        distanceToCode ({fun _ => 0} : Set ((Fin 1 → F) → F))
          (fun z : Fin 1 → F => constraint i (Fin.last 1) b z)) := by
      rw [Probability.avg_const]
    _ = _ := by
      apply congrArg Probability.avg
      funext r
      exact (hpoint r).symm

end

end
end PCP.BGHSV04
