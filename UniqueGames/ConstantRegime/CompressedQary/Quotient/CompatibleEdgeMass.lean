import UniqueGames.LongCode.Basic
import UniqueGames.ConstantRegime.CompressedQary.Core.GreedyCover

/-!
# Compatible decoded edge mass

This file formalizes the algebraic composition layer for compatible decoded edge mass.

The sampler-specific and geometry-specific inputs are kept as hypotheses:

* a pointwise local decoder inequality bounding local edge value by a compatibility indicator;
* a transfer inequality bounding compatible mass by an error plus outer list value;
* an ordinary-to-list soundness bound for the outer instance.

No Grassmann or quotient-patch geometry is hidden here.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace CompatibleEdgeMass

/-- Weighted value of an edge statistic. -/
def weightedValue {E : Type*} [Fintype E] (w : E → NNReal) (A : E → ℝ) : ℝ :=
  ∑ e : E, (w e : ℝ) * A e

/-- Weighted mass of an edge predicate. -/
def weightedMass {E : Type*} [Fintype E] (w : E → NNReal)
    (P : E → Prop) [DecidablePred P] : ℝ :=
  weightedValue w (fun e => if P e then (1 : ℝ) else 0)

lemma weightedMass_nonneg {E : Type*} [Fintype E] (w : E → NNReal)
    (P : E → Prop) [DecidablePred P] :
    0 ≤ weightedMass w P := by
  classical
  unfold weightedMass weightedValue
  apply Finset.sum_nonneg
  intro e _
  exact mul_nonneg (NNReal.coe_nonneg _) (by by_cases h : P e <;> simp [h])

lemma weightedValue_le_of_pointwise {E : Type*} [Fintype E] (w : E → NNReal)
    {A B : E → ℝ}
    (hAB : ∀ e, A e ≤ B e) :
    weightedValue w A ≤ weightedValue w B := by
  unfold weightedValue
  apply Finset.sum_le_sum
  intro e _
  exact mul_le_mul_of_nonneg_left (hAB e) (NNReal.coe_nonneg _)

/--
Decoder inequality averaged over edges.

If each local edge value is bounded by `τ + (1 - τ)` times the compatible decoded indicator, then
the weighted compressed value is bounded by `τ + (1 - τ) * compatibleMass`, provided the edge
weights have total mass one.
-/
theorem compressedValue_le_tau_add_compatibleDecodedMass
    {E : Type*} [Fintype E] (w : E → NNReal)
    (localValue : E → ℝ) (Compatible : E → Prop) [DecidablePred Compatible]
    {τ : ℝ}
    (hsum : (∑ e : E, (w e : ℝ)) = 1)
    (hlocal :
      ∀ e,
        localValue e ≤ τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0)) :
    weightedValue w localValue ≤ τ + (1 - τ) * weightedMass w Compatible := by
  classical
  have hpoint :=
    weightedValue_le_of_pointwise w
      (A := localValue)
      (B := fun e => τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0))
      hlocal
  have hrewrite :
      weightedValue w
          (fun e => τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0)) =
        τ + (1 - τ) * weightedMass w Compatible := by
    unfold weightedValue weightedMass
    have hconst :
        (∑ e : E, (w e : ℝ) * τ) = τ := by
      calc
        (∑ e : E, (w e : ℝ) * τ) = τ * (∑ e : E, (w e : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro e _
            ring
        _ = τ := by
            rw [hsum]
            ring
    have hcompat :
        (∑ e : E, (w e : ℝ) * ((1 - τ) *
            (if Compatible e then (1 : ℝ) else 0))) =
          (1 - τ) * ∑ e : E, (w e : ℝ) *
            (if Compatible e then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    calc
      (∑ e : E,
          (w e : ℝ) * (τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0))) =
          (∑ e : E, (w e : ℝ) * τ) +
            ∑ e : E, (w e : ℝ) * ((1 - τ) * (if Compatible e then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro e _
            ring
      _ = τ +
            (1 - τ) * ∑ e : E, (w e : ℝ) *
              (if Compatible e then (1 : ℝ) else 0) := by
            rw [hconst, hcompat]
      _ = τ + (1 - τ) *
            (∑ e : E, (w e : ℝ) * (if Compatible e then (1 : ℝ) else 0)) := by
            ring
  exact le_trans hpoint (le_of_eq hrewrite)

/--
If compatible decoded mass is covered up to error `η` by an outer list value, then compressed
value is bounded by the local threshold plus the covered outer value.
-/
theorem compressedValue_le_tau_add_outerListValue
    {E : Type*} [Fintype E] (w : E → NNReal)
    (localValue : E → ℝ) (Compatible : E → Prop) [DecidablePred Compatible]
    {τ η outerListValue : ℝ}
    (hsum : (∑ e : E, (w e : ℝ)) = 1)
    (hτ1 : τ ≤ 1)
    (hlocal :
      ∀ e,
        localValue e ≤ τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0))
    (htransfer : weightedMass w Compatible ≤ η + outerListValue) :
    weightedValue w localValue ≤ τ + (1 - τ) * (η + outerListValue) := by
  have hfirst :=
    compressedValue_le_tau_add_compatibleDecodedMass
      w localValue Compatible hsum hlocal
  have hτ : 0 ≤ 1 - τ := by linarith
  have hmul := mul_le_mul_of_nonneg_left htransfer hτ
  nlinarith

/--
Final abstract compressed-value bound after ordinary-to-list outer soundness.
-/
theorem compressedValue_le_tau_add_listBoundedOuterSound
    {E : Type*} [Fintype E] (w : E → NNReal)
    (localValue : E → ℝ) (Compatible : E → Prop) [DecidablePred Compatible]
    {τ η outerListValue NU NV s : ℝ}
    (hsum : (∑ e : E, (w e : ℝ)) = 1)
    (hτ1 : τ ≤ 1)
    (hlocal :
      ∀ e,
        localValue e ≤ τ + (1 - τ) * (if Compatible e then (1 : ℝ) else 0))
    (htransfer : weightedMass w Compatible ≤ η + outerListValue)
    (hlistSound : outerListValue ≤ NU * NV * s) :
    weightedValue w localValue ≤ τ + (1 - τ) * (η + NU * NV * s) := by
  have houter :
      weightedMass w Compatible ≤ η + NU * NV * s :=
    by nlinarith
  exact compressedValue_le_tau_add_outerListValue
    w localValue Compatible hsum hτ1 hlocal houter

/--
An edge is compatibly explained by a finite list of global labels when the edge is compatible and
the list hits its fiber of compatible global labels.
-/
def explainedCompatibleByList {Ω E : Type*} [DecidableEq Ω]
    (Compatible : E → Prop) (C : E → Finset Ω) (Λ : Finset Ω) (e : E) : Prop :=
  Compatible e ∧ ¬ Disjoint Λ (C e)

instance instDecidablePred_explainedCompatibleByList {Ω E : Type*} [DecidableEq Ω]
    (Compatible : E → Prop) [DecidablePred Compatible]
    (C : E → Finset Ω) (Λ : Finset Ω) :
    DecidablePred (explainedCompatibleByList Compatible C Λ) := by
  classical
  infer_instance

/--
Generic finite fiber cover for compatible edges.

If every compatible edge has at least `p`-density of global labels in its compatible fiber, then
there is a list of `O(1 / (p * η))` labels explaining all but an `η` fraction of the compatible
weighted mass.  This is the sampler-free covering layer needed before transferring compatible
edge mass to the outer list-value theorem.
-/
theorem exists_list_explaining_most_compatibleEdges
    {Ω E : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype E]
    (w : E → NNReal) (Compatible : E → Prop) [DecidablePred Compatible]
    (C : E → Finset Ω) {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η)
    (hdense :
      ∀ e : E, Compatible e → p ≤ (C e).card / (Fintype.card Ω : ℝ)) :
    ∃ Λ : Finset Ω,
      (Λ.card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ) ∧
        (1 - η) * weightedMass w Compatible ≤
          weightedMass w (explainedCompatibleByList Compatible C Λ) := by
  classical
  let wC : E → NNReal := fun e => if Compatible e then w e else 0
  let Cfull : E → Finset Ω := fun e => if Compatible e then C e else Finset.univ
  have hdenseC :
      ∀ e : E, p ≤ (Cfull e).card / (Fintype.card Ω : ℝ) := by
    intro e
    by_cases hcompat : Compatible e
    · dsimp [Cfull]
      rw [ite_eq_left hcompat]
      exact hdense e hcompat
    · dsimp [Cfull]
      rw [ite_eq_right hcompat]
      have hcard_pos_nat : 0 < Fintype.card Ω :=
        Fintype.card_pos_iff.mpr inferInstance
      have hcard_pos : 0 < (Fintype.card Ω : ℝ) := by
        exact_mod_cast hcard_pos_nat
      have huniv :
          ((Finset.univ : Finset Ω).card : ℝ) / (Fintype.card Ω : ℝ) = 1 := by
        simp [hcard_pos.ne']
      rw [huniv]
      exact hp1
  rcases finite_dense_sets_greedy_hitting_relative
      (Ω := Ω) (I := E) wC Cfull (p := p) (α := η)
      hp0 hη0 hdenseC with
    ⟨Λ, hΛcard, huncovered⟩
  refine ⟨Λ, ?_, ?_⟩
  · exact_mod_cast hΛcard
  · let total : ℝ := weightedMass w Compatible
    let uncovered : ℝ :=
      ∑ e : E, if Compatible e ∧ Disjoint Λ (C e) then (w e : ℝ) else 0
    let covered : ℝ :=
      ∑ e : E, if Compatible e ∧ ¬ Disjoint Λ (C e) then (w e : ℝ) else 0
    have htotal_nonneg : 0 ≤ total := by
      dsimp [total]
      exact weightedMass_nonneg w Compatible
    have huncovered_eq :
        finiteDenseSetUncoveredMass wC Cfull Λ = uncovered := by
      unfold finiteDenseSetUncoveredMass
      dsimp [wC, Cfull, uncovered]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hcompat : Compatible e <;>
        by_cases hD : Disjoint Λ (C e) <;>
          simp [hcompat, hD]
    have hweight_total : (∑ e : E, (wC e : ℝ)) = total := by
      dsimp [wC, total]
      unfold weightedMass weightedValue
      apply Finset.sum_congr rfl
      intro e _
      by_cases hcompat : Compatible e <;> simp [hcompat]
    have hsum :
        covered + uncovered = total := by
      dsimp [covered, uncovered, total]
      unfold weightedMass weightedValue
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hcompat : Compatible e <;>
        by_cases hD : Disjoint Λ (C e) <;>
          simp [hcompat, hD]
    have huncovered_le : uncovered ≤ η * total := by
      rw [← huncovered_eq]
      rw [← hweight_total]
      exact huncovered
    have hcovered_ge : (1 - η) * total ≤ covered := by
      nlinarith
    have hcovered_eq :
        weightedMass w (explainedCompatibleByList Compatible C Λ) = covered := by
      dsimp [covered]
      unfold weightedMass weightedValue explainedCompatibleByList
      apply Finset.sum_congr rfl
      intro e _
      by_cases hcompat : Compatible e <;>
        by_cases hD : Disjoint Λ (C e) <;>
          simp [hcompat, hD]
    rw [hcovered_eq]
    exact hcovered_ge

/--
An edge is explained by root-indexed lists when it is compatible and the list attached to its
root hits the edge's compatible-label fiber.
-/
def explainedCompatibleByRootLists {U Ω E : Type*} [DecidableEq Ω]
    (root : E → U) (Compatible : E → Prop) (C : E → Finset Ω)
    (Λ : U → Finset Ω) (e : E) : Prop :=
  Compatible e ∧ ¬ Disjoint (Λ (root e)) (C e)

instance instDecidablePred_explainedCompatibleByRootLists
    {U Ω E : Type*} [DecidableEq Ω]
    (root : E → U) (Compatible : E → Prop) [DecidablePred Compatible]
    (C : E → Finset Ω) (Λ : U → Finset Ω) :
    DecidablePred (explainedCompatibleByRootLists root Compatible C Λ) := by
  classical
  infer_instance

/--
Root-wise finite fiber cover for compatible edges.

For each root `u`, apply the dense-fiber hitting theorem to the compatible edges rooted at `u`;
then sum over roots.  This is the abstract version of constructing bounded left lists for each
outer left vertex from compatible compressed edges rooted there.
-/
theorem exists_rootLists_explaining_most_compatibleEdges
    {U Ω E : Type*} [Fintype U] [DecidableEq U]
    [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype E]
    (root : E → U) (w : E → NNReal)
    (Compatible : E → Prop) [DecidablePred Compatible]
    (C : E → Finset Ω) {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η)
    (hdense :
      ∀ e : E, Compatible e → p ≤ (C e).card / (Fintype.card Ω : ℝ)) :
    ∃ Λ : U → Finset Ω,
      (∀ u : U,
        ((Λ u).card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ)) ∧
        (1 - η) * weightedMass w Compatible ≤
          weightedMass w (explainedCompatibleByRootLists root Compatible C Λ) := by
  classical
  let wRoot : U → E → NNReal := fun u e => if root e = u then w e else 0
  have hcover :
      ∀ u : U, ∃ Λu : Finset Ω,
        (Λu.card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ) ∧
          (1 - η) * weightedMass (wRoot u) Compatible ≤
            weightedMass (wRoot u) (explainedCompatibleByList Compatible C Λu) := by
    intro u
    exact exists_list_explaining_most_compatibleEdges
      (wRoot u) Compatible C hp0 hp1 hη0 hdense
  let Λ : U → Finset Ω := fun u => Classical.choose (hcover u)
  have hΛcard :
      ∀ u : U,
        ((Λ u).card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ) := by
    intro u
    exact (Classical.choose_spec (hcover u)).1
  have hΛmass :
      ∀ u : U,
        (1 - η) * weightedMass (wRoot u) Compatible ≤
          weightedMass (wRoot u) (explainedCompatibleByList Compatible C (Λ u)) := by
    intro u
    exact (Classical.choose_spec (hcover u)).2
  refine ⟨Λ, hΛcard, ?_⟩
  have hsum_cover :
      (∑ u : U, (1 - η) * weightedMass (wRoot u) Compatible) ≤
        ∑ u : U,
          weightedMass (wRoot u) (explainedCompatibleByList Compatible C (Λ u)) := by
    apply Finset.sum_le_sum
    intro u _
    exact hΛmass u
  have hroot_total :
      (∑ u : U, weightedMass (wRoot u) Compatible) =
        weightedMass w Compatible := by
    unfold weightedMass weightedValue
    dsimp [wRoot]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    have hsum_root :
        (∑ u : U, ((if root e = u then w e else 0 : NNReal) : ℝ)) = (w e : ℝ) := by
      calc
        (∑ u : U, ((if root e = u then w e else 0 : NNReal) : ℝ)) =
            ((if root e = root e then w e else 0 : NNReal) : ℝ) := by
              exact Finset.sum_eq_single (s := (Finset.univ : Finset U)) (a := root e)
                (f := fun u : U => ((if root e = u then w e else 0 : NNReal) : ℝ))
                (by
                  intro u _ hu
                  have hne : root e ≠ u := fun h => hu h.symm
                  simp [hne])
                (by
                  intro hmem
                  simp at hmem)
        _ = (w e : ℝ) := by
              simp
    by_cases hcompat : Compatible e
    · simp [hcompat, hsum_root]
    · simp [hcompat]
  have hroot_explained :
      (∑ u : U,
          weightedMass (wRoot u) (explainedCompatibleByList Compatible C (Λ u))) =
        weightedMass w (explainedCompatibleByRootLists root Compatible C Λ) := by
    unfold weightedMass weightedValue explainedCompatibleByList explainedCompatibleByRootLists
    dsimp [wRoot]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    have hsum_root :
        (∑ u : U,
            if Disjoint (Λ u) (C e) then 0
            else ((if root e = u then w e else 0 : NNReal) : ℝ)) =
          if Disjoint (Λ (root e)) (C e) then 0 else (w e : ℝ) := by
      calc
        (∑ u : U,
            if Disjoint (Λ u) (C e) then 0
            else ((if root e = u then w e else 0 : NNReal) : ℝ)) =
            (if Disjoint (Λ (root e)) (C e) then 0
              else ((if root e = root e then w e else 0 : NNReal) : ℝ)) := by
              exact Finset.sum_eq_single (s := (Finset.univ : Finset U)) (a := root e)
                (f := fun u : U =>
                  if Disjoint (Λ u) (C e) then 0
                  else ((if root e = u then w e else 0 : NNReal) : ℝ))
                (by
                  intro u _ hu
                  have hne : root e ≠ u := fun h => hu h.symm
                  by_cases hD : Disjoint (Λ u) (C e) <;> simp [hD, hne])
                (by
                  intro hmem
                  simp at hmem)
        _ = if Disjoint (Λ (root e)) (C e) then 0 else (w e : ℝ) := by
              by_cases hD : Disjoint (Λ (root e)) (C e) <;> simp [hD]
    by_cases hcompat : Compatible e
    · by_cases hD : Disjoint (Λ (root e)) (C e)
      · simp [hcompat, hD, hsum_root]
      · simp [hcompat, hD, hsum_root]
    · simp [hcompat]
  calc
    (1 - η) * weightedMass w Compatible =
        ∑ u : U, (1 - η) * weightedMass (wRoot u) Compatible := by
          rw [← Finset.mul_sum, hroot_total]
    _ ≤
        ∑ u : U,
          weightedMass (wRoot u) (explainedCompatibleByList Compatible C (Λ u)) :=
          hsum_cover
    _ =
        weightedMass w (explainedCompatibleByRootLists root Compatible C Λ) :=
          hroot_explained

/--
Convert a `(1 - η)`-cover of compatible mass into the additive transfer form used by the
compressed-value theorem.
-/
theorem compatibleMass_le_eta_add_explainedMass_of_cover
    {E : Type*} [Fintype E] (w : E → NNReal)
    (Compatible Explained : E → Prop) [DecidablePred Compatible] [DecidablePred Explained]
    {η : ℝ}
    (hη0 : 0 ≤ η)
    (hmass_le_one : weightedMass w Compatible ≤ 1)
    (hcover : (1 - η) * weightedMass w Compatible ≤ weightedMass w Explained) :
    weightedMass w Compatible ≤ η + weightedMass w Explained := by
  have hmass_nonneg : 0 ≤ weightedMass w Compatible :=
    weightedMass_nonneg w Compatible
  nlinarith

/--
Root-wise dense fiber cover in the additive transfer form:
there are bounded root lists whose explained compatible mass loses at most additive `η`.
-/
theorem exists_rootLists_with_compatibleMass_le_eta_add_explainedMass
    {U Ω E : Type*} [Fintype U] [DecidableEq U]
    [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] [Fintype E]
    (root : E → U) (w : E → NNReal)
    (Compatible : E → Prop) [DecidablePred Compatible]
    (C : E → Finset Ω) {p η : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hη0 : 0 < η)
    (hmass_le_one : weightedMass w Compatible ≤ 1)
    (hdense :
      ∀ e : E, Compatible e → p ≤ (C e).card / (Fintype.card Ω : ℝ)) :
    ∃ Λ : U → Finset Ω,
      (∀ u : U,
        ((Λ u).card : ℝ) ≤ ((Nat.ceil (1 / (p * η)) + 1 : ℕ) : ℝ)) ∧
        weightedMass w Compatible ≤
          η + weightedMass w (explainedCompatibleByRootLists root Compatible C Λ) := by
  rcases exists_rootLists_explaining_most_compatibleEdges
      root w Compatible C hp0 hp1 hη0 hdense with
    ⟨Λ, hΛcard, hcover⟩
  refine ⟨Λ, hΛcard, ?_⟩
  exact compatibleMass_le_eta_add_explainedMass_of_cover
    w Compatible (explainedCompatibleByRootLists root Compatible C Λ)
    (le_of_lt hη0) hmass_le_one hcover

end CompatibleEdgeMass

end

end UniqueGames.ConstantRegime
