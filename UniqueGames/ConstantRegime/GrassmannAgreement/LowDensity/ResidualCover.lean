import UniqueGames.ConstantRegime.GrassmannAgreement.LowDensity.FinitePrimitives

/-!
# Residual finite cover iteration

This file formalizes the greedy residual iteration used by the low-density route: a one-shot
decoder that covers a fixed fraction of every residual set can be iterated to cover all but a
geometrically decaying residual mass.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement

/-- A point is covered by a finite list of labels if some label in the list explains it. -/
def finiteCoveredByList {Label X : Type*} (Explains : Label → X → Prop)
    (Γ : Finset Label) (x : X) : Prop :=
  ∃ ell ∈ Γ, Explains ell x

instance instDecidablePredFiniteCoveredByList
    {Label X : Type*} [DecidableEq Label]
    (Explains : Label → X → Prop) [DecidableRel Explains]
    (Γ : Finset Label) :
    DecidablePred (finiteCoveredByList Explains Γ) := by
  intro x
  unfold finiteCoveredByList
  infer_instance

/-- The subset of a residual set not covered by a finite list. -/
def finiteResidualUncoveredSet {Label X : Type*} [DecidableEq X] [DecidableEq Label]
    (Explains : Label → X → Prop) [DecidableRel Explains]
    (R : Finset X) (Γ : Finset Label) : Finset X :=
  by
    classical
    exact R.filter fun x => ¬ finiteCoveredByList Explains Γ x

/-- The full-universe uncovered set for a finite list. -/
def finiteUncoveredSet {Label X : Type*} [Fintype X] [DecidableEq X] [DecidableEq Label]
    (Explains : Label → X → Prop) [DecidableRel Explains]
    (Γ : Finset Label) : Finset X :=
  finiteResidualUncoveredSet Explains Finset.univ Γ

/-- The uniform uncovered indicator has mass equal to the uncovered set cardinality fraction. -/
theorem finiteUncoveredSet_indicator_avg_eq_card_div
    {Label X : Type*} [Fintype X] [DecidableEq X] [DecidableEq Label]
    (Explains : Label → X → Prop) [DecidableRel Explains]
    (Γ : Finset Label) :
    Probability.avg (fun x : X =>
        if finiteCoveredByList Explains Γ x then (0 : ℝ) else 1) =
      ((finiteUncoveredSet Explains Γ).card : ℝ) / (Fintype.card X : ℝ) := by
  classical
  calc
    Probability.avg (fun x : X =>
        if finiteCoveredByList Explains Γ x then (0 : ℝ) else 1)
        = Probability.avg (fun x : X =>
            if ¬ finiteCoveredByList Explains Γ x then (1 : ℝ) else 0) := by
          apply Probability.avg_eq_of_const
          intro x
          by_cases hx : finiteCoveredByList Explains Γ x <;> simp [hx]
    _ =
        (((Finset.univ : Finset X).filter
          (fun x : X => ¬ finiteCoveredByList Explains Γ x)).card : ℝ) /
          (Fintype.card X : ℝ) := by
          rw [Probability.avg_dite_indicator]
    _ = ((finiteUncoveredSet Explains Γ).card : ℝ) / (Fintype.card X : ℝ) := by
          rfl

/-- Coverage is monotone in the label list. -/
theorem finiteCoveredByList_mono {Label X : Type*} {Explains : Label → X → Prop}
    {Γ Δ : Finset Label} {x : X}
    (hΓΔ : Γ ⊆ Δ) :
    finiteCoveredByList Explains Γ x → finiteCoveredByList Explains Δ x := by
  rintro ⟨ell, hell, hExp⟩
  exact ⟨ell, hΓΔ hell, hExp⟩

/-- Coverage by a left list implies coverage by its union with a right list. -/
theorem finiteCoveredByList_union_left {Label X : Type*} [DecidableEq Label]
    {Explains : Label → X → Prop} {Γ Δ : Finset Label} {x : X} :
    finiteCoveredByList Explains Γ x →
      finiteCoveredByList Explains (Γ ∪ Δ) x :=
  finiteCoveredByList_mono (Finset.subset_union_left)

/-- Coverage by a right list implies coverage by its union with a left list. -/
theorem finiteCoveredByList_union_right {Label X : Type*} [DecidableEq Label]
    {Explains : Label → X → Prop} {Γ Δ : Finset Label} {x : X} :
    finiteCoveredByList Explains Δ x →
      finiteCoveredByList Explains (Γ ∪ Δ) x :=
  finiteCoveredByList_mono (Finset.subset_union_right)

/--
Iterating a one-shot residual cover theorem gives geometric decay of the uncovered set.

The one-shot hypothesis is deliberately stated for every finite residual set `R`: it produces a
list of at most `L` labels whose uncovered residual has size at most `(1 - β) * |R|`.
-/
theorem exists_iterated_cover_of_residual_fraction
    {Label X : Type*} [Fintype X] [DecidableEq X] [DecidableEq Label]
    (Explains : Label → X → Prop) [DecidableRel Explains]
    {L T : ℕ} {β : ℝ}
    (hβ : β ≤ 1)
    (hone :
      ∀ R : Finset X, ∃ Γ : Finset Label,
        Γ.card ≤ L ∧
          ((finiteResidualUncoveredSet Explains R Γ).card : ℝ) ≤
            (1 - β) * (R.card : ℝ)) :
    ∃ Γ : Finset Label,
      Γ.card ≤ T * L ∧
        ((finiteUncoveredSet Explains Γ).card : ℝ) ≤
          (1 - β) ^ T * (Fintype.card X : ℝ) := by
  classical
  have hfactor_nonneg : 0 ≤ 1 - β := by
    linarith
  induction T with
  | zero =>
      refine ⟨∅, by simp, ?_⟩
      unfold finiteUncoveredSet finiteResidualUncoveredSet finiteCoveredByList
      simp
  | succ T ih =>
      rcases ih with ⟨Γ, hΓ_card, hΓ_uncovered⟩
      let R : Finset X := finiteUncoveredSet Explains Γ
      rcases hone R with ⟨Δ, hΔ_card, hΔ_uncovered⟩
      refine ⟨Γ ∪ Δ, ?_, ?_⟩
      · calc
          (Γ ∪ Δ).card ≤ Γ.card + Δ.card := Finset.card_union_le Γ Δ
          _ ≤ T * L + L := Nat.add_le_add hΓ_card hΔ_card
          _ = (T + 1) * L := by
                rw [Nat.add_mul, one_mul]
      · let leftover : Finset X := finiteResidualUncoveredSet Explains R Δ
        have hsubset : finiteUncoveredSet Explains (Γ ∪ Δ) ⊆ leftover := by
          intro x hx
          dsimp [leftover, R, finiteUncoveredSet, finiteResidualUncoveredSet] at hx ⊢
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          constructor
          · intro hcoverΓ
            exact hx (finiteCoveredByList_union_left hcoverΓ)
          · intro hcoverΔ
            exact hx (finiteCoveredByList_union_right hcoverΔ)
        have hcard_subset :
            ((finiteUncoveredSet Explains (Γ ∪ Δ)).card : ℝ) ≤
              (leftover.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsubset
        have hleftover :
            (leftover.card : ℝ) ≤ (1 - β) * (R.card : ℝ) := by
          simpa [leftover] using hΔ_uncovered
        have hR :
            (R.card : ℝ) ≤ (1 - β) ^ T * (Fintype.card X : ℝ) := by
          simpa [R] using hΓ_uncovered
        calc
          ((finiteUncoveredSet Explains (Γ ∪ Δ)).card : ℝ)
              ≤ (leftover.card : ℝ) := hcard_subset
          _ ≤ (1 - β) * (R.card : ℝ) := hleftover
          _ ≤ (1 - β) * ((1 - β) ^ T * (Fintype.card X : ℝ)) := by
                exact mul_le_mul_of_nonneg_left hR hfactor_nonneg
          _ = (1 - β) ^ (T + 1) * (Fintype.card X : ℝ) := by
                rw [pow_succ]
                ring

/--
Endpoint form of residual iteration: if the chosen number of rounds satisfies
`(1 - β)^T ≤ η`, then the uncovered count is at most `η * |X|`.
-/
theorem exists_iterated_cover_of_residual_fraction_le_eta
    {Label X : Type*} [Fintype X] [DecidableEq X] [DecidableEq Label]
    (Explains : Label → X → Prop) [DecidableRel Explains]
    {L T : ℕ} {β η : ℝ}
    (hβ : β ≤ 1)
    (hpow : (1 - β) ^ T ≤ η)
    (hone :
      ∀ R : Finset X, ∃ Γ : Finset Label,
        Γ.card ≤ L ∧
          ((finiteResidualUncoveredSet Explains R Γ).card : ℝ) ≤
            (1 - β) * (R.card : ℝ)) :
    ∃ Γ : Finset Label,
      Γ.card ≤ T * L ∧
        ((finiteUncoveredSet Explains Γ).card : ℝ) ≤
          η * (Fintype.card X : ℝ) := by
  classical
  rcases exists_iterated_cover_of_residual_fraction
      Explains (L := L) (T := T) (β := β) hβ hone with
    ⟨Γ, hΓ_card, hΓ_uncovered⟩
  refine ⟨Γ, hΓ_card, hΓ_uncovered.trans ?_⟩
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/--
Uniform-mass endpoint form of residual iteration: if `(1 - β)^T ≤ η`, then some iterated list
has uncovered uniform mass at most `η`.
-/
theorem exists_iterated_cover_of_residual_fraction_mass_le_eta
    {Label X : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Label]
    (Explains : Label → X → Prop) [DecidableRel Explains]
    {L T : ℕ} {β η : ℝ}
    (hβ : β ≤ 1)
    (hpow : (1 - β) ^ T ≤ η)
    (hone :
      ∀ R : Finset X, ∃ Γ : Finset Label,
        Γ.card ≤ L ∧
          ((finiteResidualUncoveredSet Explains R Γ).card : ℝ) ≤
            (1 - β) * (R.card : ℝ)) :
    ∃ Γ : Finset Label,
      Γ.card ≤ T * L ∧
        Probability.avg (fun x : X =>
          if finiteCoveredByList Explains Γ x then (0 : ℝ) else 1) ≤ η := by
  classical
  rcases exists_iterated_cover_of_residual_fraction_le_eta
      Explains (L := L) (T := T) (β := β) (η := η) hβ hpow hone with
    ⟨Γ, hΓ_card, hΓ_uncovered⟩
  refine ⟨Γ, hΓ_card, ?_⟩
  rw [finiteUncoveredSet_indicator_avg_eq_card_div]
  have hcard_pos : 0 < (Fintype.card X : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty X))
  rw [div_le_iff₀ hcard_pos]
  exact hΓ_uncovered

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
