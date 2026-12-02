import Invariance.Mossel.Regularization.FiberExtrema
import Invariance.Mossel.Regularization.ProductExpectation

/-!
# One-step family regularization for Mossel's Majority Is Stablest proof

This file proves the one-coordinate move in the regularization
argument from Mossel's Proposition 1.16: if one function in a
finite family has large influence in the current coordinate, replacing that
fiber by pointwise maxima/minima moves the total mean potential by at least
`ατ`, while preserving the pointwise order needed to transfer product
expectations.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base Fiber J Ω : Type*}

/-- The family `F` with member `j0` replaced by its upper fiber replacement
`fiberUpperReplacement (F j0) upper`. -/
def upperRegularizedFamily [DecidableEq J]
    (F : J → Base × Fiber → ℝ) (j0 : J) (upper : Base → Fiber) :
    J → Base × Fiber → ℝ :=
  Function.update F j0 (fiberUpperReplacement (F j0) upper)

/-- The family `F` with member `j0` replaced by its lower fiber replacement
`fiberLowerReplacement (F j0) lower`. -/
def lowerRegularizedFamily [DecidableEq J]
    (F : J → Base × Fiber → ℝ) (j0 : J) (lower : Base → Fiber) :
    J → Base × Fiber → ℝ :=
  Function.update F j0 (fiberLowerReplacement (F j0) lower)

/--
The total mean potential of a finite `[0,1]`-valued family lies between `0`
and the number of family members.  This is the quantitative bounded-potential
input in the recursive proof of Mossel's Proposition 1.16.
-/
theorem sum_avg_family_mem_Icc_card
    [Fintype J] [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (F : J → Ω → ℝ)
    (hF : ∀ j : J, ∀ ω : Ω, 0 ≤ F j ω ∧ F j ω ≤ 1) :
    0 ≤ (∑ j : J, P.avg (F j)) ∧
      (∑ j : J, P.avg (F j)) ≤ (Fintype.card J : ℝ) := by
  constructor
  · exact Finset.sum_nonneg
      (fun j _hj => P.avg_nonneg (fun ω => (hF j ω).1))
  · calc
      (∑ j : J, P.avg (F j)) ≤ ∑ _j : J, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro j _hj
        exact avg_le_const_of_pointwise P (fun ω => (hF j ω).2)
      _ = (Fintype.card J : ℝ) := by
        simp

theorem sum_avg_family_ge_sum_avg_add_of_single_ge_add
    [Fintype J] [DecidableEq J] [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (F G : J → Ω → ℝ) (j0 : J) {δ : ℝ}
    (hj : P.avg (G j0) ≥ P.avg (F j0) + δ)
    (hunchanged : ∀ j : J, j ≠ j0 → G j = F j) :
    (∑ j : J, P.avg (G j)) ≥ (∑ j : J, P.avg (F j)) + δ := by
  classical
  have hGsplit :
      (∑ j : J, P.avg (G j)) =
        ((Finset.univ : Finset J).erase j0).sum (fun j => P.avg (G j)) +
          P.avg (G j0) := by
    exact
      (Finset.sum_erase_add
        (s := (Finset.univ : Finset J)) (a := j0)
        (f := fun j : J => P.avg (G j)) (Finset.mem_univ j0)).symm
  have hFsplit :
      (∑ j : J, P.avg (F j)) =
        ((Finset.univ : Finset J).erase j0).sum (fun j => P.avg (F j)) +
          P.avg (F j0) := by
    exact
      (Finset.sum_erase_add
        (s := (Finset.univ : Finset J)) (a := j0)
        (f := fun j : J => P.avg (F j)) (Finset.mem_univ j0)).symm
  have hsame :
      ((Finset.univ : Finset J).erase j0).sum (fun j => P.avg (G j)) =
        ((Finset.univ : Finset J).erase j0).sum (fun j => P.avg (F j)) := by
    refine Finset.sum_congr rfl ?_
    intro j hjmem
    have hne : j ≠ j0 := (Finset.mem_erase.mp hjmem).1
    rw [hunchanged j hne]
  rw [hGsplit, hFsplit, hsame]
  linarith

theorem sum_avg_family_le_sum_avg_sub_of_single_le_sub
    [Fintype J] [DecidableEq J] [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (F G : J → Ω → ℝ) (j0 : J) {δ : ℝ}
    (hj : P.avg (G j0) ≤ P.avg (F j0) - δ)
    (hunchanged : ∀ j : J, j ≠ j0 → G j = F j) :
    (∑ j : J, P.avg (G j)) ≤ (∑ j : J, P.avg (F j)) - δ := by
  classical
  have hGsplit :
      (∑ j : J, P.avg (G j)) =
        ((Finset.univ : Finset J).erase j0).sum (fun j => P.avg (G j)) +
          P.avg (G j0) := by
    exact
      (Finset.sum_erase_add
        (s := (Finset.univ : Finset J)) (a := j0)
        (f := fun j : J => P.avg (G j)) (Finset.mem_univ j0)).symm
  have hFsplit :
      (∑ j : J, P.avg (F j)) =
        ((Finset.univ : Finset J).erase j0).sum (fun j => P.avg (F j)) +
          P.avg (F j0) := by
    exact
      (Finset.sum_erase_add
        (s := (Finset.univ : Finset J)) (a := j0)
        (f := fun j : J => P.avg (F j)) (Finset.mem_univ j0)).symm
  have hsame :
      ((Finset.univ : Finset J).erase j0).sum (fun j => P.avg (G j)) =
        ((Finset.univ : Finset J).erase j0).sum (fun j => P.avg (F j)) := by
    refine Finset.sum_congr rfl ?_
    intro j hjmem
    have hne : j ≠ j0 := (Finset.mem_erase.mp hjmem).1
    rw [hunchanged j hne]
  rw [hGsplit, hFsplit, hsame]
  linarith

/--
Upper one-step regularization for a finite family.

Let `F` be a `[0,1]`-valued family, let every fiber atom have mass at least `α ≥ 0`, and let
member `j0` have coordinate influence at least `τ`. Then there is an upper fiber selector for
`j0` such that the updated family agrees with `F` off `j0`, stays in `[0,1]`, dominates `F`
pointwise, the mean of member `j0` and the total mean potential rise by at least `ατ`, and the
expectation of the pointwise product can only increase.
-/
theorem exists_upperRegularizedFamily_step
    [Fintype Base] [Fintype Fiber] [Nonempty Fiber]
    [Fintype J] [DecidableEq J]
    {Pbase : FiniteProbabilityMass Base}
    {Pfiber : FiniteProbabilityMass Fiber} {α τ : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast Pfiber α)
    (F : J → Base × Fiber → ℝ)
    (hF : ∀ j : J, ∀ z : Base × Fiber, 0 ≤ F j z ∧ F j z ≤ 1)
    (j0 : J)
    (hτ : τ ≤ coordinateInfluence Pbase Pfiber (F j0)) :
    ∃ upper : Base → Fiber,
      (∀ j : J, j ≠ j0 → upperRegularizedFamily F j0 upper j = F j) ∧
      (∀ j : J, ∀ z : Base × Fiber,
        F j z ≤ upperRegularizedFamily F j0 upper j z) ∧
      (∀ j : J, ∀ z : Base × Fiber,
        0 ≤ upperRegularizedFamily F j0 upper j z ∧
          upperRegularizedFamily F j0 upper j z ≤ 1) ∧
      (productMass Pbase Pfiber).avg
          (upperRegularizedFamily F j0 upper j0)
        ≥ (productMass Pbase Pfiber).avg (F j0) + α * τ ∧
      (∑ j : J, (productMass Pbase Pfiber).avg
          (upperRegularizedFamily F j0 upper j))
        ≥ (∑ j : J, (productMass Pbase Pfiber).avg (F j)) + α * τ ∧
      (productMass Pbase Pfiber).avg (indexedPointwiseProduct F)
        ≤ (productMass Pbase Pfiber).avg
          (indexedPointwiseProduct (upperRegularizedFamily F j0 upper)) := by
  classical
  rcases exists_upperReplacement_avg_ge_avg_add
    hα_nonneg hα (F j0) (fun z => (hF j0 z).1) (fun z => (hF j0 z).2) hτ with
    ⟨upper, hupper, havg⟩
  refine ⟨upper, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [upperRegularizedFamily, Function.update, hj]
  · intro j z
    by_cases hj : j = j0
    · subst j
      simpa [upperRegularizedFamily, fiberUpperReplacement] using hupper z.1 z.2
    · simp [upperRegularizedFamily, Function.update, hj]
  · intro j z
    by_cases hj : j = j0
    · subst j
      simpa [upperRegularizedFamily, fiberUpperReplacement] using
        hF j0 (z.1, upper z.1)
    · simpa [upperRegularizedFamily, Function.update, hj] using hF j z
  · simpa [upperRegularizedFamily] using havg
  · have hsingle :
        (productMass Pbase Pfiber).avg
            (upperRegularizedFamily F j0 upper j0)
          ≥ (productMass Pbase Pfiber).avg (F j0) + α * τ := by
      simpa [upperRegularizedFamily] using havg
    have hunchanged :
        ∀ j : J, j ≠ j0 → upperRegularizedFamily F j0 upper j = F j := by
      intro j hj
      simp [upperRegularizedFamily, Function.update, hj]
    exact
      sum_avg_family_ge_sum_avg_add_of_single_ge_add
        (P := productMass Pbase Pfiber) F
        (upperRegularizedFamily F j0 upper) j0 hsingle hunchanged
  · exact
      avg_indexedPointwiseProduct_mono_of_nonneg_of_le
        (productMass Pbase Pfiber) F (upperRegularizedFamily F j0 upper)
        (fun j z => (hF j z).1)
        (by
          intro j z
          by_cases hj : j = j0
          · subst j
            simpa [upperRegularizedFamily, fiberUpperReplacement] using
              hupper z.1 z.2
          · simp [upperRegularizedFamily, Function.update, hj])

/--
Lower one-step regularization for a finite family.

Under the hypotheses of `exists_upperRegularizedFamily_step`, there is a lower fiber selector
for `j0` such that the updated family agrees with `F` off `j0`, stays in `[0,1]`, is dominated
by `F` pointwise, the mean of member `j0` and the total mean potential drop by at least `ατ`,
and the expectation of the pointwise product can only decrease.
-/
theorem exists_lowerRegularizedFamily_step
    [Fintype Base] [Fintype Fiber] [Nonempty Fiber]
    [Fintype J] [DecidableEq J]
    {Pbase : FiniteProbabilityMass Base}
    {Pfiber : FiniteProbabilityMass Fiber} {α τ : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast Pfiber α)
    (F : J → Base × Fiber → ℝ)
    (hF : ∀ j : J, ∀ z : Base × Fiber, 0 ≤ F j z ∧ F j z ≤ 1)
    (j0 : J)
    (hτ : τ ≤ coordinateInfluence Pbase Pfiber (F j0)) :
    ∃ lower : Base → Fiber,
      (∀ j : J, j ≠ j0 → lowerRegularizedFamily F j0 lower j = F j) ∧
      (∀ j : J, ∀ z : Base × Fiber,
        lowerRegularizedFamily F j0 lower j z ≤ F j z) ∧
      (∀ j : J, ∀ z : Base × Fiber,
        0 ≤ lowerRegularizedFamily F j0 lower j z ∧
          lowerRegularizedFamily F j0 lower j z ≤ 1) ∧
      (productMass Pbase Pfiber).avg
          (lowerRegularizedFamily F j0 lower j0)
        ≤ (productMass Pbase Pfiber).avg (F j0) - α * τ ∧
      (∑ j : J, (productMass Pbase Pfiber).avg
          (lowerRegularizedFamily F j0 lower j))
        ≤ (∑ j : J, (productMass Pbase Pfiber).avg (F j)) - α * τ ∧
      (productMass Pbase Pfiber).avg
          (indexedPointwiseProduct (lowerRegularizedFamily F j0 lower))
        ≤ (productMass Pbase Pfiber).avg (indexedPointwiseProduct F) := by
  classical
  rcases exists_lowerReplacement_avg_le_avg_sub
    hα_nonneg hα (F j0) (fun z => (hF j0 z).1) (fun z => (hF j0 z).2) hτ with
    ⟨lower, hlower, havg⟩
  refine ⟨lower, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp [lowerRegularizedFamily, Function.update, hj]
  · intro j z
    by_cases hj : j = j0
    · subst j
      simpa [lowerRegularizedFamily, fiberLowerReplacement] using hlower z.1 z.2
    · simp [lowerRegularizedFamily, Function.update, hj]
  · intro j z
    by_cases hj : j = j0
    · subst j
      simpa [lowerRegularizedFamily, fiberLowerReplacement] using
        hF j0 (z.1, lower z.1)
    · simpa [lowerRegularizedFamily, Function.update, hj] using hF j z
  · simpa [lowerRegularizedFamily] using havg
  · have hsingle :
        (productMass Pbase Pfiber).avg
            (lowerRegularizedFamily F j0 lower j0)
          ≤ (productMass Pbase Pfiber).avg (F j0) - α * τ := by
      simpa [lowerRegularizedFamily] using havg
    have hunchanged :
        ∀ j : J, j ≠ j0 → lowerRegularizedFamily F j0 lower j = F j := by
      intro j hj
      simp [lowerRegularizedFamily, Function.update, hj]
    exact
      sum_avg_family_le_sum_avg_sub_of_single_le_sub
        (P := productMass Pbase Pfiber) F
        (lowerRegularizedFamily F j0 lower) j0 hsingle hunchanged
  · exact
      avg_indexedPointwiseProduct_mono_of_nonneg_of_le
        (productMass Pbase Pfiber) (lowerRegularizedFamily F j0 lower) F
        (by
          intro j z
          by_cases hj : j = j0
          · subst j
            simpa [lowerRegularizedFamily, fiberLowerReplacement] using
              (hF j0 (z.1, lower z.1)).1
          · simpa [lowerRegularizedFamily, Function.update, hj] using
              (hF j z).1)
        (by
          intro j z
          by_cases hj : j = j0
          · subst j
            simpa [lowerRegularizedFamily, fiberLowerReplacement] using
              hlower z.1 z.2
          · simp [lowerRegularizedFamily, Function.update, hj])

end FiniteProbabilityMass

end

end Invariance.Mossel
