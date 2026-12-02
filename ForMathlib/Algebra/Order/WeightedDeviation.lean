import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted averages of near-one factors

If nonnegative weights sum to `1` and each factor is within `E` of `1`, so is the weighted sum.
-/

open Finset

namespace ForMathlib

open BigOperators Real

/-- If nonnegative weights sum to `1` and every correction factor is within `E` of `1`, then
the weighted corrected sum is within `E` of `1`. -/
lemma abs_sum_weight_mul_corr_sub_one_le {ι : Type*} [Fintype ι]
    (w corr : ι → ℝ) (E : ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : (∑ i, w i) = 1)
    (hcorr : ∀ i, |corr i - 1| ≤ E) :
    |(∑ i, w i * corr i) - 1| ≤ E := by
  classical
  have hdiff :
      (∑ i, w i * corr i) - 1 = ∑ i, w i * (corr i - 1) := by
    have hsum_sub :
        (∑ i, w i * corr i) - (∑ i, w i) =
          ∑ i, (w i * corr i - w i) := by
      simp
    have hterm :
        (∑ i, (w i * corr i - w i)) = ∑ i, w i * (corr i - 1) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    calc
      (∑ i, w i * corr i) - 1
          = (∑ i, w i * corr i) - ∑ i, w i := by rw [hw_sum]
      _ = ∑ i, (w i * corr i - w i) := hsum_sub
      _ = ∑ i, w i * (corr i - 1) := hterm
  have h_abs :
      |∑ i, w i * (corr i - 1)| ≤ ∑ i, |w i * (corr i - 1)| := by
    simpa using
      (Finset.abs_sum_le_sum_abs
        (s := (Finset.univ : Finset ι))
        (f := fun i => w i * (corr i - 1)))
  have h_terms :
      (∑ i, |w i * (corr i - 1)|) ≤ ∑ i, w i * E := by
    refine Finset.sum_le_sum ?_
    intro i _
    have hw_abs : |w i| = w i := abs_of_nonneg (hw_nonneg i)
    calc
      |w i * (corr i - 1)| = |w i| * |corr i - 1| := by
        rw [abs_mul]
      _ = w i * |corr i - 1| := by
        rw [hw_abs]
      _ ≤ w i * E := mul_le_mul_of_nonneg_left (hcorr i) (hw_nonneg i)
  have h_weighted_E : (∑ i, w i * E) = E := by
    calc
      (∑ i, w i * E) = (∑ i, w i) * E := by
        simpa using
          (Finset.sum_mul (s := (Finset.univ : Finset ι)) (f := w) (a := E)).symm
      _ = E := by
        rw [hw_sum]
        simp
  calc
    |(∑ i, w i * corr i) - 1|
        = |∑ i, w i * (corr i - 1)| := by rw [hdiff]
    _ ≤ ∑ i, |w i * (corr i - 1)| := h_abs
    _ ≤ ∑ i, w i * E := h_terms
    _ = E := h_weighted_E

end ForMathlib
