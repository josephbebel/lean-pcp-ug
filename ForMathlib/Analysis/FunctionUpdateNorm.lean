import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ForMathlib.Analysis.SpecialFunctions.RpowSumBound

/-!
# Norm bounds for coordinate updates

Bounds on the sup-norm of `Function.update z i t` for `z : Fin n → ℝ` in terms of `‖z‖` and `|t|`,
including squared and real-power forms.
-/

namespace ForMathlib
/-- Updating one coordinate of `z : Fin n → ℝ` gives sup-norm at most `max ‖z‖ |t|`:
`‖Function.update z i t‖ ≤ max ‖z‖ |t|`. -/
lemma norm_update_le_max {n : ℕ} (z : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ‖Function.update z i t‖ ≤ max ‖z‖ |t| := by
  rw [pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg z))]
  intro j; by_cases hj : j = i
  · subst hj; simp only [Function.update_self, Real.norm_eq_abs]; exact le_max_right _ _
  · rw [Function.update_of_ne hj]; exact (norm_le_pi_norm z j).trans (le_max_left _ _)

open Real in
/-- The sup-norm of `Function.update z i t` is bounded by `‖z‖ + |t|`. -/
lemma norm_update_le_add {n : ℕ} (z : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ‖Function.update z i t‖ ≤ ‖z‖ + |t| := by
  calc ‖Function.update z i t‖
      ≤ max ‖z‖ |t| := norm_update_le_max z i t
    _ ≤ ‖z‖ + |t| := max_le_add_of_nonneg (norm_nonneg _) (abs_nonneg _)

/-- For the sup-norm on `Fin n → ℝ`, `‖Function.update z i t‖² ≤ ‖z‖² + t²`. -/
lemma norm_sq_update_le {n : ℕ} (z : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    ‖Function.update z i t‖^2 ≤ ‖z‖^2 + t^2 := by
  have h_max_sq : (max ‖z‖ |t|)^2 ≤ ‖z‖^2 + t^2 := by
    rcases le_or_gt ‖z‖ |t| with hz | hz
    · simp only [max_eq_right hz, sq_abs]; linarith [sq_nonneg ‖z‖]
    · simp only [max_eq_left (le_of_lt hz)]; linarith [sq_nonneg t]
  calc ‖Function.update z i t‖^2
      ≤ (max ‖z‖ |t|)^2 :=
        sq_le_sq'
          ((neg_nonpos.mpr (le_max_of_le_left (norm_nonneg z))).trans (norm_nonneg _))
          (norm_update_le_max z i t)
    _ ≤ ‖z‖^2 + t^2 := h_max_sq

/-- For the sup-norm on `Fin n → ℝ` and a real exponent `m ≥ 0`,
`‖Function.update z i t‖^m ≤ 2^m * (‖z‖^m + |t|^m)`. -/
lemma norm_rpow_update_le {n : ℕ} (z : Fin n → ℝ) (i : Fin n) (t : ℝ) (m : ℝ) (hm : 0 ≤ m) :
    ‖Function.update z i t‖^m ≤ 2^m * (‖z‖^m + |t|^m) :=
  calc ‖Function.update z i t‖^m
      ≤ (‖z‖ + |t|)^m := Real.rpow_le_rpow (norm_nonneg _) (norm_update_le_add z i t) hm
    _ ≤ 2^m * (‖z‖^m + |t|^m) :=
        add_rpow_le_two_rpow_mul_add_rpow hm (norm_nonneg _) (abs_nonneg _)
end ForMathlib
