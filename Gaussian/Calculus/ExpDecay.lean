import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Exponential decay bounds

Elementary identities and bounds for `exp(-b²/2)`, `exp(-z²/4)` and `exp(-2t)`.
-/

namespace Gaussian
/-- For any b, exp(-b²/2) ≤ 1. -/
lemma exp_neg_half_sq_le_one (b : ℝ) : Real.exp (-b^2 / 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg b])

/-- For any b, exp(-b²/4) ≤ 1. -/
lemma exp_neg_quarter_sq_le_one (b : ℝ) : Real.exp (-b^2 / 4) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg b])

/-- Reformulation: exp(z²/4) * exp(-(z²/2)) = exp(-(1/4)*z²). -/
lemma exp_mul_to_neg_quarter (z : ℝ) :
    Real.exp (z^2 / 4) * Real.exp (-(z^2 / 2)) = Real.exp (-(1/4) * z^2) := by
  rw [← Real.exp_add]
  ring_nf

/-- Exponential multiplication identity used in integration by parts:
`exp(z²/4) * exp(-z²/2) = exp(-z²/4)`. -/
lemma _root_.exp_quarter_mul_exp_neg_half (z : ℝ) :
    Real.exp (z^2 / 4) * Real.exp (-(z^2 / 2)) = Real.exp (-(z^2 / 4)) := by
  rw [← Real.exp_add]
  ring_nf

/-- Alternative form: `exp(z²/4 + (-z²/2)) = exp(-z²/4)`. -/
lemma exp_add_quarter_neg_half (z : ℝ) :
    Real.exp (z^2 / 4 + -(z^2 / 2)) = Real.exp (-(z^2 / 4)) := by
  congr 1
  ring

/-- `-(z²/4) = -(1/4) * z²` (normalization). -/
lemma neg_quarter_sq_eq (z : ℝ) :
    -(z^2 / 4) = -(1/4) * z^2 := by ring

/-- exp(-2t) < 1 for positive t. -/
lemma exp_neg_two_t_lt_one {t : ℝ} (ht : 0 < t) : Real.exp (-2 * t) < 1 := by
  rw [Real.exp_lt_one_iff]
  linarith

/-- 1 - exp(-2t) > 0 for positive t. -/
lemma _root_.one_sub_exp_neg_two_t_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-2 * t) := by
  have h := exp_neg_two_t_lt_one ht
  linarith
end Gaussian
