import Gaussian.RobustBorell.ExpSquared.ScaledD0
import Gaussian.RobustBorell.ExpSquared.Numeric

/-!
# Scalar lemmas for the β-scaled moment bound

`Gaussian.RobustBorell.oneFuncExpSquared_bound_paper_scaledD0_of_numeric` derives the β-scaled
moment bound from two scalar inequalities:

* `h_pref`, bounding the prefactor `sqrt(2/(1-A))` by `(16π)^x`, and
* `h_M2`, comparing the median terms `β M²/((1+ρ)(1-A)) ≤ β M²/2` in the exponent.

This file proves `h_pref` from a logarithmic inequality, and `h_M2` in the cases `M = 0` and
`β = 0`.
-/

namespace Gaussian.RobustBorell

open Real

noncomputable section

/-! ## The base `16π` -/

lemma sixteen_mul_pi_pos : 0 < (16 * Real.pi : ℝ) := by nlinarith [Real.pi_pos]

lemma sixteen_mul_pi_ne_zero : (16 * Real.pi : ℝ) ≠ 0 :=
  (sixteen_mul_pi_pos).ne'

/-! ## The prefactor inequality `h_pref` -/

/-- If `base > 0`, `lhs > 0` and `log lhs ≤ x * log base`, then `lhs ≤ base^x`. -/
lemma le_rpow_of_log_le
    {base lhs x : ℝ} (hbase : 0 < base) (hlhs : 0 < lhs)
    (hlog : Real.log lhs ≤ x * Real.log base) :
    lhs ≤ base ^ x := by
  -- Rewrite both sides as exponentials and use monotonicity of `exp`.
  have := Real.exp_le_exp.2 hlog
  simpa [Real.exp_log hlhs, Real.rpow_def_of_pos hbase, mul_comm] using this

/-- `h_pref` from its logarithmic form: for `A < 1`, if
`log sqrt(2/(1-A)) ≤ x * log(16π)`, then `sqrt(2/(1-A)) ≤ (16π)^x`. -/
lemma sqrt_two_div_one_sub_le_rpow_of_log_le
    {A x : ℝ} (hA : A < 1)
    (hlog :
      Real.log (Real.sqrt (2 / (1 - A))) ≤ x * Real.log (16 * Real.pi)) :
    Real.sqrt (2 / (1 - A)) ≤ (16 * Real.pi) ^ x := by
  have hbase : 0 < (16 * Real.pi : ℝ) := sixteen_mul_pi_pos
  have hden_pos : 0 < (1 - A : ℝ) := sub_pos.2 hA
  have hlhs : 0 < Real.sqrt (2 / (1 - A)) := by
    have : 0 < (2 / (1 - A) : ℝ) := by
      exact div_pos (by norm_num) hden_pos
    exact Real.sqrt_pos.2 this
  exact le_rpow_of_log_le (base := (16 * Real.pi : ℝ)) (lhs := Real.sqrt (2 / (1 - A))) (x := x)
    hbase hlhs hlog

/-!
## The median inequality `h_M2`

The inequality `β M²/((1+ρ)(1-A)) ≤ β M²/2` holds when `M = 0` or `β = 0`. For `0 < ρ < 1` and
`0 ≤ A < 1` one has `(1+ρ)(1-A) < 2`, so these are the only cases with `β ≥ 0` in which it holds.
-/

lemma h_M2_of_M_eq_zero
    {ρ β L M : ℝ} (hM : M = 0) :
    β * M ^ 2 / ((1 + ρ) * (1 - (4 * β / (1 + ρ)) * L ^ 2)) ≤ β * M ^ 2 / 2 := by
  simp [hM]

lemma h_M2_of_beta_eq_zero
    {ρ β L M : ℝ} (hβ : β = 0) :
    β * M ^ 2 / ((1 + ρ) * (1 - (4 * β / (1 + ρ)) * L ^ 2)) ≤ β * M ^ 2 / 2 := by
  simp [hβ]
end
end Gaussian.RobustBorell
