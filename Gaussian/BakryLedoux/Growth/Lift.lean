import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Polynomial growth exponent lifting

`polyGrowth_lift_exponent`: a bound `a ≤ C(1 + t^m₁)` implies `a ≤ 2C(1 + t^m)` for every
`m ≥ m₁`. It is used by the growth estimates of the Bakry–Ledoux argument and of Bobkov's
inequality.
-/

namespace Gaussian

open Real

/-- Lift a polynomial growth bound to a larger exponent, at the cost of a factor 2: if
`a ≤ C * (1 + t^m₁)` and `0 ≤ m₁ ≤ m`, then `a ≤ 2 * C * (1 + t^m)` for `t ≥ 0`.
For `t ≤ 1` this uses `1 + t^m₁ ≤ 2 ≤ 2(1 + t^m)`; for `t > 1`, monotonicity in the exponent. -/
lemma polyGrowth_lift_exponent {a C t m₁ m : ℝ} (ha : a ≤ C * (1 + t^m₁))
    (ht : 0 ≤ t) (hC : 0 ≤ C) (hm₁ : 0 ≤ m₁) (_hm : 0 ≤ m) (hm₁_le : m₁ ≤ m) :
    a ≤ 2 * C * (1 + t^m) := by
  have h_rpow_m₁ : 0 ≤ t^m₁ := Real.rpow_nonneg ht m₁
  have h_rpow_m : 0 ≤ t^m := Real.rpow_nonneg ht m
  have h_base : 1 ≤ 1 + t^m := by linarith
  by_cases ht1 : t ≤ 1
  · have h1 : t^m₁ ≤ 1 := Real.rpow_le_one ht ht1 hm₁
    have h2 : 1 + t^m₁ ≤ 2 := by linarith
    calc a ≤ C * (1 + t^m₁) := ha
      _ ≤ C * 2 := by exact mul_le_mul_of_nonneg_left h2 hC
      _ = 2 * C := by ring
      _ ≤ 2 * C * (1 + t^m) := by nlinarith
  · push Not at ht1
    have h1 : t^m₁ ≤ t^m := Real.rpow_le_rpow_of_exponent_le (le_of_lt ht1) hm₁_le
    have h2 : 1 + t^m₁ ≤ 1 + t^m := by linarith
    have h3 : 1 + t^m ≤ 2 * (1 + t^m) := by linarith
    calc a ≤ C * (1 + t^m₁) := ha
      _ ≤ C * (1 + t^m) := by exact mul_le_mul_of_nonneg_left h2 hC
      _ ≤ C * (2 * (1 + t^m)) := by exact mul_le_mul_of_nonneg_left h3 hC
      _ = 2 * C * (1 + t^m) := by ring

end Gaussian
