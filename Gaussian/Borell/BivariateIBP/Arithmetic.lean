import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Star.Real
import Gaussian.Integrability.PolynomialProduct

/-!
# Elementary inequalities for the bivariate integration by parts

Small real-number inequalities (polynomial-growth envelopes and exponent comparisons) used in
the integrability estimates of the `Gaussian.Borell.BivariateIBP` modules. Stating each as a lemma
keeps the `linarith`/`nlinarith` calls in the main proofs small.
-/

open Finset

namespace Gaussian

open BigOperators Real

variable {n r : ℕ}

open Classical

/-- `4ab ≤ 8ab` for nonnegative `a`, `b`. -/
lemma four_le_eight_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * a * b ≤ 8 * a * b := by nlinarith

/-- `1 + x^a + (1 + x^b) ≤ 4 (1 + x^{max a b})` for `x ≥ 0` and `a, b ≥ 0`. -/
lemma poly_sum_le_max {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    1 + x^a + (1 + x^b) ≤ 4 * (1 + x^(max a b)) := by
  by_cases hz : x ≤ 1
  · have h1 : x^a ≤ 1 := Real.rpow_le_one hx hz ha
    have h2 : x^b ≤ 1 := Real.rpow_le_one hx hz hb
    have h3 : x^(max a b) ≥ 0 := Real.rpow_nonneg hx _
    linarith
  · push Not at hz
    have h1 : x^a ≤ x^(max a b) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hz) (le_max_left _ _)
    have h2 : x^b ≤ x^(max a b) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hz) (le_max_right _ _)
    have h3 : (1 : ℝ) ≤ x^(max a b) := Real.one_le_rpow (le_of_lt hz) (le_max_of_le_left ha)
    linarith

/-! ## Further elementary bounds -/

/-- If x^m ≤ 1 then 1 + x^m ≤ 2. -/
lemma one_add_le_two_of_rpow_le_one {x m : ℝ} (h : x^m ≤ 1) : 1 + x^m ≤ 2 := by linarith

/-- If x^m ≤ 1 and C > 0 then C * (1 + x^m) ≤ 2 * C. -/
lemma mul_one_add_le_two_mul {C x m : ℝ} (hC : 0 < C) (h : x^m ≤ 1) :
    C * (1 + x^m) ≤ 2 * C := by nlinarith

/-- 1 ≤ 1 + x^m when x^m ≥ 0. -/
lemma one_le_one_add_rpow {x m : ℝ} (h : 0 ≤ x^m) : 1 ≤ 1 + x^m := by linarith

/-- C * 1 ≤ C * (1 + x^m) when C ≥ 0 and x^m ≥ 0. -/
lemma mul_one_le_mul_one_add_rpow {C x m : ℝ} (hC : 0 ≤ C) (h : 0 ≤ x^m) :
    C * 1 ≤ C * (1 + x^m) := by nlinarith

/-- If 1 ≤ a then 1 ≤ a + a. -/
lemma one_le_double_of_one_le {a : ℝ} (h : 1 ≤ a) : 1 ≤ a + a := by linarith

/-- If 1 ≤ a then 1 + a ≤ a + a. -/
lemma one_add_le_double_of_one_le {a : ℝ} (h : 1 ≤ a) : 1 + a ≤ a + a := by linarith

/-- `a ≤ 1 + a`. -/
lemma le_one_add_self' {a : ℝ} : a ≤ 1 + a := by linarith

/-- 0 ≤ 1 + a when a ≥ 0. -/
lemma nonneg_one_add {a : ℝ} (h : 0 ≤ a) : 0 ≤ 1 + a := by linarith

/-- From 1 < x we get 0 < x. -/
lemma pos_of_one_lt {x : ℝ} (h : 1 < x) : 0 < x := by linarith

/-- If `0 ≤ a` and `0 ≤ b` then `0 ≤ a + 1 + b`. -/
lemma nonneg_add_one_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + 1 + b := by linarith

/-- `mf ≤ mf + 1 + mg` when `0 ≤ mg`. -/
lemma le_add_one_add_right {mf mg : ℝ} (hmg : 0 ≤ mg) : mf ≤ mf + 1 + mg := by linarith

/-- `mg ≤ mf + 1 + mg` when `0 ≤ mf`. -/
lemma le_add_one_add_left {mf mg : ℝ} (hmf : 0 ≤ mf) : mg ≤ mf + 1 + mg := by linarith

/-- `1 ≤ mf + 1 + mg` when `mf, mg ≥ 0`. -/
lemma one_le_add_one_add {mf mg : ℝ} (hmf : 0 ≤ mf) (hmg : 0 ≤ mg) : 1 ≤ mf + 1 + mg := by linarith

end Gaussian
