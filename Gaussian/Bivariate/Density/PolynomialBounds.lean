import Gaussian.Bivariate.Density.Differentiability
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Polynomial-Gaussian product bounds

Two elementary numerical bounds used in estimating derivatives of the bivariate Gaussian PDF:
`(3|x|/2) · exp(-x²/32) ≤ 6/√e` and `2/e + |y|/√e + 1 ≤ 2 + 2y²`. -/

/-! ### Arithmetic helper lemmas -/

/-- `17/(8e) < 1`, given `e > 17/8`. -/
private lemma div_17_8e_lt_one (h_e_gt : Real.exp 1 > 17 / 8) : 17 / (8 * Real.exp 1) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith

/-- `1 - 17/(8e) > 0`, given `e > 17/8`. -/
private lemma one_sub_17_div_8e_pos (h_e_gt : Real.exp 1 > 17 / 8) : 1 - 17 / (8 * Real.exp 1) > 0 := by
  have h := div_17_8e_lt_one h_e_gt
  linarith

/-- `2t² - t/√e + 1 - 2/e ≥ 0`, from its completed-square form
`2(t - 1/(4√e))² + 1 - 17/(8e)` and `1 - 17/(8e) > 0`. -/
private lemma completed_square_ineq (t : ℝ) (h_sq_nonneg : 2 * (t - 1 / (4 * Real.sqrt (Real.exp 1)))^2 ≥ 0)
    (h_min_pos : 1 - 17 / (8 * Real.exp 1) > 0)
    (h_complete : 2 * t^2 - t / Real.sqrt (Real.exp 1) + 1 - 2 / Real.exp 1 =
        2 * (t - 1 / (4 * Real.sqrt (Real.exp 1)))^2 + 1 - 17 / (8 * Real.exp 1)) :
    2 * t^2 - t / Real.sqrt (Real.exp 1) + 1 - 2 / Real.exp 1 ≥ 0 := by
  rw [h_complete]
  linarith

/-- Rearrangement: `2t² - t/√e + 1 - 2/e ≥ 0` gives `t/√e ≤ 1 - 2/e + 2t²`. -/
private lemma key_ineq_to_suffices (t : ℝ)
    (h_key : 2 * t^2 - t / Real.sqrt (Real.exp 1) + 1 - 2 / Real.exp 1 ≥ 0) :
    t / Real.sqrt (Real.exp 1) ≤ 1 - 2 / Real.exp 1 + 2 * t^2 := by
  linarith

/-- Rearrangement: `|y|/√e ≤ 1 - 2/e + 2y²` gives `2/e + |y|/√e + 1 ≤ 2 + 2y²`. -/
private lemma suffices_to_goal (y : ℝ)
    (h_suffices : |y| / Real.sqrt (Real.exp 1) ≤ 1 - 2 / Real.exp 1 + 2 * y^2) :
    2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1 ≤ 2 + 2 * y^2 := by
  linarith

/-! ### Main bounds -/

/-- For every real `x`, `(3|x|/2) · exp(-x²/32) ≤ 6/√e`.

The bound `|u| · exp(-c u²) ≤ 1/√(2ce)` (`abs_mul_exp_neg_sq_le`) with `c = 1/32` gives
`|x| · exp(-x²/32) ≤ 4/√e`; multiply by `3/2`. -/
lemma poly_gauss_product_bound (x : ℝ) :
    3 * |x| / 2 * Real.exp (-x^2/32) ≤ 6 / Real.sqrt (Real.exp 1) := by
  -- |u| * exp(-u²/32) ≤ 1/√(2 · (1/32) · e) = 4/√e
  have h_max := abs_mul_exp_neg_sq_le (1/32) (by norm_num : (0:ℝ) < 1/32) x
  have h_simp : 1 / Real.sqrt (2 * (1/32) * Real.exp 1) = 4 / Real.sqrt (Real.exp 1) := by
    have h1 : 2 * (1/32 : ℝ) * Real.exp 1 = Real.exp 1 / 16 := by ring
    rw [h1, Real.sqrt_div (Real.exp_nonneg 1)]
    have h2 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
    rw [h2]
    have h_sqrt_e_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
    field_simp
  calc 3 * |x| / 2 * Real.exp (-x^2/32)
      = 3/2 * (|x| * Real.exp (-(1/32) * x^2)) := by
        have h_exp_eq : -x^2/32 = -(1/32) * x^2 := by ring
        rw [h_exp_eq]; ring
    _ ≤ 3/2 * (1 / Real.sqrt (2 * (1/32) * Real.exp 1)) := by
        apply mul_le_mul_of_nonneg_left h_max (by norm_num)
    _ = 3/2 * (4 / Real.sqrt (Real.exp 1)) := by rw [h_simp]
    _ = 6 / Real.sqrt (Real.exp 1) := by ring

/-- For every real `y`, `2/e + |y|/√e + 1 ≤ 2 + 2y²`.

The quadratic `g(t) = 1 - 2/e + 2t² - t/√e` has minimum `1 - 17/(8e) > 0` at `t = 1/(4√e)`;
apply this to `t = |y|`. -/
lemma poly_bound_le_quadratic (y : ℝ) :
    2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1 ≤ 2 + 2 * y^2 := by
  have h_e_pos : Real.exp 1 > 0 := Real.exp_pos 1
  have h_e_gt_17_8 : Real.exp 1 > 17 / 8 := exp_one_gt_17_div_8
  have h_sqrt_e_pos : Real.sqrt (Real.exp 1) > 0 := Real.sqrt_pos.mpr h_e_pos
  have h_sqrt_e_ne : Real.sqrt (Real.exp 1) ≠ 0 := ne_of_gt h_sqrt_e_pos
  set t := |y| with ht_def
  have ht_nonneg : t ≥ 0 := abs_nonneg y
  have h_min_pos : 1 - 17 / (8 * Real.exp 1) > 0 := one_sub_17_div_8e_pos h_e_gt_17_8
  -- Complete the square: 2t² - t/√e + 1 - 2/e = 2(t - 1/(4√e))² + 1 - 17/(8e)
  have h_key : 2 * t^2 - t / Real.sqrt (Real.exp 1) + 1 - 2 / Real.exp 1 ≥ 0 := by
    have h_sqrt_sq : Real.sqrt (Real.exp 1) ^ 2 = Real.exp 1 := Real.sq_sqrt (le_of_lt h_e_pos)
    have h_complete : 2 * t^2 - t / Real.sqrt (Real.exp 1) + 1 - 2 / Real.exp 1 =
        2 * (t - 1 / (4 * Real.sqrt (Real.exp 1)))^2 + 1 - 17 / (8 * Real.exp 1) := by
      field_simp [h_sqrt_e_ne, ne_of_gt h_e_pos]
      ring_nf
      rw [h_sqrt_sq]
      ring
    have h_sq_nonneg : 2 * (t - 1 / (4 * Real.sqrt (Real.exp 1)))^2 ≥ 0 := by positivity
    exact completed_square_ineq t h_sq_nonneg h_min_pos h_complete
  have h_suffices : t / Real.sqrt (Real.exp 1) ≤ 1 - 2 / Real.exp 1 + 2 * t^2 :=
    key_ineq_to_suffices t h_key
  have hy_eq : t = |y| := ht_def
  rw [hy_eq, sq_abs] at h_suffices
  exact suffices_to_goal y h_suffices

end Gaussian
