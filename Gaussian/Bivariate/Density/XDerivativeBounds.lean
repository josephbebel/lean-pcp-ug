import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.DerivativeBounds
import Gaussian.Bivariate.Density.PolynomialBounds
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Bivariate.Density.XDerivativeHelpers
import Gaussian.Bivariate.Density.PDFProperties
import Gaussian.Bivariate.Density.QuadraticForm
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Bounds on the x-derivative of the bivariate Gaussian PDF

An integrable envelope for `∂f/∂x` of the bivariate Gaussian density `f_t(x, b)`, uniform in the
correlation `t` near a fixed `ρ ∈ (0, 1)`. It is the domination hypothesis for differentiating
under the integral sign in the proof of Plackett's formula.

## Main results

* `variance_lower_bound_in_ball`: `1 - t² ≥ (1 - ρ²)/2` for `t` within `(1 - ρ²)/4` of `ρ`.
* `large_x_option_a_bound`: the envelope for `|x| > 2|b| + 2`, via the substitution
  `z = (x - tb)/√(1 - t²)`.
* `large_x_coefficient_bound`: a coefficient inequality of the form
  `(2π√(1-(ρ+ε)²))⁻¹ (3|x|/2) e^{-b²/2} ≤ C (1 + x²)(1 - (ρ+ε)²)`.
* `deriv_x_bivariateGaussianPDF_norm_bound`: for `t` within `ε` of `ρ`,
  `‖∂f/∂x(t, x, b)‖ ≤ (1 - ρ²)⁻¹ (10 + 10(|b|+1)²)(1 + x²) exp(-x²/32)`.
-/

/-- If `|ρ| < 1`, `|t| < 1`, `ε ≤ (1-ρ²)/4` and `|t - ρ| < ε`, then `1 - t² ≥ (1-ρ²)/2`.
This lets the domination constant depend on `ρ` only through `(1-ρ²)⁻¹`. -/
lemma variance_lower_bound_in_ball (ρ t ε : ℝ) (hρ_abs : |ρ| < 1) (ht_abs : |t| < 1)
    (_hε_pos : 0 < ε) (hε_small : ε ≤ (1 - ρ^2) / 4) (ht : t ∈ Metric.ball ρ ε) :
    1 - t^2 ≥ (1 - ρ^2) / 2 := by
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have h_sum_bound : |t + ρ| < 2 := abs_add_lt_two ht_abs hρ_abs
  have h_sq_diff : |t^2 - ρ^2| < 2 * ε := sq_diff_lt_two_eps ht h_sum_bound
  have h_two_eps : 2 * ε ≤ (1 - ρ^2) / 2 := by linarith
  have h_t_sq_upper : t^2 < ρ^2 + (1 - ρ^2) / 2 := t_sq_upper_bound h_sq_diff h_two_eps
  exact le_of_lt (variance_lower_bound_algebra h_t_sq_upper)

set_option maxHeartbeats 400000 in
/-- The envelope for large `|x|`: if `t` lies within `ε` of `ρ` (with `ε ≤ (1-ρ²)/4`,
`ε ≤ ρ/2`, and every point of the ball in `(-1, 1)`) and `|x| > 2|b| + 2`, then
`f_t(x, b) · |tb - x| / (1 - t²) ≤ C (1 + x²) exp(-x²/32)` with
`C = (1 - ρ²)⁻¹ (10 + 10(|b|+1)²)`.

With `z = (x - tb)/√(1 - t²)`, completing the square gives
`f_t(x, b) · |tb - x| / (1-t²) = (2π)⁻¹ · exp(-b²/2) · |z| · exp(-z²/2) / (1-t²)`: the factor
`√(1-t²)` in `|tb - x|` cancels the one in the normalizing constant. For large `|x|`,
`z² ≥ x²/4`; splitting `|z| exp(-z²/2) = |z| exp(-z²/4) · exp(-z²/4)` and using
`|z| exp(-z²/4) ≤ √(2/e)` and `exp(-z²/4) ≤ exp(-x²/16) ≤ exp(-x²/32)`, together with
`(1-t²)⁻¹ ≤ 2/(1-ρ²)`, gives the bound. -/
lemma large_x_option_a_bound (ρ b x t ε : ℝ)
    (hρ_abs : |ρ| < 1) (hσsq_pos : 0 < 1 - ρ^2)
    (hε_pos : 0 < ε) (hε_small : ε ≤ (1 - ρ^2) / 4) (hε_le_half : ε ≤ ρ / 2)
    (hε_bound : ∀ s ∈ Metric.ball ρ ε, |s| < 1)
    (ht : t ∈ Metric.ball ρ ε)
    (h_x_big : |x| > 2 * |b| + 2)
    (boundCoeff : ℝ) (h_bound_def : boundCoeff = (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2)) :
    bivariateGaussianPDF t x b * |t * b - x| / (1 - t^2) ≤
    boundCoeff * (1 + x^2) * Real.exp (-x^2 / 32) := by
  have ht_abs : |t| < 1 := hε_bound t ht
  have ht_pos : 0 < t := t_pos_of_ball (by linarith : 0 < ρ) hε_le_half ht
  have hσsq_t : 0 < 1 - t^2 := by
    have ht_lt1 : t < 1 := by rw [abs_lt] at ht_abs; exact ht_abs.2
    exact one_sub_sq_pos_of_pos_lt_one t ht_pos ht_lt1
  -- 1 - t² ≥ (1 - ρ²)/2 on the ball
  have h_var_bound : 1 - t^2 ≥ (1 - ρ^2) / 2 :=
    variance_lower_bound_in_ball ρ t ε hρ_abs ht_abs hε_pos hε_small ht
  have h_inv_var : (1 - t^2)⁻¹ ≤ 2 / (1 - ρ^2) := inv_variance_bound hσsq_pos h_var_bound
  -- For large |x|: (x - tb)² ≥ x²/4
  have h_x_sq_bound : (x - t * b)^2 ≥ x^2 / 4 := x_sub_tb_sq_ge_quarter_x_sq ht_abs h_x_big
  -- z² = (x-tb)²/(1-t²) ≥ x²/4 (since (x-tb)² ≥ x²/4 and 1-t² ≤ 1)
  have h_z_sq_bound : (x - t * b)^2 / (1 - t^2) ≥ x^2 / 4 := z_sq_ge_quarter_x_sq hσsq_t h_x_sq_bound
  unfold bivariateGaussianPDF
  -- Complete the square: f = (2π√(1-t²))⁻¹ exp(-(x-tb)²/(2(1-t²))) exp(-b²/2)
  have h_quad : x^2 - 2 * t * x * b + b^2 = (x - t*b)^2 + (1 - t^2) * b^2 := by ring
  have h_exp_split : Real.exp (-((x - t*b)^2 + (1 - t^2) * b^2) / (2 * (1 - t^2))) =
      Real.exp (-(x - t*b)^2 / (2 * (1 - t^2))) * Real.exp (-b^2/2) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [h_quad, h_exp_split]
  set zsq := (x - t * b)^2 / (1 - t^2) with hzsq_def
  have hzsq_nonneg : 0 ≤ zsq := by simp only [hzsq_def]; positivity
  have h_abs_eq : |t * b - x| = |x - t * b| := abs_sub_comm _ _
  -- Cancellation: (√(1-t²))⁻¹ · |tb-x| / (1-t²) = |z| / (1-t²) with |z| = |tb-x|/√(1-t²)
  have h_cancel : (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ *
      (Real.exp (-(x - t*b)^2 / (2 * (1 - t^2))) * Real.exp (-b^2/2)) * |t * b - x| / (1 - t^2) =
      (2 * Real.pi)⁻¹ * Real.exp (-b^2/2) *
      (|x - t * b| / Real.sqrt (1 - t^2) * Real.exp (-zsq / 2)) / (1 - t^2) := by
    have h_sqrt_pos : 0 < Real.sqrt (1 - t^2) := Real.sqrt_pos.mpr hσsq_t
    have h_exp_eq : Real.exp (-(x - t*b)^2 / (2 * (1 - t^2))) = Real.exp (-zsq / 2) := by
      congr 1; simp only [hzsq_def]; field_simp
    rw [h_exp_eq, h_abs_eq]
    have hne_sqrt : Real.sqrt (1 - t^2) ≠ 0 := ne_of_gt h_sqrt_pos
    have hne_σ : 1 - t^2 ≠ 0 := ne_of_gt hσsq_t
    field_simp [hne_sqrt, hne_σ]
  rw [h_cancel]
  have h_abs_z : |x - t * b| / Real.sqrt (1 - t^2) = Real.sqrt zsq := by
    simp only [hzsq_def]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  -- |z| exp(-z²/4) ≤ √(2/e), by `abs_mul_exp_neg_sq_le` with a = 1/4
  have h_quarter : (0 : ℝ) < 1/4 := by norm_num
  have h_z_bound : Real.sqrt zsq * Real.exp (-(1/4) * zsq) ≤
      1 / Real.sqrt (2 * (1/4) * Real.exp 1) := by
    have h1 := abs_mul_exp_neg_sq_le (1/4) h_quarter (Real.sqrt zsq)
    simp only [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hzsq_nonneg] at h1
    convert h1 using 2
  have h_sqrt_simp : 1 / Real.sqrt (2 * (1/4) * Real.exp 1) = Real.sqrt (2 / Real.exp 1) := by
    have h1 : 2 * (1/4 : ℝ) * Real.exp 1 = Real.exp 1 / 2 := by ring
    rw [h1, Real.sqrt_div (Real.exp_nonneg 1), one_div]
    have h_sqrt_e_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
    have h_sqrt_2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [inv_div, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
  -- exp(-z²/4) ≤ exp(-x²/16) since z² ≥ x²/4
  have h_exp_z_bound : Real.exp (-(1/4) * zsq) ≤ Real.exp (-x^2 / 16) :=
    Real.exp_le_exp.mpr (exp_quarter_bound_nlinarith h_z_sq_bound)
  -- Split exp(-z²/2) = exp(-z²/4) · exp(-z²/4)
  have h_exp_split2 : Real.exp (-zsq / 2) = Real.exp (-(1/4) * zsq) * Real.exp (-(1/4) * zsq) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h_abs_z, h_exp_split2]
  have h_prod_bound : Real.sqrt zsq * Real.exp (-(1/4) * zsq) * Real.exp (-(1/4) * zsq) ≤
      Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16) := by
    calc Real.sqrt zsq * Real.exp (-(1/4) * zsq) * Real.exp (-(1/4) * zsq)
        ≤ Real.sqrt (2 / Real.exp 1) * Real.exp (-(1/4) * zsq) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          calc Real.sqrt zsq * Real.exp (-(1/4) * zsq)
              ≤ 1 / Real.sqrt (2 * (1/4) * Real.exp 1) := h_z_bound
            _ = Real.sqrt (2 / Real.exp 1) := h_sqrt_simp
      _ ≤ Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16) := by
          apply mul_le_mul_of_nonneg_left h_exp_z_bound (Real.sqrt_nonneg _)
  have h_coeff_bound : (2 * Real.pi)⁻¹ * Real.sqrt (2 / Real.exp 1) * 2 ≤ 1 := by
    have h_pi_gt : Real.pi > 3 := Real.pi_gt_three
    have h_sqrt_bound : Real.sqrt (2 / Real.exp 1) ≤ 1 := sqrt_two_div_exp_one_le_one
    calc (2 * Real.pi)⁻¹ * Real.sqrt (2 / Real.exp 1) * 2
        = Real.sqrt (2 / Real.exp 1) / Real.pi := by ring
      _ ≤ 1 / Real.pi := by apply div_le_div_of_nonneg_right h_sqrt_bound (le_of_lt Real.pi_pos)
      _ ≤ 1 / 3 := by
          apply div_le_div_of_nonneg_left _ (by norm_num : (0:ℝ) < 3) (le_of_lt h_pi_gt)
          norm_num
      _ ≤ 1 := by norm_num
  -- exp(-x²/16) ≤ exp(-x²/32)
  have h_exp_16_32 : Real.exp (-x^2 / 16) ≤ Real.exp (-x^2 / 32) := exp_neg_16_le_32 x
  -- boundCoeff ≥ 10/(1-ρ²) ≥ 2/(1-ρ²)
  have h_boundCoeff_ge : boundCoeff ≥ 2 / (1 - ρ^2) := by
    rw [h_bound_def]; exact boundCoeff_ge_two_div hσsq_pos
  have h_prod_bound' : Real.sqrt zsq * (Real.exp (-(1/4) * zsq) * Real.exp (-(1/4) * zsq)) ≤
      Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16) := by
    calc Real.sqrt zsq * (Real.exp (-(1/4) * zsq) * Real.exp (-(1/4) * zsq))
        = Real.sqrt zsq * Real.exp (-(1/4) * zsq) * Real.exp (-(1/4) * zsq) := by ring
      _ ≤ Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16) := h_prod_bound
  calc (2 * Real.pi)⁻¹ * Real.exp (-b^2/2) *
          (Real.sqrt zsq * (Real.exp (-(1/4) * zsq) * Real.exp (-(1/4) * zsq))) / (1 - t^2)
      ≤ (2 * Real.pi)⁻¹ * 1 * (Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16)) / (1 - t^2) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_t)
        apply mul_le_mul _ h_prod_bound' (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left (exp_neg_sq_div_two_le_one b) (by positivity)
    _ = (2 * Real.pi)⁻¹ * Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16) / (1 - t^2) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16) * (2 / (1 - ρ^2)) := by
        have h1 : 1 / (1 - t^2) ≤ 2 / (1 - ρ^2) := by
          rw [one_div]
          exact h_inv_var
        calc (2 * Real.pi)⁻¹ * Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16) / (1 - t^2)
            = (2 * Real.pi)⁻¹ * Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16) * (1 / (1 - t^2)) := by ring
          _ ≤ (2 * Real.pi)⁻¹ * Real.sqrt (2 / Real.exp 1) * Real.exp (-x^2 / 16) * (2 / (1 - ρ^2)) := by
              apply mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 * Real.pi)⁻¹ * Real.sqrt (2 / Real.exp 1) * 2 / (1 - ρ^2) * Real.exp (-x^2 / 16) := by ring
    _ ≤ 1 / (1 - ρ^2) * Real.exp (-x^2 / 16) := by
        have h_coeff : (2 * Real.pi)⁻¹ * Real.sqrt (2 / Real.exp 1) * 2 / (1 - ρ^2) ≤ 1 / (1 - ρ^2) := by
          apply div_le_div_of_nonneg_right h_coeff_bound (by linarith)
        apply mul_le_mul_of_nonneg_right h_coeff (Real.exp_nonneg _)
    _ ≤ boundCoeff / 2 * Real.exp (-x^2 / 16) := by
        have h_bc : 1 / (1 - ρ^2) ≤ boundCoeff / 2 := by
          have h1 : boundCoeff ≥ 2 / (1 - ρ^2) := h_boundCoeff_ge
          have h2 : 1 / (1 - ρ^2) = (2 / (1 - ρ^2)) / 2 := by field_simp
          rw [h2]
          apply div_le_div_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 2)
        apply mul_le_mul_of_nonneg_right h_bc (Real.exp_nonneg _)
    _ ≤ boundCoeff / 2 * Real.exp (-x^2 / 32) := by
        have h_bc_pos : 0 < boundCoeff := by
          rw [h_bound_def]
          apply mul_pos (by positivity) (poly_coeff_pos b)
        apply mul_le_mul_of_nonneg_left h_exp_16_32 (by linarith)
    _ ≤ boundCoeff * (1 + x^2) * Real.exp (-x^2 / 32) := by
        have h_bc_pos : 0 < boundCoeff := by
          rw [h_bound_def]
          apply mul_pos (by positivity) (poly_coeff_pos b)
        have h_factor : boundCoeff / 2 ≤ boundCoeff * (1 + x^2) := by
          have h1 : 1 + x^2 ≥ 1 := one_add_sq_ge_one x
          calc boundCoeff / 2 = boundCoeff * (1 / 2) := by ring
            _ ≤ boundCoeff * 1 := by apply mul_le_mul_of_nonneg_left (by norm_num : (1:ℝ)/2 ≤ 1) (le_of_lt h_bc_pos)
            _ ≤ boundCoeff * (1 + x^2) := by apply mul_le_mul_of_nonneg_left h1 (le_of_lt h_bc_pos)
        apply mul_le_mul_of_nonneg_right h_factor (Real.exp_nonneg _)

set_option maxHeartbeats 400000 in
/-- For `0 < ρ`, `0 < ε ≤ (1-ρ)/2`, `1 - ρ ≥ 1/300` and `C = (1 - ρ²)⁻¹ (10 + 10(|b|+1)²)`,
`(2π√(1-(ρ+ε)²))⁻¹ · (3|x|/2) · exp(-b²/2) ≤ C (1 + x²)(1 - (ρ+ε)²)`. -/
lemma large_x_coefficient_bound (ρ ε b x : ℝ)
    (hρ : 0 < ρ) (_hρ1 : ρ < 1) (hσsq_pos : 0 < 1 - ρ^2)
    (hε_pos : 0 < ε) (hε_le_half_minus : ε ≤ (1 - ρ) / 2)
    (hσsq_min : 0 < 1 - (ρ + ε)^2)
    (hρ_bound : 1 - ρ ≥ 1 / 300)
    (boundCoeff : ℝ) (h_bound_def : boundCoeff = (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2)) :
    (2 * Real.pi * Real.sqrt (1 - (ρ+ε)^2))⁻¹ * (3 * |x| / 2) * Real.exp (-b^2/2) ≤
        boundCoeff * (1 + x^2) * (1 - (ρ+ε)^2) := by
  have h_sqrt_pos : 0 < Real.sqrt (1 - (ρ+ε)^2) := Real.sqrt_pos.mpr hσsq_min
  have h_exp_b_le : Real.exp (-b^2/2) ≤ 1 := exp_neg_sq_div_two_le_one b
  have h_inv_factorization : (2 * Real.pi * Real.sqrt (1 - (ρ+ε)^2))⁻¹ =
      (2 * Real.pi)⁻¹ * (Real.sqrt (1 - (ρ+ε)^2))⁻¹ := by rw [mul_inv, mul_comm]
  -- Coefficient bounds
  have h1 : boundCoeff * (1 - (ρ + ε)^2) ≥ 1 := by
    rw [h_bound_def]; exact boundCoeff_times_u_ge_one' hρ hε_pos hε_le_half_minus hσsq_pos hσsq_min
  have h_key : (2 * Real.pi)⁻¹ * (3 / 2) * (Real.sqrt (1 - (ρ+ε)^2))⁻¹ ≤
      boundCoeff * (1 - (ρ+ε)^2) := by
    have h_sqrt_nonneg : 0 ≤ Real.sqrt (1 - (ρ+ε)^2) := Real.sqrt_nonneg _
    rw [← div_eq_mul_inv, div_le_iff₀ h_sqrt_pos]
    by_cases h_sqrt_big : Real.sqrt (1 - (ρ+ε)^2) ≥ (2 * Real.pi)⁻¹ * (3 / 2)
    · calc (2 * Real.pi)⁻¹ * (3 / 2) ≤ Real.sqrt (1 - (ρ+ε)^2) := h_sqrt_big
        _ = 1 * Real.sqrt (1 - (ρ+ε)^2) := by ring
        _ ≤ boundCoeff * (1 - (ρ+ε)^2) * Real.sqrt (1 - (ρ+ε)^2) := by
            apply mul_le_mul_of_nonneg_right h1 h_sqrt_nonneg
    · push Not at h_sqrt_big
      have h_boundCoeff_u_ge_5 : boundCoeff * (1 - (ρ+ε)^2) ≥ 5 := by
        rw [h_bound_def]; exact boundCoeff_times_u_ge_five' hρ hε_pos hε_le_half_minus hσsq_pos hσsq_min
      have h_sqrt_ge_bound : Real.sqrt (1 - (ρ+ε)^2) ≥ 1 / 20 :=
        sqrt_u_ge_one_over_twenty hρ hε_pos hε_le_half_minus hρ_bound
      have h_key_ineq : (2 * Real.pi)⁻¹ * (3 / 2) ≤ 5 * Real.sqrt (1 - (ρ+ε)^2) :=
        two_pi_inv_three_halves_le_five_sqrt h_sqrt_ge_bound
      calc (2 * Real.pi)⁻¹ * (3 / 2)
          ≤ 5 * Real.sqrt (1 - (ρ+ε)^2) := h_key_ineq
        _ ≤ boundCoeff * (1 - (ρ+ε)^2) * Real.sqrt (1 - (ρ+ε)^2) := by
            apply mul_le_mul_of_nonneg_right h_boundCoeff_u_ge_5 h_sqrt_nonneg
  rw [h_inv_factorization]
  calc (2 * Real.pi)⁻¹ * (Real.sqrt (1 - (ρ+ε)^2))⁻¹ * (3 * |x| / 2) * Real.exp (-b^2/2)
      ≤ (2 * Real.pi)⁻¹ * (Real.sqrt (1 - (ρ+ε)^2))⁻¹ * (3 * |x| / 2) * 1 := by
        apply mul_le_mul_of_nonneg_left h_exp_b_le (by positivity)
    _ = (2 * Real.pi)⁻¹ * (Real.sqrt (1 - (ρ+ε)^2))⁻¹ * (3 * |x| / 2) := by ring
    _ ≤ (2 * Real.pi)⁻¹ * (Real.sqrt (1 - (ρ+ε)^2))⁻¹ * (3 / 2 * (1 + x^2)) := by
        have h_abs_le : 3 * |x| / 2 ≤ 3 / 2 * (1 + x^2) := three_abs_div_two_le x
        apply mul_le_mul_of_nonneg_left h_abs_le (by positivity)
    _ = (2 * Real.pi)⁻¹ * (3 / 2) * (Real.sqrt (1 - (ρ+ε)^2))⁻¹ * (1 + x^2) := by ring
    _ ≤ boundCoeff * (1 - (ρ+ε)^2) * (1 + x^2) := by
        apply mul_le_mul_of_nonneg_right h_key (one_plus_sq_nonneg x)
    _ = boundCoeff * (1 + x^2) * (1 - (ρ+ε)^2) := by ring

set_option maxHeartbeats 2000000
/-- The domination bound for `∂f/∂x`: for `0 < ρ < 1`, `0 < ε ≤ min(ρ/2, (1-ρ)/2, (1-ρ²)/4)`,
the ball of radius `ε` around `ρ` inside `(-1, 1)`, and `t` in that ball,
  `‖∂f/∂x(t, x, b)‖ ≤ (1 - ρ²)⁻¹ (10 + 10(|b|+1)²) (1 + x²) exp(-x²/32)`.
The bound is uniform in `t` and integrable in `x`; it is the domination hypothesis in
`outerIntegral_hasDerivAt_rho`.

The proof starts from `∂f/∂x = f · (tb - x)/(1 - t²)`. The bound
`|u| exp(-au²) ≤ 1/√(2ae)` gives the constant bound
`f · |tb - x|/(1 - t²) ≤ (2π√e)⁻¹ exp(-b²/2)/(1 - (ρ+ε)²)`, which suffices for
`|x| ≤ 2|b| + 2`; for larger `|x|` the bound is `large_x_option_a_bound`.
-/
lemma deriv_x_bivariateGaussianPDF_norm_bound (ρ b x t ε : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hρ_abs : |ρ| < 1) (hσsq_pos : 0 < 1 - ρ^2)
    (hε_pos : 0 < ε) (hε_le_half : ε ≤ ρ / 2) (hε_le_half_minus : ε ≤ (1 - ρ) / 2)
    (hε_small : ε ≤ (1 - ρ^2) / 4)
    (hε_bound : ∀ s ∈ Metric.ball ρ ε, |s| < 1)
    (ht : t ∈ Metric.ball ρ ε) :
    ‖deriv (fun u => bivariateGaussianPDF t u b) x‖ ≤
    (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * (1 + x^2) * Real.exp (-x^2 / 32) := by
  have ht_abs : |t| < 1 := hε_bound t ht
  have ht_pos : 0 < t := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    linarith [ht.1, hε_le_half]
  have ht_lt1 : t < 1 := by rw [abs_lt] at ht_abs; exact ht_abs.2
  have hσsq_t : 0 < 1 - t^2 := one_sub_sq_pos_of_abs_lt t ht_abs
  let boundCoeff : ℝ := (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2)
  show ‖deriv (fun u => bivariateGaussianPDF t u b) x‖ ≤ boundCoeff * (1 + x^2) * Real.exp (-x^2 / 32)
  -- ∂f/∂x(t,x,b) = f(t,x,b) * (tb - x) / (1 - t²)
  have h_deriv_eq := bivariateGaussianPDF_deriv_x_eq t x b ht_abs
  rw [h_deriv_eq, norm_div, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 - t^2)]
  have h_f_nonneg : 0 ≤ bivariateGaussianPDF t x b :=
    le_of_lt (bivariateGaussianPDF_pos t x b ht_abs)
  rw [Real.norm_of_nonneg h_f_nonneg]
  -- f(t,x,b) ≤ (2π√(1-t²))⁻¹ exp(-b²/2), from x² - 2txb + b² = (x-tb)² + (1-t²)b²
  have h_exp_bound : bivariateGaussianPDF t x b ≤
      (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-b^2/2) := by
    unfold bivariateGaussianPDF
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp]
    have h_sq : x^2 - 2*t*x*b + b^2 = (x - t*b)^2 + (1 - t^2)*b^2 := by ring
    rw [h_sq]
    have h_sum_nonneg : 0 ≤ (x - t*b)^2 := sq_nonneg _
    calc -((x - t*b)^2 + (1 - t^2)*b^2) / (2 * (1 - t^2))
        = -(x - t*b)^2 / (2 * (1 - t^2)) - b^2/2 := by field_simp; ring
      _ ≤ 0 - b^2/2 := by
          have h_denom_pos : 0 < 2 * (1 - t^2) := two_times_var_pos hσsq_t
          have h_div_nonpos : -(x - t*b)^2 / (2 * (1 - t^2)) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h_sum_nonneg) (le_of_lt h_denom_pos)
          linarith
      _ = -b^2/2 := by ring
    -- (1-t²)⁻¹ ≤ (1-(ρ+ε)²)⁻¹ on the ball
  have hσsq_min : 0 < 1 - (ρ + ε)^2 := variance_rho_eps_pos hρ hε_pos hε_le_half_minus
  have h_inv_bound : (1 - t^2)⁻¹ ≤ (1 - (ρ + ε)^2)⁻¹ := by
    apply inv_anti₀ hσsq_min
    exact variance_comparison_ball hρ hε_le_half ht
  have h_bound_pos : 0 < boundCoeff := by simp only [boundCoeff]; positivity

  -- Step 1: |u| exp(-au²) ≤ 1/√(2ae) with u = tb - x and a = 1/(2(1-t²))
  have ha : 0 < 1 / (2 * (1 - t^2)) := by positivity
  have h_poly_gauss := abs_mul_exp_neg_sq_le (1 / (2 * (1 - t^2))) ha (t * b - x)
  -- Simplify: 1/√(2 * (1/(2(1-t²))) * e) = √(1-t²)/√e
  have h_sqrt_simp : 1 / Real.sqrt (2 * (1 / (2 * (1 - t^2))) * Real.exp 1) =
      Real.sqrt (1 - t^2) / Real.sqrt (Real.exp 1) := by
    have h1 : 2 * (1 / (2 * (1 - t^2))) * Real.exp 1 = Real.exp 1 / (1 - t^2) := by
      field_simp
    rw [h1, Real.sqrt_div (Real.exp_nonneg 1)]
    have h_sqrt_e_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr (Real.exp_pos 1)
    have h_sqrt_t_pos : 0 < Real.sqrt (1 - t^2) := Real.sqrt_pos.mpr hσsq_t
    field_simp

  -- Step 2: f · |tb-x| ≤ (2π√e)⁻¹ exp(-b²/2)
  have h_prod_bound : bivariateGaussianPDF t x b * |t * b - x| ≤
      (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) := by
    -- f = (2π√σ²)⁻¹ * exp(-(x-tb)² / (2σ²)) * exp(-b²/2) where σ² = 1-t²
    -- f * |tb-x| = (2π√σ²)⁻¹ * [|tb-x| * exp(-(tb-x)²/(2σ²))] * exp(-b²/2)
    --           ≤ (2π√σ²)⁻¹ * [√σ²/√e] * exp(-b²/2)  (by poly×Gauss bound)
    --           = (2π)⁻¹ * exp(-b²/2) / √e
    --           = (2π√e)⁻¹ * exp(-b²/2)
    unfold bivariateGaussianPDF
    have h_eq : (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ *
        Real.exp (-(x^2 - 2 * t * x * b + b^2) / (2 * (1 - t^2))) * |t * b - x| =
        (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-b^2/2) *
        (|t * b - x| * Real.exp (-(t * b - x)^2 / (2 * (1 - t^2)))) := by
      have h_quad : x^2 - 2 * t * x * b + b^2 = (x - t*b)^2 + (1 - t^2) * b^2 := by ring
      have h_exp_split : Real.exp (-((x - t*b)^2 + (1 - t^2) * b^2) / (2 * (1 - t^2))) =
          Real.exp (-(x - t*b)^2 / (2 * (1 - t^2))) * Real.exp (-b^2/2) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring
      rw [h_quad, h_exp_split]
      have h_abs_eq : (t * b - x)^2 = (x - t * b)^2 := by ring
      rw [h_abs_eq]
      ring
    rw [h_eq]
    have h_coeff_pos : 0 < (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ := by positivity
    have h_exp_b_nonneg : 0 ≤ Real.exp (-b^2/2) := Real.exp_nonneg _
    -- Apply the poly×Gauss bound: |u| * exp(-u²/(2σ²)) ≤ σ/√e
    have h_gauss_bound : |t * b - x| * Real.exp (-(t * b - x)^2 / (2 * (1 - t^2))) ≤
        Real.sqrt (1 - t^2) / Real.sqrt (Real.exp 1) := by
      have h1 : -(t * b - x)^2 / (2 * (1 - t^2)) = -(1 / (2 * (1 - t^2))) * (t * b - x)^2 := by
        field_simp
      rw [h1]
      calc |t * b - x| * Real.exp (-(1 / (2 * (1 - t^2))) * (t * b - x)^2)
          ≤ 1 / Real.sqrt (2 * (1 / (2 * (1 - t^2))) * Real.exp 1) := h_poly_gauss
        _ = Real.sqrt (1 - t^2) / Real.sqrt (Real.exp 1) := h_sqrt_simp
    calc (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-b^2/2) *
            (|t * b - x| * Real.exp (-(t * b - x)^2 / (2 * (1 - t^2))))
        ≤ (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-b^2/2) *
            (Real.sqrt (1 - t^2) / Real.sqrt (Real.exp 1)) := by
          apply mul_le_mul_of_nonneg_left h_gauss_bound
          positivity
      _ = (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) := by
          have h_sqrt_pos : 0 < Real.sqrt (1 - t^2) := Real.sqrt_pos.mpr hσsq_t
          field_simp

  -- Step 3: Bound f * |tb-x| / (1-t²) by constant / (1-(ρ+ε)²)
  have h_const_bound : bivariateGaussianPDF t x b * |t * b - x| / (1 - t^2) ≤
      (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2) := by
    -- Divide `h_prod_bound` by 1 - t², using 1 - (ρ+ε)² ≤ 1 - t²
    have hD₂_le_D₁ : 1 - (ρ + ε)^2 ≤ 1 - t^2 := variance_comparison_ball hρ hε_le_half ht
    have h_numer_nonneg : 0 ≤ bivariateGaussianPDF t x b * |t * b - x| := by positivity
    calc bivariateGaussianPDF t x b * |t * b - x| / (1 - t^2)
        ≤ bivariateGaussianPDF t x b * |t * b - x| / (1 - (ρ + ε)^2) := by
          apply div_le_div_of_nonneg_left h_numer_nonneg hσsq_min hD₂_le_D₁
      _ ≤ (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2) := by
          apply div_le_div_of_nonneg_right h_prod_bound (le_of_lt hσsq_min)

  -- Step 4: compare the constant with boundCoeff
  have h_lhs_le : (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) ≤ 1 :=
    two_pi_sqrt_e_inv_exp_le_one b
  have h_boundCoeff_ge : boundCoeff ≥
      (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2) := by
    simp only [boundCoeff]
    exact boundCoeff_ge_const_bound hρ hρ1 hε_pos hε_le_half_minus hσsq_pos hσsq_min


  -- Step 5: split at |x| = 2|b| + 2

  by_cases hx_small : |x| ≤ 2 * |b| + 2
  · -- |x| ≤ 2|b| + 2: the constant bound suffices
    have h_rhs_lower : boundCoeff * (1 + x^2) * Real.exp (-x^2/32) ≥
        boundCoeff * Real.exp (-(2*|b|+2)^2/32) :=
      rhs_lower_bound_small_x h_bound_pos hx_small
    have h_small_case : (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2) ≤
        boundCoeff * Real.exp (-(2*|b|+2)^2/32) := by
      have h_lhs : (2 * Real.pi * Real.sqrt (Real.exp 1))⁻¹ * Real.exp (-b^2/2) / (1 - (ρ + ε)^2) ≤
          1 / (1 - (ρ + ε)^2) := by
        apply div_le_div_of_nonneg_right h_lhs_le (le_of_lt hσsq_min)
      have h_rhs : boundCoeff * Real.exp (-(2*|b|+2)^2/32) ≥ 10 / (1 - ρ^2) * Real.exp (-(2*|b|+2)^2/32) := by
        simp only [boundCoeff]
        have h1 : 10 + 10 * (|b| + 1)^2 ≥ 10 := poly_coeff_ge_ten b
        calc (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2) * Real.exp (-(2*|b|+2)^2/32)
            ≥ (1 - ρ^2)⁻¹ * 10 * Real.exp (-(2*|b|+2)^2/32) := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
              apply mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 10 / (1 - ρ^2) * Real.exp (-(2*|b|+2)^2/32) := by
              simp only [div_eq_mul_inv]; ring
      exact small_x_dominated_bound ρ ε b boundCoeff hρ hρ1 hε_le_half_minus (le_of_lt hε_pos) hσsq_pos hσsq_min h_rhs
    simp only [Real.norm_eq_abs] at h_const_bound ⊢
    linarith [h_rhs_lower, h_small_case, h_const_bound]
  · -- |x| > 2|b| + 2: `large_x_option_a_bound`
    push Not at hx_small
    have h_x_big : |x| > 2 * |b| + 2 := hx_small
    exact large_x_option_a_bound ρ b x t ε hρ_abs hσsq_pos hε_pos hε_small hε_le_half
        hε_bound ht h_x_big boundCoeff rfl

end Gaussian
