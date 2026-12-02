import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.PDFProperties
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Partial derivatives of the bivariate Gaussian PDF

Explicit formulas, for `|ρ| < 1`, for the partial derivatives in `x`, `y` and `ρ` of the bivariate
Gaussian density `f_ρ(x,y) = (2πσ)⁻¹ exp(-Q/(2σ²))`, where `σ² = 1-ρ²` and
`Q = x² - 2ρxy + y²`. They are used in the proof of Plackett's PDE `∂f/∂ρ = ∂²f/∂x∂y`. -/

/-- For `|ρ| < 1`, `∂f/∂y = f · (ρx - y) / σ²` with `σ² = 1 - ρ²`. -/
lemma deriv_bivariateGaussianPDF_y (ρ x y : ℝ) (hρ : |ρ| < 1) :
    deriv (fun v => bivariateGaussianPDF ρ x v) y =
    bivariateGaussianPDF ρ x y * (ρ * x - y) / (1 - ρ^2) := by
  exact bivariateGaussianPDF_deriv_y_eq ρ x y hρ

/-- For `|ρ| < 1`, `∂f/∂x = f · (ρy - x) / σ²` with `σ² = 1 - ρ²`. -/
lemma deriv_bivariateGaussianPDF_x (ρ x y : ℝ) (hρ : |ρ| < 1) :
    deriv (fun u => bivariateGaussianPDF ρ u y) x =
    bivariateGaussianPDF ρ x y * (ρ * y - x) / (1 - ρ^2) := by
  exact bivariateGaussianPDF_deriv_x_eq ρ x y hρ

/-- `deriv_bivariateGaussianPDF_y` with the first spatial argument named `u`, for use as a
function of `u` with `y` fixed. -/
lemma deriv_bivariateGaussianPDF_y_fun (ρ y : ℝ) (hρ : |ρ| < 1) (u : ℝ) :
    deriv (fun v => bivariateGaussianPDF ρ u v) y =
    bivariateGaussianPDF ρ u y * (ρ * u - y) / (1 - ρ^2) :=
  deriv_bivariateGaussianPDF_y ρ u y hρ

/-- For `|ρ| < 1`, the `ρ`-derivative of the normalization constant `C = (2πσ)⁻¹` is `ρC/σ²`. -/
lemma deriv_normalization_rho (ρ : ℝ) (hρ : |ρ| < 1) :
    deriv (fun t => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹) ρ =
    ρ * (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ / (1 - ρ^2) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have hσsq_ne : 1 - ρ^2 ≠ 0 := ne_of_gt hσsq_pos
  have hσ_pos : 0 < Real.sqrt (1 - ρ^2) := Real.sqrt_pos.mpr hσsq_pos
  have hσ_ne : Real.sqrt (1 - ρ^2) ≠ 0 := ne_of_gt hσ_pos
  have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hprod_ne : 2 * Real.pi * Real.sqrt (1 - ρ^2) ≠ 0 := mul_ne_zero h2pi_ne hσ_ne
  have heq_inv : (fun t => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹) =
      (fun t => 2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ := by
    ext t; simp only [Pi.inv_apply]
  rw [heq_inv]
  have hg_diff : DifferentiableAt ℝ (fun t => 2 * Real.pi * Real.sqrt (1 - t^2)) ρ :=
    (differentiableAt_const _).mul (differentiableAt_sqrt_one_sub_sq hρ)
  rw [deriv_inv'' hg_diff hprod_ne]
  have heq_prod : (fun t => 2 * Real.pi * Real.sqrt (1 - t^2)) =
      (fun _ => 2 * Real.pi) * (fun t => Real.sqrt (1 - t^2)) := by
    ext t; simp only [Pi.mul_apply]
  rw [heq_prod, deriv_mul (differentiableAt_const _) (differentiableAt_sqrt_one_sub_sq hρ)]
  simp only [deriv_const', zero_mul, zero_add]
  rw [deriv_sqrt_one_sub_sq hρ]
  have hsq : Real.sqrt (1 - ρ^2) ^ 2 = 1 - ρ^2 := Real.sq_sqrt hσsq_pos.le
  have hcube : Real.sqrt (1 - ρ^2) ^ 3 = (1 - ρ^2) * Real.sqrt (1 - ρ^2) := by
    rw [pow_succ, hsq]
  field_simp [hσ_ne, h2pi_ne]
  rw [hsq]

/-- For `|ρ| < 1`, the `ρ`-derivative of the exponential factor
`E = exp(-Q/(2(1-ρ²)))` is `E · (x - ρy)(y - ρx)/σ⁴`. -/
lemma deriv_exp_factor_rho (x y ρ : ℝ) (hρ : |ρ| < 1) :
    deriv (fun t => Real.exp (-((x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2))))) ρ =
    Real.exp (-((x^2 - 2*ρ*x*y + y^2) / (2 * (1 - ρ^2)))) *
    ((x - ρ*y) * (y - ρ*x) / (1 - ρ^2)^2) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have hσsq_ne : 1 - ρ^2 ≠ 0 := ne_of_gt hσsq_pos
  set σsq := 1 - ρ^2 with hσsq_def
  have hchain : deriv (fun t => Real.exp (-((x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2))))) ρ =
      Real.exp (-((x^2 - 2*ρ*x*y + y^2) / (2 * (1 - ρ^2)))) *
      deriv (fun t => -((x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2)))) ρ := by
    exact (differentiableAt_exp_arg_t x y hρ).hasDerivAt.exp.deriv
  rw [hchain]
  congr 1
  -- Compute derivative of the exponent
  have hQ_diff : Differentiable ℝ (fun t : ℝ => x^2 - 2*t*x*y + y^2) := differentiable_quadraticForm_t x y
  have hdenom_diff : Differentiable ℝ (fun t : ℝ => 2 * (1 - t^2)) := by
    have heq : (fun t : ℝ => 2 * (1 - t^2)) = (fun _ : ℝ => (2 : ℝ)) * (fun t => 1 - t^2) := by
      ext t; simp only [Pi.mul_apply]
    rw [heq]
    exact (differentiable_const (2 : ℝ)).mul differentiable_one_sub_sq
  have hdenom_ne : 2 * (1 - ρ^2) ≠ 0 := mul_ne_zero (by norm_num) hσsq_ne
  rw [deriv.fun_neg]
  have heq_div : (fun t => (x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2))) =
      (fun t => x^2 - 2*t*x*y + y^2) / (fun t => 2 * (1 - t^2)) := by
    ext t; simp only [Pi.div_apply]
  rw [heq_div, deriv_div hQ_diff.differentiableAt hdenom_diff.differentiableAt hdenom_ne]
  rw [deriv_quadraticForm_t]
  have hdenom_deriv : deriv (fun t => 2 * (1 - t^2)) ρ = -4*ρ := by
    have heq_denom : (fun t => 2 * (1 - t^2)) = (fun _ => (2 : ℝ)) * (fun t => 1 - t^2) := by
      ext t; simp only [Pi.mul_apply]
    rw [heq_denom, deriv_mul (differentiableAt_const _) differentiable_one_sub_sq.differentiableAt]
    simp only [deriv_const', zero_mul, zero_add]
    rw [deriv_one_sub_sq]
    ring
  rw [hdenom_deriv]
  simp only [hσsq_def]
  field_simp
  ring

/-- For `|ρ| < 1`, `∂f/∂ρ = f · (ρ/σ² + (x-ρy)(y-ρx)/σ⁴)` with `σ² = 1 - ρ²`. -/
lemma deriv_bivariateGaussianPDF_rho (ρ x y : ℝ) (hρ : |ρ| < 1) :
    deriv (fun t => bivariateGaussianPDF t x y) ρ =
    bivariateGaussianPDF ρ x y * (ρ / (1 - ρ^2) + (x - ρ*y) * (y - ρ*x) / (1 - ρ^2)^2) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have hσsq_ne : 1 - ρ^2 ≠ 0 := ne_of_gt hσsq_pos
  set σsq := 1 - ρ^2 with hσsq_def
  set C := (2 * Real.pi * Real.sqrt σsq)⁻¹ with hC_def
  set E := Real.exp (-(x^2 - 2*ρ*x*y + y^2) / (2 * σsq)) with hE_def
  have hf_eq : bivariateGaussianPDF ρ x y = C * E := by
    unfold bivariateGaussianPDF
    simp only [hC_def, hσsq_def, hE_def, neg_div]
  unfold bivariateGaussianPDF
  have heq : (fun t => (let σ := Real.sqrt (1 - t ^ 2);
      (2 * Real.pi * σ)⁻¹ * Real.exp (-(x ^ 2 - 2 * t * x * y + y ^ 2) / (2 * (1 - t ^ 2))))) =
      (fun t => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ *
        Real.exp (-((x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2))))) := by
    ext t; simp only [neg_div]
  rw [heq]
  have heq_mul : (fun t => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ *
        Real.exp (-((x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2))))) =
        (fun t => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹) *
        (fun t => Real.exp (-((x^2 - 2*t*x*y + y^2) / (2 * (1 - t^2))))) := by
    ext t; simp only [Pi.mul_apply]
  rw [heq_mul, deriv_mul (differentiableAt_normalization_t hρ) (differentiableAt_exp_factor_t x y hρ)]
  rw [deriv_normalization_rho ρ hρ, deriv_exp_factor_rho x y ρ hρ]
  have hσsq_sq_ne : σsq^2 ≠ 0 := pow_ne_zero 2 hσsq_ne
  -- Factor out C * E
  have h_lhs : ρ * (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ / (1 - ρ ^ 2) *
        Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) +
      (2 * Real.pi * Real.sqrt (1 - ρ ^ 2))⁻¹ *
        (Real.exp (-((x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)))) *
          ((x - ρ * y) * (y - ρ * x) / (1 - ρ ^ 2) ^ 2))
    = C * E * (ρ / σsq + (x - ρ * y) * (y - ρ * x) / σsq ^ 2) := by
      simp only [hC_def, hσsq_def, hE_def, neg_div]
      ring
  rw [h_lhs, ← hf_eq]

end Gaussian
