import Gaussian.Bivariate.Density.DerivativeIntegrand
import Gaussian.Bivariate.Density.PartialDerivatives
import Gaussian.Bivariate.Density.PDFProperties
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Integrability of PDF derivatives on `Iic` sets

This file proves that the partial derivatives of the bivariate Gaussian PDF
are integrable on sets of the form (-∞, b]. This is required for integration by parts
in the proof of Plackett's formula. -/

/-- For `|ρ| < 1`, the partial derivative of the PDF with respect to `y` is integrable on
`Iic b`. This is needed for integration by parts.

By `bivariateGaussianPDF_deriv_y_eq`, `∂f/∂y = f(x,y) · (ρx - y)/(1 - ρ²)`, and by
`deriv_y_integrand_eq` this is a constant times `(y - ρx) · exp(-(2(1-ρ²))⁻¹ (y - ρx)²)`. That
function is a translate of `z · exp(-a z²)`, which is integrable on `ℝ`
(`integrable_mul_exp_neg_mul_sq`). -/
lemma integrableOn_deriv_y_bivariateGaussianPDF (ρ x b : ℝ) (hρ : |ρ| < 1) :
    IntegrableOn (fun y => deriv (fun v => bivariateGaussianPDF ρ x v) y)
      (Set.Iic b) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have h_deriv_eq : ∀ y, deriv (fun v => bivariateGaussianPDF ρ x v) y =
      bivariateGaussianPDF ρ x y * (ρ * x - y) / (1 - ρ^2) :=
    fun y => bivariateGaussianPDF_deriv_y_eq ρ x y hρ
  simp_rw [h_deriv_eq]

  -- Step 1: The function z · exp(-z²/(2σ²)) = z · exp(-(2σ²)⁻¹ · z²) is integrable on ℝ
  have h_coeff_pos : 0 < (2 * (1 - ρ^2))⁻¹ := by positivity
  have h_base_integrable : Integrable
      (fun z : ℝ => z * Real.exp (-(2 * (1 - ρ^2))⁻¹ * z^2)) := by
    have h := integrable_mul_exp_neg_mul_sq h_coeff_pos
    convert h using 2

  -- Step 2: Translation: (y - ρx) · exp(-(y-ρx)²/(2σ²)) is integrable
  have h_translated_integrable : Integrable
      (fun y : ℝ => (y - ρ * x) * Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ * x)^2)) := by
    have := Integrable.comp_sub_right h_base_integrable (ρ * x)
    exact this

  -- Step 3: The full integrand is integrable
  have h_full_integrable : Integrable
      (fun y : ℝ => bivariateGaussianPDF ρ x y * (ρ * x - y) / (1 - ρ^2)) := by
    exact ((h_translated_integrable.const_mul
      ((2 * Real.pi * Real.sqrt (1 - ρ^2) * (1 - ρ^2))⁻¹ * Real.exp (-x^2/2))).neg).congr
      (Filter.Eventually.of_forall fun y => by
        simp only [Pi.neg_apply]
        rw [deriv_y_integrand_eq ρ x y hρ]
        ring)

  exact h_full_integrable.integrableOn

end Gaussian
