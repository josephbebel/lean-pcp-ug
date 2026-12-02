import Gaussian.Bivariate.Density.IntegrabilityOnIic
import Gaussian.Bivariate.Density.DerivativeIntegrand
import Gaussian.Bivariate.Density.AsymptoticDecay
import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.PDFProperties
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Fundamental theorem of calculus for the bivariate Gaussian PDF

For `|ρ| < 1`, integrating a first partial derivative of the bivariate Gaussian density over a
half-line recovers the density at the endpoint: `∫_{y ≤ b} ∂f/∂y(x, y) dy = f(x, b)` and
`∫_{x ≤ a} ∂f/∂x(x, b) dx = f(a, b)`. These are the two integrations in Plackett's formula. -/

/-- For `|ρ| < 1`, `∫ y in Iic b, ∂f/∂y(x, y) = f(x, b)`, since `f(x, ·)` is differentiable and
tends to `0` at `-∞`. -/
lemma bivariateGaussianPDF_ftc_y (ρ x b : ℝ) (hρ : |ρ| < 1) :
    ∫ y in Set.Iic b, deriv (fun v => bivariateGaussianPDF ρ x v) y =
    bivariateGaussianPDF ρ x b := by
  have h_decay : Filter.Tendsto (fun y => bivariateGaussianPDF ρ x y) Filter.atBot (nhds 0) :=
    bivariateGaussianPDF_tendsto_zero_atBot ρ x hρ
  have h_deriv : ∀ y ∈ Set.Iic b, HasDerivAt (fun v => bivariateGaussianPDF ρ x v)
      (deriv (fun v => bivariateGaussianPDF ρ x v) y) y := fun y _ =>
    bivariateGaussianPDF_hasDerivAt_y ρ x y
  have h_int : IntegrableOn (fun y => deriv (fun v => bivariateGaussianPDF ρ x v) y)
      (Set.Iic b) := integrableOn_deriv_y_bivariateGaussianPDF ρ x b hρ
  have h_ftc := integral_Iic_of_hasDerivAt_of_tendsto' h_deriv h_int h_decay
  simp only [sub_zero] at h_ftc
  exact h_ftc

/-- For `|ρ| < 1`, `x ↦ ∂f/∂x(x, b)` is integrable on `Iic a`.

By `bivariateGaussianPDF_deriv_x_eq`, `∂f/∂x = f(x,y) · (ρy - x) / (1 - ρ²)`, a constant times
`(x - ρb) exp(-(x-ρb)²/(2(1-ρ²)))`, which is integrable. -/
lemma integrableOn_deriv_x_bivariateGaussianPDF (ρ a b : ℝ) (hρ : |ρ| < 1) :
    IntegrableOn (fun x => deriv (fun u => bivariateGaussianPDF ρ u b) x)
      (Set.Iic a) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have h_deriv_eq : ∀ x, deriv (fun u => bivariateGaussianPDF ρ u b) x =
      bivariateGaussianPDF ρ x b * (ρ * b - x) / (1 - ρ^2) :=
    fun x => bivariateGaussianPDF_deriv_x_eq ρ x b hρ
  simp_rw [h_deriv_eq]

  have h_coeff_pos : 0 < (2 * (1 - ρ^2))⁻¹ := by positivity
  have h_base_integrable : Integrable
      (fun z : ℝ => z * Real.exp (-(2 * (1 - ρ^2))⁻¹ * z^2)) := by
    have h := integrable_mul_exp_neg_mul_sq h_coeff_pos
    convert h using 2

  have h_translated_integrable : Integrable
      (fun x : ℝ => (x - ρ * b) * Real.exp (-(2 * (1 - ρ^2))⁻¹ * (x - ρ * b)^2)) := by
    have := Integrable.comp_sub_right h_base_integrable (ρ * b)
    exact this

  have h_full_integrable : Integrable
      (fun x : ℝ => bivariateGaussianPDF ρ x b * (ρ * b - x) / (1 - ρ^2)) := by
    exact ((h_translated_integrable.const_mul
      ((2 * Real.pi * Real.sqrt (1 - ρ^2) * (1 - ρ^2))⁻¹ * Real.exp (-b^2/2))).neg).congr
      (Filter.Eventually.of_forall fun x => by
        simp only [Pi.neg_apply]
        rw [deriv_x_integrand_eq ρ x b hρ]
        ring)

  exact h_full_integrable.integrableOn

/-- For `|ρ| < 1`, `∫ x in Iic a, ∂f/∂x(x, b) = f(a, b)`. -/
lemma bivariateGaussianPDF_ftc_x (ρ a b : ℝ) (hρ : |ρ| < 1) :
    ∫ x in Set.Iic a, deriv (fun u => bivariateGaussianPDF ρ u b) x =
    bivariateGaussianPDF ρ a b := by
  have h_decay : Filter.Tendsto (fun x => bivariateGaussianPDF ρ x b) Filter.atBot (nhds 0) :=
    bivariateGaussianPDF_tendsto_zero_atBot' ρ b hρ
  have h_deriv : ∀ x ∈ Set.Iic a, HasDerivAt (fun u => bivariateGaussianPDF ρ u b)
      (deriv (fun u => bivariateGaussianPDF ρ u b) x) x := fun x _ =>
    bivariateGaussianPDF_hasDerivAt_x ρ x b
  have h_int : IntegrableOn (fun x => deriv (fun u => bivariateGaussianPDF ρ u b) x)
      (Set.Iic a) := integrableOn_deriv_x_bivariateGaussianPDF ρ a b hρ
  have h_ftc := integral_Iic_of_hasDerivAt_of_tendsto' h_deriv h_int h_decay
  simp only [sub_zero] at h_ftc
  exact h_ftc

end Gaussian
