import Gaussian.Bivariate.Defs
import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Coupling.Basic
import Gaussian.Bivariate.LogConcavity
import Mathlib.Probability.Distributions.Gaussian.Basic
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# The bivariate Gaussian density as a transformed product density

The product density `(2π)⁻¹ exp(-(z₁² + z₂²)/2)` of two independent standard Gaussians, and the
change-of-variables identity
`f_ρ(x, y) = productGaussianPDF (gaussianCouplingInv ρ hρ (x, y)) / √(1-ρ²)` for `hρ : |ρ| < 1`.
The coupling `gaussianCoupling` and its inverse `gaussianCouplingInv` are defined in
`Gaussian.Bivariate.Coupling.Basic`. -/

/-! ### Product Gaussian PDF -/

/-- The density `(z₁, z₂) ↦ (2π)⁻¹ exp(-(z₁² + z₂²)/2)` of a pair of independent standard
Gaussians. -/
noncomputable def productGaussianPDF : ℝ × ℝ → ℝ :=
  fun (z₁, z₂) => (2 * Real.pi)⁻¹ * Real.exp (-(z₁^2 + z₂^2) / 2)

/-- The product Gaussian PDF equals the product of individual Gaussian PDFs. -/
lemma productGaussianPDF_eq_mul (z₁ z₂ : ℝ) :
    productGaussianPDF (z₁, z₂) =
    ProbabilityTheory.gaussianPDFReal 0 1 z₁ * ProbabilityTheory.gaussianPDFReal 0 1 z₂ := by
  unfold productGaussianPDF ProbabilityTheory.gaussianPDFReal
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have hp : 0 < 2 * Real.pi := by positivity
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr hp
  have h_sqrt_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt hp.le
  have h_inv_sq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, h_sqrt_sq]
  have h_exp : Real.exp (-z₁^2 / 2) * Real.exp (-z₂^2 / 2) = Real.exp (-(z₁^2 + z₂^2) / 2) := by
    rw [← Real.exp_add]; ring_nf
  calc (2 * Real.pi)⁻¹ * Real.exp (-(z₁ ^ 2 + z₂ ^ 2) / 2)
      = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(z₁ ^ 2 + z₂ ^ 2) / 2) := by rw [h_inv_sq]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-z₁ ^ 2 / 2) * Real.exp (-z₂ ^ 2 / 2)) := by rw [← h_exp]
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z₁ ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z₂ ^ 2 / 2)) := by ring

/-- For `|ρ| < 1`, the bivariate Gaussian density is the product density composed with the
inverse coupling, times the Jacobian factor `1/√(1-ρ²)`. -/
lemma bivariateGaussianPDF_eq_transform (ρ x y : ℝ) (hρ : |ρ| < 1) :
    bivariateGaussianPDF ρ x y =
    productGaussianPDF (gaussianCouplingInv ρ hρ (x, y)) / Real.sqrt (1 - ρ^2) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ^2) := sigma_pos_of_abs_lt_one ρ hρ
  have hσ_ne : Real.sqrt (1 - ρ^2) ≠ 0 := sigma_ne_zero_of_abs_lt_one ρ hρ
  rw [gaussianCouplingInv_apply ρ hρ (x, y)]
  unfold bivariateGaussianPDF productGaussianPDF
  simp only
  have h_sqrt_sq : Real.sqrt (1 - ρ^2)^2 = 1 - ρ^2 := Real.sq_sqrt hσsq_pos.le
  have h_exp_arg_eq : -(x^2 - 2*ρ*x*y + y^2) / (2 * (1 - ρ^2)) =
      -(x^2 + ((y - ρ*x) / Real.sqrt (1 - ρ^2))^2) / 2 := by
    rw [div_pow, h_sqrt_sq]
    field_simp
    ring
  rw [h_exp_arg_eq]
  have h_coeff : (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ =
      (2 * Real.pi)⁻¹ / Real.sqrt (1 - ρ^2) := by
    field_simp
  rw [h_coeff]
  ring

end Gaussian
