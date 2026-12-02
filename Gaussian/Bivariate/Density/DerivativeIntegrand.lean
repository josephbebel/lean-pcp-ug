import Gaussian.Bivariate.Plackett.CDFIntegral
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Factorization of the derivative integrands

The integrands `PDF(ρ,x,y) · (ρx - y)/(1-ρ²)` and `PDF(ρ,x,b) · (ρb - x)/(1-ρ²)` that arise when
differentiating the bivariate Gaussian CDF factor as a constant times `u · exp(-a u²)` with
`u = y - ρx` (resp. `x - ρb`). The factorizations are used to prove integrability via
`integrable_mul_exp_neg_mul_sq`. -/

/-- For `|ρ| < 1`, the derivative integrand `PDF(ρ,x,y) * (ρx - y) / (1-ρ²)` equals
`-(2π√(1-ρ²)(1-ρ²))⁻¹ exp(-x²/2)` times `(y - ρx) * exp(-(2(1-ρ²))⁻¹ * (y - ρx)²)`.

This factorization is used to prove integrability via `integrable_mul_exp_neg_mul_sq`. -/
lemma deriv_y_integrand_eq (ρ x y : ℝ) (hρ : |ρ| < 1) :
    bivariateGaussianPDF ρ x y * (ρ * x - y) / (1 - ρ^2) =
    -((2 * Real.pi * Real.sqrt (1 - ρ^2) * (1 - ρ^2))⁻¹ * Real.exp (-x^2/2)) *
      ((y - ρ * x) * Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ * x)^2)) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσ_pos : 0 < Real.sqrt (1 - ρ^2) := sigma_pos_of_abs_lt_one ρ hρ
  have hσ_ne : Real.sqrt (1 - ρ^2) ≠ 0 := sigma_ne_zero_of_abs_lt_one ρ hρ
  have hσsq_ne : 1 - ρ^2 ≠ 0 := hσsq_pos.ne'
  -- Factor the PDF by completing the square in `y`
  have h_pdf_factor : bivariateGaussianPDF ρ x y =
      (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2) *
      Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) := by
    unfold bivariateGaussianPDF
    rw [quadratic_completion_y]
    have h_exp_split : Real.exp (-((y - ρ*x)^2 + (1 - ρ^2)*x^2) / (2 * (1 - ρ^2))) =
        Real.exp (-x^2/2) * Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [h_exp_split]; ring
  -- Rewrite the exp in the factored PDF to match the target form
  have h_exp_form : Real.exp (-(y - ρ*x)^2 / (2 * (1 - ρ^2))) =
      Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ*x)^2) := by
    congr 1; field_simp
  rw [h_pdf_factor, h_exp_form]
  -- The rest is algebraic: (A⁻¹ * B * C) * (ρx - y) / σ² = -(Aσ²)⁻¹ * B * (y - ρx) * C
  -- where A = 2πσ, B = exp(-x²/2), C = exp(...), σ² = 1-ρ²
  have h_factor_eq : ρ * x - y = -(y - ρ * x) := by ring
  rw [h_factor_eq]
  field_simp

/-- The `x`-derivative integrand: for `|ρ| < 1`, `PDF(ρ,x,b) * (ρb - x) / (1-ρ²)` factors as in
`deriv_y_integrand_eq` with the roles of the coordinates exchanged. It follows from
`deriv_y_integrand_eq` and the symmetry of the PDF. -/
lemma deriv_x_integrand_eq (ρ x b : ℝ) (hρ : |ρ| < 1) :
    bivariateGaussianPDF ρ x b * (ρ * b - x) / (1 - ρ^2) =
    -((2 * Real.pi * Real.sqrt (1 - ρ^2) * (1 - ρ^2))⁻¹ * Real.exp (-b^2/2)) *
      ((x - ρ * b) * Real.exp (-(2 * (1 - ρ^2))⁻¹ * (x - ρ * b)^2)) := by
  have h := deriv_y_integrand_eq ρ b x hρ
  simp only [bivariateGaussianPDF_symmetric] at h
  exact h

end Gaussian
