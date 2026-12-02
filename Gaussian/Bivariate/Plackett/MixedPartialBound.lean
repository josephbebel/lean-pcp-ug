import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.DerivativeBounds
import Gaussian.Bivariate.Density.PolynomialBounds
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Bivariate.Density.PDFProperties
import Gaussian.Bivariate.Density.QuadraticForm

/-!
# Domination bound for the cross partial

A bound `‖∂²f/∂x∂y‖ ≤ (2π(1-ρ²)^{3/2})⁻¹ · (2 + 2y²) · exp(-y²/4)` on the cross partial of the
bivariate Gaussian density, used for dominated convergence in Plackett's formula.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-- Norm bound on the cross partial `∂²f/∂x∂y` of the bivariate Gaussian density `f`: for
`|ρ| < 1`,
`‖∂²f/∂x∂y‖ ≤ (2π(1-ρ²)^{3/2})⁻¹ · (2 + 2y²) · exp(-y²/4)`.

The bound does not depend on `x` and is integrable in `y`; `outerIntegral_hasDerivAt_rho` uses it
with `continuous_of_dominated` to show that the `ρ`-derivative integrand is continuous.

Proof outline:
1. `crossPartial_formula` gives `(∂f/∂x · (ρx-y) + f · ρ) / (1-ρ²)`.
2. Completing the square, `f = C · exp(-(x-ρy)²/(2σ²)) · exp(-y²/2)` with `σ² = 1 - ρ²`.
3. With `u = x - ρy`, the polynomial-times-Gaussian bounds
   `u² · exp(-u²/(2σ²)) ≤ σ² · (2/e)` and `|u| · exp(-u²/(2σ²)) ≤ σ/√e` hold.
4. The triangle inequality gives `|factor| ≤ |ρ|u²/σ² + |u||y| + |ρ|`.
5. Hence `exp(-u²/(2σ²)) · |factor| ≤ 2/e + |y|/√e + 1`.
6. `poly_bound_le_quadratic`: `2/e + |y|/√e + 1 ≤ 2 + 2y²`. -/
lemma crossPartial_norm_bound (ρ x y : ℝ) (hρ_abs : |ρ| < 1) :
    ‖deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x‖ ≤
    (2 * Real.pi * (1 - ρ^2)^(3/2 : ℝ))⁻¹ * (2 + 2 * y^2) * Real.exp (-y^2 / 4) := by
  rw [crossPartial_formula ρ x y hρ_abs]
  have h_deriv_x := bivariateGaussianPDF_deriv_x_eq ρ x y hρ_abs
  have h_f_nonneg : 0 ≤ bivariateGaussianPDF ρ x y :=
    le_of_lt (bivariateGaussianPDF_pos ρ x y hρ_abs)
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ_abs
  have h_denom_pos : 0 < 1 - ρ^2 := hσsq_pos
  -- f ≤ (2π√(1-ρ²))⁻¹ exp(-y²/2), by completing the square
  have h_f_bound : bivariateGaussianPDF ρ x y ≤
      (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-y^2 / 2) := by
    unfold bivariateGaussianPDF
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.exp_le_exp, quadratic_completion_x]
    have h_sq_nonneg : 0 ≤ (x - ρ*y)^2 := sq_nonneg _
    have h_lhs : -((x - ρ*y)^2 + (1 - ρ^2)*y^2) / (2 * (1 - ρ^2)) =
        -(x - ρ*y)^2 / (2 * (1 - ρ^2)) - y^2/2 := by field_simp; ring
    rw [h_lhs]
    have h_first_neg : -(x - ρ*y)^2 / (2 * (1 - ρ^2)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith [h_sq_nonneg]
    linarith
  have h_numer_eq : bivariateGaussianPDF ρ x y * (ρ * y - x) / (1 - ρ^2) * (ρ * x - y) +
      bivariateGaussianPDF ρ x y * ρ =
      bivariateGaussianPDF ρ x y * ((ρ * y - x) * (ρ * x - y) / (1 - ρ^2) + ρ) := by ring
  rw [h_deriv_x, h_numer_eq, norm_div, Real.norm_of_nonneg (le_of_lt h_denom_pos)]
  rw [div_le_iff₀ h_denom_pos, norm_mul, Real.norm_of_nonneg h_f_nonneg]
  have h_rhs_eq : (2 * Real.pi * (1 - ρ^2)^(3/2 : ℝ))⁻¹ * (2 + 2 * y^2) *
      Real.exp (-y^2/4) * (1 - ρ^2) =
      (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * (2 + 2 * y^2) * Real.exp (-y^2/4) := by
    have h_sqrt_eq : (1 - ρ^2)^(3/2 : ℝ) = Real.sqrt (1 - ρ^2) * (1 - ρ^2) := by
      rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num,
          Real.rpow_add h_denom_pos, Real.rpow_one]
      congr 1
      exact (Real.sqrt_eq_rpow (1 - ρ^2)).symm
    have h_sqrt_pos : 0 < Real.sqrt (1 - ρ^2) := Real.sqrt_pos.mpr h_denom_pos
    rw [h_sqrt_eq]
    field_simp [ne_of_gt h_denom_pos, ne_of_gt h_sqrt_pos]
  rw [h_rhs_eq]
  have h_coeff_pos : 0 < (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ := by positivity
  have h_rho_bd : |ρ| ≤ 1 := le_of_lt hρ_abs
  have h_σsq : 0 < 1 - ρ^2 := h_denom_pos
  have h_sqrt_pos : 0 < Real.sqrt (1 - ρ^2) := Real.sqrt_pos.mpr h_σsq
  calc bivariateGaussianPDF ρ x y * |((ρ * y - x) * (ρ * x - y) / (1 - ρ^2) + ρ)|
      ≤ (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-y^2/2) *
        (2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1) := by
        have h_e_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
        have h_sqrt_e_pos : 0 < Real.sqrt (Real.exp 1) := Real.sqrt_pos.mpr h_e_pos
        -- Factor the density to expose the Gaussian decay in u = x - ρy
        have h_pdf_factor : bivariateGaussianPDF ρ x y =
            (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
            Real.exp (-(x - ρ*y)^2 / (2*(1 - ρ^2))) * Real.exp (-y^2/2) := by
          unfold bivariateGaussianPDF
          rw [quadratic_completion_x]
          have h_exp_split : Real.exp (-((x - ρ*y)^2 + (1 - ρ^2)*y^2) / (2 * (1 - ρ^2))) =
              Real.exp (-(x - ρ*y)^2 / (2*(1 - ρ^2))) * Real.exp (-y^2/2) := by
            rw [← Real.exp_add]; congr 1; field_simp; ring
          rw [h_exp_split]; ring
        calc bivariateGaussianPDF ρ x y * |((ρ * y - x) * (ρ * x - y) / (1 - ρ^2) + ρ)|
            = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
              Real.exp (-(x - ρ*y)^2 / (2*(1 - ρ^2))) * Real.exp (-y^2/2) *
              |((ρ * y - x) * (ρ * x - y) / (1 - ρ^2) + ρ)| := by rw [h_pdf_factor]
          _ = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-y^2/2) *
              (Real.exp (-(x - ρ*y)^2 / (2*(1 - ρ^2))) *
               |((ρ * y - x) * (ρ * x - y) / (1 - ρ^2) + ρ)|) := by ring
          _ ≤ (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-y^2/2) *
              (2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              -- exp(-(x-ρy)²/(2σ²)) · |factor| ≤ 2/e + |y|/√e + 1
              have h_gauss_nonneg : 0 ≤ Real.exp (-(x - ρ*y)^2 / (2*(1 - ρ^2))) :=
                Real.exp_nonneg _
              have h_lin1 : |ρ * y - x| ≤ |y| + |x| := abs_rho_mul_sub_le ρ y x h_rho_bd
              have h_lin2 : |ρ * x - y| ≤ |x| + |y| := abs_rho_mul_sub_le ρ x y h_rho_bd
              have h_quad : |ρ * y - x| * |ρ * x - y| ≤ (|y| + |x|)^2 :=
                abs_rho_factor_product_le ρ y x h_rho_bd
              have h_factor_bound : |((ρ * y - x) * (ρ * x - y) / (1 - ρ^2) + ρ)| ≤
                  (|y| + |x|)^2 / (1 - ρ^2) + |ρ| := by
                calc |((ρ * y - x) * (ρ * x - y) / (1 - ρ^2) + ρ)|
                    ≤ |(ρ * y - x) * (ρ * x - y) / (1 - ρ^2)| + |ρ| := abs_add_le _ _
                  _ = |ρ * y - x| * |ρ * x - y| / (1 - ρ^2) + |ρ| := by
                      rw [abs_div, abs_mul, abs_of_pos h_σsq]
                  _ ≤ (|y| + |x|)^2 / (1 - ρ^2) + |ρ| := by gcongr
              set u := x - ρ * y with hu_def
              set σsq := 1 - ρ^2 with hσsq_def
              have hσsq_pos : 0 < σsq := h_σsq
              have hσsq_le_one : σsq ≤ 1 := one_sub_sq_le_one ρ
              -- In terms of u, the factor is -ρu²/σ² + uy + ρ
              have h_factor_eq : (ρ * y - x) * (ρ * x - y) / σsq + ρ =
                  -ρ * u^2 / σsq + u * y + ρ := by
                have h1 : ρ * y - x = -u := by rw [hu_def]; ring
                have h2 : ρ * x - y = ρ * u - σsq * y := by
                  rw [hu_def, hσsq_def]; ring
                rw [h1, h2]
                field_simp [ne_of_gt hσsq_pos]
                ring
              rw [h_factor_eq]
              -- Triangle inequality for |factor|
              have h_factor_bound' : |-ρ * u^2 / σsq + u * y + ρ| ≤
                  |ρ| * u^2 / σsq + |u| * |y| + |ρ| := by
                have h1 : |-ρ * u^2 / σsq + u * y + ρ| ≤ |-ρ * u^2 / σsq| + |u * y + ρ| := by
                  have : -ρ * u^2 / σsq + u * y + ρ = -ρ * u^2 / σsq + (u * y + ρ) := by ring
                  rw [this]; exact abs_add_le (-ρ * u^2 / σsq) (u * y + ρ)
                have h2 : |u * y + ρ| ≤ |u * y| + |ρ| := abs_add_le (u * y) ρ
                have h3 : |-ρ * u^2 / σsq| = |ρ| * u^2 / σsq := by
                  rw [abs_div, abs_mul, abs_neg]
                  have h_sq : |u^2| = u^2 := abs_of_nonneg (sq_nonneg u)
                  rw [abs_of_pos hσsq_pos, h_sq]
                have h4 : |u * y| = |u| * |y| := abs_mul u y
                linarith [h1, h2, h3, h4]
              have ha_pos : 0 < 1 / (2 * σsq) := by positivity
              have h_exp_eq : Real.exp (-(x - ρ*y)^2 / (2*(1 - ρ^2))) =
                  Real.exp (-(1 / (2 * σsq)) * u^2) := by
                congr 1; rw [hu_def, hσsq_def]; field_simp
              rw [h_exp_eq]
              -- First term: exp(-u²/(2σ²)) · |ρ|u²/σ² ≤ |ρ| · (2/e)
              have h_sq_term : Real.exp (-(1 / (2 * σsq)) * u^2) * (|ρ| * u^2 / σsq) ≤
                  |ρ| * (2 / Real.exp 1) := by
                have h1 := sq_mul_exp_neg_sq_le (1 / (2 * σsq)) ha_pos u
                have h_rhs : 1 / (1 / (2 * σsq) * Real.exp 1) = 2 * σsq / Real.exp 1 := by
                  field_simp [ne_of_gt (Real.exp_pos 1), ne_of_gt hσsq_pos]
                rw [h_rhs] at h1
                calc Real.exp (-(1 / (2 * σsq)) * u^2) * (|ρ| * u^2 / σsq)
                    = |ρ| / σsq * (u^2 * Real.exp (-(1 / (2 * σsq)) * u^2)) := by ring
                  _ ≤ |ρ| / σsq * (2 * σsq / Real.exp 1) := by
                      apply mul_le_mul_of_nonneg_left h1 (by positivity)
                  _ = |ρ| * (2 / Real.exp 1) := by
                      field_simp [ne_of_gt hσsq_pos, ne_of_gt (Real.exp_pos 1)]
              -- Second term: exp(-u²/(2σ²)) · |u||y| ≤ |y|/√e
              have h_lin_term : Real.exp (-(1 / (2 * σsq)) * u^2) * (|u| * |y|) ≤
                  |y| / Real.sqrt (Real.exp 1) := by
                have h1 := abs_mul_exp_neg_sq_le (1 / (2 * σsq)) ha_pos u
                have h_rhs : 1 / Real.sqrt (2 * (1 / (2 * σsq)) * Real.exp 1) =
                    Real.sqrt σsq / Real.sqrt (Real.exp 1) := by
                  have h2 : 2 * (1 / (2 * σsq)) * Real.exp 1 = Real.exp 1 / σsq := by
                    field_simp [ne_of_gt hσsq_pos]
                  rw [h2, Real.sqrt_div (le_of_lt (Real.exp_pos 1))]
                  rw [one_div, inv_div]
                rw [h_rhs] at h1
                have h_sqrt_le : Real.sqrt σsq ≤ 1 := by
                  have hσsq_le : σsq ≤ 1 := by simp only [hσsq_def]; exact one_sub_sq_le_one ρ
                  rwa [Real.sqrt_le_one]
                calc Real.exp (-(1 / (2 * σsq)) * u^2) * (|u| * |y|)
                    = |y| * (|u| * Real.exp (-(1 / (2 * σsq)) * u^2)) := by ring
                  _ ≤ |y| * (Real.sqrt σsq / Real.sqrt (Real.exp 1)) := by
                      apply mul_le_mul_of_nonneg_left h1 (abs_nonneg y)
                  _ ≤ |y| * (1 / Real.sqrt (Real.exp 1)) := by
                      apply mul_le_mul_of_nonneg_left _ (abs_nonneg y)
                      apply div_le_div_of_nonneg_right h_sqrt_le (le_of_lt (Real.sqrt_pos.mpr (Real.exp_pos 1)))
                  _ = |y| / Real.sqrt (Real.exp 1) := by ring
              -- Third term: exp(-u²/(2σ²)) · |ρ| ≤ 1
              have h_const_term : Real.exp (-(1 / (2 * σsq)) * u^2) * |ρ| ≤ 1 := by
                have h_exp_le_one : Real.exp (-(1 / (2 * σsq)) * u^2) ≤ 1 := by
                  rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg u]
                calc Real.exp (-(1 / (2 * σsq)) * u^2) * |ρ|
                    ≤ 1 * |ρ| := by apply mul_le_mul_of_nonneg_right h_exp_le_one (abs_nonneg ρ)
                  _ = |ρ| := one_mul _
                  _ ≤ 1 := h_rho_bd
              calc Real.exp (-(1 / (2 * σsq)) * u^2) * |-ρ * u^2 / σsq + u * y + ρ|
                  ≤ Real.exp (-(1 / (2 * σsq)) * u^2) * (|ρ| * u^2 / σsq + |u| * |y| + |ρ|) := by
                      apply mul_le_mul_of_nonneg_left h_factor_bound' (Real.exp_nonneg _)
                _ = Real.exp (-(1 / (2 * σsq)) * u^2) * (|ρ| * u^2 / σsq) +
                    Real.exp (-(1 / (2 * σsq)) * u^2) * (|u| * |y|) +
                    Real.exp (-(1 / (2 * σsq)) * u^2) * |ρ| := by ring
                _ ≤ |ρ| * (2 / Real.exp 1) + |y| / Real.sqrt (Real.exp 1) + 1 := by
                    linarith [h_sq_term, h_lin_term, h_const_term]
                _ ≤ 1 * (2 / Real.exp 1) + |y| / Real.sqrt (Real.exp 1) + 1 := by gcongr
                _ = 2 / Real.exp 1 + |y| / Real.sqrt (Real.exp 1) + 1 := by ring
    _ ≤ (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-y^2/2) * (2 + 2 * y^2) := by
        -- `poly_bound_le_quadratic`: 2/e + |y|/√e + 1 ≤ 2 + 2y²
        apply mul_le_mul_of_nonneg_left (poly_bound_le_quadratic y) (by positivity)
    _ ≤ (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * (2 + 2 * y^2) * Real.exp (-y^2/4) := by
        have h_exp_ineq : Real.exp (-y^2/2) ≤ Real.exp (-y^2/4) := by
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg y]
        calc (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-y^2/2) * (2 + 2 * y^2)
            = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * (2 + 2 * y^2) * Real.exp (-y^2/2) := by ring
          _ ≤ (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * (2 + 2 * y^2) * Real.exp (-y^2/4) := by
              apply mul_le_mul_of_nonneg_left h_exp_ineq (by positivity)

end Gaussian
