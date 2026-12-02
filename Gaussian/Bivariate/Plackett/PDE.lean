import Gaussian.Bivariate.Density.PartialDerivatives
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Plackett's PDE for the bivariate Gaussian

This file proves `∂f/∂ρ = ∂²f/∂x∂y` for the bivariate Gaussian density `f_ρ` with `|ρ| < 1`
(`bivariateGaussianPDF_pde`). Both sides equal
  `f_ρ(x,y) · (ρ/σ² + (x-ρy)(y-ρx)/σ⁴)`,
where `σ² = 1 - ρ²`. -/

/-- **Plackett's PDE**: for `|ρ| < 1` the bivariate Gaussian density satisfies
`∂f/∂ρ = ∂²f/∂x∂y`.

Writing `σ² = 1 - ρ²`, the density is
  `f_ρ(x,y) = C(ρ) · exp(-Q(x,y)/(2σ²))`
where `Q(x,y) = x² - 2ρxy + y²` and `C(ρ) = (2πσ)⁻¹`. Computing `∂f/∂ρ` and `∂²f/∂x∂y`, both
reduce to
  `f_ρ · (ρ/σ² + (x-ρy)(y-ρx)/σ⁴)`.

This identity is the main step of Plackett's formula. -/
lemma bivariateGaussianPDF_pde (ρ x y : ℝ) (hρ : |ρ| < 1) :
    deriv (fun t => bivariateGaussianPDF t x y) ρ =
    deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x := by
  -- Both sides equal f_ρ(x,y) · (ρ/(1-ρ²) + (x-ρy)(y-ρx)/(1-ρ²)²)
  have hσ_sq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt ρ hρ
  have hσ_sq_ne : 1 - ρ^2 ≠ 0 := ne_of_gt hσ_sq_pos
  set σsq := 1 - ρ^2 with hσsq_def

  -- ∂f/∂ρ by `deriv_bivariateGaussianPDF_rho`
  have hderiv_rho : deriv (fun t => bivariateGaussianPDF t x y) ρ =
      bivariateGaussianPDF ρ x y * (ρ / σsq + (x - ρ*y) * (y - ρ*x) / σsq^2) :=
    deriv_bivariateGaussianPDF_rho ρ x y hρ

  -- ∂f/∂y by `deriv_bivariateGaussianPDF_y`
  have h_inner : ∀ u, deriv (fun v => bivariateGaussianPDF ρ u v) y =
      bivariateGaussianPDF ρ u y * (ρ * u - y) / σsq := fun u =>
    deriv_bivariateGaussianPDF_y ρ u y hρ

  -- ∂/∂u [f(ρ,u,y) (ρu - y) / σ²]
  have hderiv_uv : deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x =
      bivariateGaussianPDF ρ x y * (ρ / σsq + (x - ρ*y) * (y - ρ*x) / σsq^2) := by
    simp_rw [h_inner]
    -- Product rule: ∂/∂u [f(ρ,u,y) (ρu - y) / σ²] = (∂f/∂u) (ρu - y)/σ² + f ρ/σ²

    have hg_diff : DifferentiableAt ℝ (fun u => bivariateGaussianPDF ρ u y) x :=
      differentiableAt_bivariateGaussianPDF_x ρ y hρ x

    have hh_diff : DifferentiableAt ℝ (fun u => (ρ*u - y)/σsq) x := by
      apply DifferentiableAt.div_const
      exact ((differentiable_const _).mul differentiable_id).sub (differentiable_const _) |>.differentiableAt

    have heq_prod : (fun u => bivariateGaussianPDF ρ u y * (ρ * u - y) / σsq) =
        (fun u => bivariateGaussianPDF ρ u y) * (fun u => (ρ * u - y) / σsq) := by
      ext u; simp only [Pi.mul_apply]; ring
    rw [heq_prod, deriv_mul hg_diff hh_diff]

    -- ∂f/∂u by `deriv_bivariateGaussianPDF_x`
    have hg_deriv : deriv (fun u => bivariateGaussianPDF ρ u y) x =
        bivariateGaussianPDF ρ x y * (ρ*y - x) / σsq :=
      deriv_bivariateGaussianPDF_x ρ x y hρ

    -- ∂/∂u [(ρu - y)/σ²] = ρ/σ²
    have hh_deriv : deriv (fun u => (ρ*u - y)/σsq) x = ρ/σsq := by
      rw [deriv_div_const]
      have hdiff_ρu : Differentiable ℝ (fun u => ρ*u) := differentiable_id.const_mul ρ
      have hmul : (fun u => ρ*u - y) = (fun u => ρ*u) - (fun _ => y) := by
        ext u; simp only [Pi.sub_apply]
      rw [hmul, deriv_sub hdiff_ρu.differentiableAt (differentiableAt_const _)]
      simp only [deriv_const']
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one, sub_zero]

    rw [hg_deriv, hh_deriv]

    have hσsq_sq_ne : σsq^2 ≠ 0 := pow_ne_zero 2 hσ_sq_ne
    field_simp
    ring

  rw [hderiv_rho, hderiv_uv]

end Gaussian
