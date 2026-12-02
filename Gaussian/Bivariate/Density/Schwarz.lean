import Gaussian.Bivariate.Density.DifferentiabilityRho
import Gaussian.Bivariate.Density.PDFProperties
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Symmetry of mixed partials of the bivariate Gaussian PDF

For `|ρ| < 1` the mixed partial derivatives of the bivariate Gaussian PDF are equal,
`∂/∂y[∂f/∂x](x, y) = ∂/∂x[∂f/∂y](x, y)`. The proof computes both sides from the explicit
first derivatives `∂f/∂x = f · (ρy - x)/(1-ρ²)` and `∂f/∂y = f · (ρx - y)/(1-ρ²)`. -/

/-- The derivative of `s ↦ ρs - c` is `ρ`. -/
private lemma deriv_linear_sub_const (ρ c t : ℝ) : deriv (fun s => ρ * s - c) t = ρ := by
  have h1 : deriv (fun s : ℝ => ρ * s) t = ρ := by
    rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  have h2 : deriv (fun _ : ℝ => c) t = 0 := deriv_const t c
  calc deriv (fun s => ρ * s - c) t
      = deriv (fun s => ρ * s) t - deriv (fun _ => c) t := by
          apply deriv_sub
          · exact (differentiable_const ρ).mul differentiable_id |>.differentiableAt
          · exact differentiableAt_const c
    _ = ρ - 0 := by rw [h1, h2]
    _ = ρ := by ring

/-- For `|ρ| < 1`, the mixed partials of the bivariate Gaussian density agree:
`∂/∂y[∂f/∂x](x, y) = ∂/∂x[∂f/∂y](x, y)`. Both sides are computed explicitly with the
product rule. -/
lemma bivariateGaussianPDF_schwarz (ρ x y : ℝ) (hρ : |ρ| < 1) :
    deriv (fun y' => deriv (fun u => bivariateGaussianPDF ρ u y') x) y =
    deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have hσsq_ne : (1 : ℝ) - ρ^2 ≠ 0 := ne_of_gt hσsq_pos

  have h_deriv_x_formula : ∀ y', deriv (fun u => bivariateGaussianPDF ρ u y') x =
      bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) :=
    fun y' => bivariateGaussianPDF_deriv_x_eq ρ x y' hρ

  have h_lhs_eq : deriv (fun y' => deriv (fun u => bivariateGaussianPDF ρ u y') x) y =
      deriv (fun y' => bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2)) y := by
    congr 1; ext y'; exact h_deriv_x_formula y'

  have h_deriv_y : deriv (fun y' => bivariateGaussianPDF ρ x y') y =
      bivariateGaussianPDF ρ x y * (ρ * x - y) / (1 - ρ^2) :=
    bivariateGaussianPDF_deriv_y_eq ρ x y hρ

  have h_deriv_lin : deriv (fun y' => ρ * y' - x) y = ρ := deriv_linear_sub_const ρ x y

  have hf_diff_y : DifferentiableAt ℝ (fun y' => bivariateGaussianPDF ρ x y') y :=
    (bivariateGaussianPDF_differentiable_y ρ x).differentiableAt
  have hg_diff_y : DifferentiableAt ℝ (fun y' => ρ * y' - x) y := by
    apply DifferentiableAt.sub
    · exact (differentiable_const ρ).mul differentiable_id |>.differentiableAt
    · exact differentiableAt_const x

  have h_lhs_prod : deriv (fun y' => bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2)) y =
      (deriv (fun y' => bivariateGaussianPDF ρ x y') y * (ρ * y - x) +
        bivariateGaussianPDF ρ x y * deriv (fun y' => ρ * y' - x) y) / (1 - ρ^2) := by
    rw [deriv_div_const]; congr 1; exact deriv_mul hf_diff_y hg_diff_y

  have h_inner_deriv : ∀ u, deriv (fun v => bivariateGaussianPDF ρ u v) y =
      bivariateGaussianPDF ρ u y * (ρ * u - y) / (1 - ρ^2) := fun u =>
    bivariateGaussianPDF_deriv_y_eq ρ u y hρ

  have h_rhs_eq : deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x =
      deriv (fun u => bivariateGaussianPDF ρ u y * (ρ * u - y) / (1 - ρ^2)) x := by
    congr 1; ext u; exact h_inner_deriv u

  have h_deriv_x' : deriv (fun u => bivariateGaussianPDF ρ u y) x =
      bivariateGaussianPDF ρ x y * (ρ * y - x) / (1 - ρ^2) :=
    h_deriv_x_formula y

  have h_deriv_lin' : deriv (fun u => ρ * u - y) x = ρ := deriv_linear_sub_const ρ y x

  have hf_diff_x : DifferentiableAt ℝ (fun u => bivariateGaussianPDF ρ u y) x :=
    (bivariateGaussianPDF_differentiable_x ρ y).differentiableAt
  have hg_diff_x : DifferentiableAt ℝ (fun u => ρ * u - y) x := by
    apply DifferentiableAt.sub
    · exact (differentiable_const ρ).mul differentiable_id |>.differentiableAt
    · exact differentiableAt_const y

  have h_rhs_prod : deriv (fun u => bivariateGaussianPDF ρ u y * (ρ * u - y) / (1 - ρ^2)) x =
      (deriv (fun u => bivariateGaussianPDF ρ u y) x * (ρ * x - y) +
        bivariateGaussianPDF ρ x y * deriv (fun u => ρ * u - y) x) / (1 - ρ^2) := by
    rw [deriv_div_const]; congr 1; exact deriv_mul hf_diff_x hg_diff_x

  rw [h_lhs_eq, h_lhs_prod, h_deriv_y, h_deriv_lin]
  rw [h_rhs_eq, h_rhs_prod, h_deriv_x', h_deriv_lin']
  have hσsq_sq_ne : (1 - ρ^2)^2 ≠ 0 := pow_ne_zero 2 hσsq_ne
  field_simp

end Gaussian
