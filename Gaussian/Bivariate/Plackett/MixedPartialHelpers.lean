import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.PDFProperties
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# The cross partial of the bivariate Gaussian density

For `|ρ| < 1`, this file gives the formula
`∂²f/∂x∂y = (∂f/∂x · (ρx - y) + f · ρ) / (1 - ρ²)` for the bivariate Gaussian density `f`,
continuity of the cross partial in each variable, the bound
`f(t, x, y) ≤ (2π√(1-t²))⁻¹ exp(-y²/2)`, and continuity in `x` of the inner integral
`x ↦ ∫ y ∈ Iic b, f(t, x, y)`. -/

/-- For `|ρ| < 1`, the cross partial of the bivariate Gaussian density is
`∂²f/∂x∂y = (∂f/∂x · (ρx - y) + f · ρ) / (1 - ρ²)`. -/
lemma crossPartial_formula (ρ x y : ℝ) (hρ : |ρ| < 1) :
    deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x =
    (deriv (fun u => bivariateGaussianPDF ρ u y) x * (ρ * x - y) +
     bivariateGaussianPDF ρ x y * ρ) / (1 - ρ^2) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have h_inner_formula : ∀ u, deriv (fun v => bivariateGaussianPDF ρ u v) y =
      bivariateGaussianPDF ρ u y * (ρ * u - y) / (1 - ρ^2) :=
    fun u => bivariateGaussianPDF_deriv_y_eq ρ u y hρ
  have h_func_eq : (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) =
      (fun u => bivariateGaussianPDF ρ u y * (ρ * u - y) / (1 - ρ^2)) := by
    ext u; exact h_inner_formula u
  rw [h_func_eq, deriv_div_const]
  congr 1
  have hf_diff : DifferentiableAt ℝ (fun u => bivariateGaussianPDF ρ u y) x :=
    (bivariateGaussianPDF_differentiable_x ρ y).differentiableAt
  have hlin_diff : DifferentiableAt ℝ (fun u => ρ * u - y) x :=
    (differentiable_const ρ).mul differentiable_id |>.sub (differentiable_const y) |>.differentiableAt
  have hderiv_lin : deriv (fun u => ρ * u - y) x = ρ := by
    have h1 : deriv (fun u : ℝ => ρ * u) x = ρ := by
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    have h2 : deriv (fun _ : ℝ => y) x = 0 := deriv_const x y
    have hdiff1 : DifferentiableAt ℝ (fun u : ℝ => ρ * u) x :=
      (differentiable_const ρ).mul differentiable_id |>.differentiableAt
    have hdiff2 : DifferentiableAt ℝ (fun _ : ℝ => y) x := differentiableAt_const y
    have h_func_eq' : (fun u => ρ * u - y) = (fun u => ρ * u) - (fun _ => y) := by
      ext u; simp only [Pi.sub_apply]
    rw [h_func_eq', deriv_sub hdiff1 hdiff2, h1, h2, sub_zero]
  have key := deriv_mul hf_diff hlin_diff
  convert key using 2
  · rw [hderiv_lin]

/-- The cross partial ∂²f/∂x∂y is continuous in y for fixed ρ and x. -/
lemma crossPartial_continuous_y (ρ x : ℝ) (hρ : |ρ| < 1) :
    Continuous (fun y => deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have h_f_cont : Continuous (fun y => bivariateGaussianPDF ρ x y) := bivariateGaussianPDF_continuous_y ρ x
  have h_df_cont : Continuous (fun y => deriv (fun u => bivariateGaussianPDF ρ u y) x) := by
    have h_df_eq : ∀ y, deriv (fun u => bivariateGaussianPDF ρ u y) x =
        bivariateGaussianPDF ρ x y * (ρ * y - x) / (1 - ρ^2) :=
      fun y => bivariateGaussianPDF_deriv_x_eq ρ x y hρ
    exact (h_f_cont.mul (continuous_const.mul continuous_id |>.sub continuous_const) |>.div_const _).congr
      (fun y => (h_df_eq y).symm)
  have h_result : Continuous (fun y =>
      (deriv (fun u => bivariateGaussianPDF ρ u y) x * (ρ * x - y) +
       bivariateGaussianPDF ρ x y * ρ) / (1 - ρ^2)) := by
    apply Continuous.div_const
    apply Continuous.add
    · exact h_df_cont.mul (continuous_const.sub continuous_id)
    · exact h_f_cont.mul continuous_const
  exact h_result.congr (fun y => (crossPartial_formula ρ x y hρ).symm)

/-- The cross partial ∂²f/∂x∂y is continuous in x for fixed ρ and y. -/
lemma crossPartial_continuous_x (ρ y : ℝ) (hρ : |ρ| < 1) :
    Continuous (fun x => deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x) := by
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  have h_f_cont : Continuous (fun x => bivariateGaussianPDF ρ x y) := bivariateGaussianPDF_continuous_x ρ y
  have h_df_cont : Continuous (fun x => deriv (fun u => bivariateGaussianPDF ρ u y) x) := by
    have h_df_eq : ∀ x, deriv (fun u => bivariateGaussianPDF ρ u y) x =
        bivariateGaussianPDF ρ x y * (ρ * y - x) / (1 - ρ^2) :=
      fun x => bivariateGaussianPDF_deriv_x_eq ρ x y hρ
    exact (h_f_cont.mul (continuous_const.sub continuous_id) |>.div_const _).congr
      (fun x => (h_df_eq x).symm)
  have h_result : Continuous (fun x =>
      (deriv (fun u => bivariateGaussianPDF ρ u y) x * (ρ * x - y) +
       bivariateGaussianPDF ρ x y * ρ) / (1 - ρ^2)) := by
    apply Continuous.div_const
    apply Continuous.add
    · exact h_df_cont.mul (continuous_const.mul continuous_id |>.sub continuous_const)
    · exact h_f_cont.mul continuous_const
  exact h_result.congr (fun x => (crossPartial_formula ρ x y hρ).symm)

/-- For `|t| < 1`, the bivariate Gaussian density satisfies
`f(t, x, y) ≤ (2π√(1-t²))⁻¹ · exp(-y²/2)`, uniformly in `x`. -/
lemma bivariateGaussianPDF_le_marginal_y (t x y : ℝ) (ht : |t| < 1) :
    bivariateGaussianPDF t x y ≤ (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-y^2 / 2) := by
  have hσsq_pos : 1 - t^2 > 0 := one_sub_sq_pos_of_abs_lt t ht
  unfold bivariateGaussianPDF
  have h_quad_nonneg : 0 ≤ (x - t * y)^2 := sq_nonneg _
  have h_sq_term : x^2 - 2*t*x*y + y^2 = (x - t*y)^2 + (1 - t^2)*y^2 := by ring
  rw [h_sq_term]
  have h_exp_mono : Real.exp (-((x - t*y)^2 + (1 - t^2)*y^2) / (2 * (1 - t^2))) ≤
      Real.exp (-((1 - t^2)*y^2) / (2 * (1 - t^2))) := by
    apply Real.exp_le_exp_of_le
    have h2σ_pos : 0 < 2 * (1 - t^2) := by linarith
    apply div_le_div_of_nonneg_right _ (le_of_lt h2σ_pos)
    linarith [h_quad_nonneg]
  have h_simplify : -((1 - t^2)*y^2) / (2 * (1 - t^2)) = -y^2 / 2 := by field_simp
  calc (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-((x - t*y)^2 + (1 - t^2)*y^2) / (2 * (1 - t^2)))
      ≤ (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-((1 - t^2)*y^2) / (2 * (1 - t^2))) := by
        apply mul_le_mul_of_nonneg_left h_exp_mono (by positivity)
    _ = (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-y^2 / 2) := by rw [h_simplify]

/-- The inner integral x ↦ ∫ y in Iic b, PDF(t,x,y) dy is continuous in x. -/
lemma innerIntegral_continuous_x (t b : ℝ) (ht : |t| < 1) :
    Continuous (fun x => ∫ y in Set.Iic b, bivariateGaussianPDF t x y) := by
  have hσsq_pos : 1 - t^2 > 0 := one_sub_sq_pos_of_abs_lt t ht
  apply continuous_of_dominated (F := fun x y => bivariateGaussianPDF t x y)
    (bound := fun y => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-y^2 / 2))
  · intro x
    exact (bivariateGaussianPDF_continuous_y t x).aestronglyMeasurable
  · intro x
    filter_upwards with y
    rw [Real.norm_of_nonneg (le_of_lt (bivariateGaussianPDF_pos t x y ht))]
    exact bivariateGaussianPDF_le_marginal_y t x y ht
  · have h_half_pos : (0 : ℝ) < 1/2 := by norm_num
    have h_eq : (fun y : ℝ => Real.exp (-y^2 / 2)) = (fun y => Real.exp (-(1/2) * y^2)) := by
      ext y; ring_nf
    have h_full_int : Integrable (fun y => Real.exp (-(1/2) * y^2)) := integrable_exp_neg_mul_sq h_half_pos
    have h_bound_int : Integrable (fun y => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-y^2 / 2)) := by
      have : (fun y => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-y^2 / 2)) =
          (fun y => (2 * Real.pi * Real.sqrt (1 - t^2))⁻¹ * Real.exp (-(1/2) * y^2)) := by
        ext y; congr 1; ring_nf
      rw [this]
      exact h_full_int.const_mul _
    exact h_bound_int.integrableOn
  · filter_upwards with y
    exact bivariateGaussianPDF_continuous_x t y

end Gaussian
