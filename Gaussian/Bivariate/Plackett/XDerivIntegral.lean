import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Plackett.PDE
import Gaussian.Bivariate.Density.AsymptoticDecay
import Gaussian.Bivariate.Density.DerivativeBounds
import Gaussian.Bivariate.Density.PolynomialBounds
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Bivariate.Density.PDFProperties
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# The y-integral of the cross partial is the x-derivative

For `|t| < 1`, this file proves `∫ y ∈ Iic b, ∂ₜ f(t, x, y) = ∂ₓ f(t, x, b)` for the bivariate
Gaussian density `f` (`crossPartial_integral_eq_deriv_x`), by Plackett's PDE and the fundamental
theorem of calculus on `(-∞, b]`. -/

/-- For `|t| < 1`, the integral over `y ≤ b` of the `t`-derivative of the bivariate Gaussian
density equals the `x`-derivative at `y = b`:
`∫ y ∈ Iic b, ∂ₜ f(t, x, y) = ∂ₓ f(t, x, b)`.

By the PDE, `∂f/∂t = ∂²f/∂x∂y = ∂/∂y(∂f/∂x)`. Integrating from `-∞` to `b`,
`∫_{-∞}^b ∂/∂y(∂f/∂x) dy = (∂f/∂x)(t,x,b) - lim_{y→-∞}(∂f/∂x)(t,x,y) = (∂f/∂x)(t,x,b)`,
since `∂f/∂x = f · (ty - x)/(1 - t²)` tends to `0` as `y → -∞`. -/
lemma crossPartial_integral_eq_deriv_x (t x b : ℝ) (ht : |t| < 1) :
    ∫ y in Set.Iic b, deriv (fun s => bivariateGaussianPDF s x y) t =
    deriv (fun u => bivariateGaussianPDF t u b) x := by
  have hσsq_pos : 1 - t^2 > 0 := one_sub_sq_pos_of_abs_lt t ht
  -- By the PDE, ∂f/∂ρ = ∂²f/∂x∂y
  have h_pde : ∀ y', deriv (fun s => bivariateGaussianPDF s x y') t =
      deriv (fun u => deriv (fun v => bivariateGaussianPDF t u v) y') x :=
    fun y' => bivariateGaussianPDF_pde t x y' ht
  -- ∂ₓ f(t, x, y') = f(t, x, y') (ty' - x)/(1 - t²)
  have h_deriv_x : ∀ y', deriv (fun u => bivariateGaussianPDF t u y') x =
      bivariateGaussianPDF t x y' * (t * y' - x) / (1 - t^2) :=
    fun y' => bivariateGaussianPDF_deriv_x_eq t x y' ht
  rw [h_deriv_x b]
  -- g(y) = ∂ₓ f(t, x, y); the claim is ∫_{-∞}^b g' = g(b)
  let g : ℝ → ℝ := fun y' => deriv (fun u => bivariateGaussianPDF t u y') x
  -- g(y) → 0 as y → -∞
  have h_g_decay : Filter.Tendsto g Filter.atBot (nhds 0) := by
    simp only [g]
    simp_rw [h_deriv_x]
    have h_rewrite : ∀ y', bivariateGaussianPDF t x y' * (t * y' - x) / (1 - t^2) =
        (bivariateGaussianPDF t x y' * (t * y' - x)) * (1 - t^2)⁻¹ := fun y' => by ring
    simp_rw [h_rewrite]
    -- `tendsto_pdf_mul_linear_atBot`: f(t, x, y) (ty - x) → 0
    rw [show (0 : ℝ) = 0 * (1 - t^2)⁻¹ by ring]
    exact (tendsto_pdf_mul_linear_atBot t x ht).mul_const _
  -- g has derivative the cross partial at every point
  have h_g_deriv : ∀ y' ∈ Set.Iic b, HasDerivAt g
      (deriv (fun u => deriv (fun v => bivariateGaussianPDF t u v) y') x) y' := by
    intro y' _
    simp only [g]
    -- g(y) = f (ty - x)/(1 - t²) is differentiable in y
    have h_diff_in_y : DifferentiableAt ℝ (fun y'' => deriv (fun u => bivariateGaussianPDF t u y'') x) y' := by
      simp_rw [h_deriv_x]
      apply DifferentiableAt.div_const
      apply DifferentiableAt.mul
      · exact bivariateGaussianPDF_differentiable_y t x y'
      · exact differentiableAt_id.const_mul t |>.sub (differentiableAt_const x)
    -- ∂_y ∂_x f = ∂_x ∂_y f, by computing both sides explicitly
    have h_schwarz : deriv (fun y'' => deriv (fun u => bivariateGaussianPDF t u y'') x) y' =
        deriv (fun u => deriv (fun v => bivariateGaussianPDF t u v) y') x := by
      rw [crossPartial_formula t x y' ht]
      -- ∂_y ∂_x f via the product rule on f (ty - x)/(1 - t²)
      have h_lhs : deriv (fun y'' => deriv (fun u => bivariateGaussianPDF t u y'') x) y' =
          deriv (fun y'' => bivariateGaussianPDF t x y'' * (t * y'' - x) / (1 - t^2)) y' := by
        congr 1; ext y''; exact h_deriv_x y''
      rw [h_lhs]
      have hf_diff : DifferentiableAt ℝ (fun y'' => bivariateGaussianPDF t x y'') y' :=
        (bivariateGaussianPDF_differentiable_y t x).differentiableAt
      have hg_diff : DifferentiableAt ℝ (fun y'' => t * y'' - x) y' :=
        differentiableAt_id.const_mul t |>.sub (differentiableAt_const x)
      rw [deriv_div_const]
      have h_prod_deriv : deriv (fun y'' => bivariateGaussianPDF t x y'' * (t * y'' - x)) y' =
          deriv (fun y'' => bivariateGaussianPDF t x y'') y' * (t * y' - x) +
          bivariateGaussianPDF t x y' * deriv (fun y'' => t * y'' - x) y' := by
        have h_eq : (fun y'' => bivariateGaussianPDF t x y'' * (t * y'' - x)) =
            (fun y'' => bivariateGaussianPDF t x y'') * (fun y'' => t * y'' - x) := by ext; simp [Pi.mul_apply]
        rw [h_eq, deriv_mul hf_diff hg_diff]
      rw [h_prod_deriv]
      rw [bivariateGaussianPDF_deriv_y_eq t x y' ht]
      have h_lin_deriv : deriv (fun y'' => t * y'' - x) y' = t := by
        have h1 : deriv (fun y'' : ℝ => t * y'') y' = t := by
          rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
        have h2 : deriv (fun _ : ℝ => x) y' = 0 := deriv_const _ _
        calc deriv (fun y'' => t * y'' - x) y'
            = deriv (fun y'' => t * y'') y' - deriv (fun _ => x) y' :=
              deriv_sub (differentiableAt_id.const_mul t) (differentiableAt_const x)
          _ = t - 0 := by rw [h1, h2]
          _ = t := by ring
      rw [h_lin_deriv]
      rw [h_deriv_x y']
      ring
    exact h_schwarz ▸ h_diff_in_y.hasDerivAt
  -- The cross partial is integrable on (-∞, b]
  have h_g'_int : MeasureTheory.IntegrableOn
      (fun y' => deriv (fun u => deriv (fun v => bivariateGaussianPDF t u v) y') x)
      (Set.Iic b) := by
    -- By the PDE it equals ∂ₜ f
    have h_eq : ∀ y, deriv (fun u => deriv (fun v => bivariateGaussianPDF t u v) y) x =
        deriv (fun s => bivariateGaussianPDF s x y) t := fun y => (h_pde y).symm
    simp_rw [h_eq]
    -- Dominate ∂ₜ f using `bivariateGaussianPDF_deriv_rho_bound` with c = (1 - t²)/2
    have hc : 0 < (1 - t^2) / 2 := by linarith
    have hc_le : (1 - t^2) / 2 ≤ 1 - t^2 := by linarith
    have h_gauss_int : MeasureTheory.IntegrableOn
        (fun y => Real.exp (-((1 - t^2)/4) * y^2)) (Set.Iic b) :=
      (integrable_exp_neg_mul_sq (by linarith : 0 < (1-t^2)/4)).integrableOn
    have h_poly_gauss_int : MeasureTheory.IntegrableOn
        (fun y => (1 + y^2) * Real.exp (-((1 - t^2)/4) * y^2)) (Set.Iic b) := by
      have h2 : MeasureTheory.IntegrableOn (fun y => y^2 * Real.exp (-((1 - t^2)/4) * y^2)) (Set.Iic b) := by
        have := integrable_rpow_mul_exp_neg_mul_sq (by linarith : 0 < (1-t^2)/4) (by norm_num : (-1:ℝ) < 2)
        apply MeasureTheory.Integrable.integrableOn
        convert this using 2 with y
        simp only [Real.rpow_two]
      have h_add := h_gauss_int.add h2
      apply h_add.congr
      filter_upwards with y
      simp only [Pi.add_apply]; ring
    set C := (2 * Real.pi * Real.sqrt ((1 - t^2)/2))⁻¹ * (1 / ((1 - t^2)/2)) * 2 * (1 + x^2) with hC_def
    have hC_pos : 0 < C := by positivity
    -- Dominating function C (1 + y²) exp(-((1 - t²)/4) y²)
    set g_bound : ℝ → ℝ := fun y => C * ((1 + y^2) * Real.exp (-((1 - t^2)/4) * y^2)) with hg_bound_def
    have h_bound_int : MeasureTheory.IntegrableOn g_bound (Set.Iic b) := by
      simp only [hg_bound_def]
      exact h_poly_gauss_int.const_mul C
    -- Measurability of the derivative
    have h_meas : MeasureTheory.AEStronglyMeasurable
        (fun y => deriv (fun s => bivariateGaussianPDF s x y) t)
        (MeasureTheory.volume.restrict (Set.Iic b)) := by
      apply Measurable.aestronglyMeasurable
      apply Continuous.measurable
      -- Continuity in y: by the PDE, ∂ₜ f is the cross partial
      suffices h_cross_cont : Continuous (fun y' => deriv (fun u => deriv (fun v => bivariateGaussianPDF t u v) y') x) by
        exact h_cross_cont.congr (fun y' => (h_pde y').symm)
      have h_pdf_cont : Continuous (fun y => bivariateGaussianPDF t x y) :=
        bivariateGaussianPDF_continuous_y t x
      -- Explicit formula for the cross partial
      have h_formula : ∀ y', deriv (fun u => deriv (fun v => bivariateGaussianPDF t u v) y') x =
          bivariateGaussianPDF t x y' * (t * y' - x) / (1 - t^2) * (t * x - y') / (1 - t^2) +
          bivariateGaussianPDF t x y' * t / (1 - t^2) := by
        intro y'
        have h_inner : deriv (fun v => bivariateGaussianPDF t x v) y' =
            bivariateGaussianPDF t x y' * (t * x - y') / (1 - t^2) :=
          bivariateGaussianPDF_deriv_y_eq t x y' ht
        -- ∂_x [f(u) (tu - y')/(1 - t²)] = ∂_x f (tu - y')/(1 - t²) + f t/(1 - t²)
        have h_eq : ∀ u, deriv (fun v => bivariateGaussianPDF t u v) y' =
            bivariateGaussianPDF t u y' * (t * u - y') / (1 - t^2) :=
          fun u => bivariateGaussianPDF_deriv_y_eq t u y' ht
        have h_outer_eq : deriv (fun u => deriv (fun v => bivariateGaussianPDF t u v) y') x =
            deriv (fun u => bivariateGaussianPDF t u y' * (t * u - y') / (1 - t^2)) x := by
          congr 1; ext u; exact h_eq u
        rw [h_outer_eq]
        have h_diff_f : DifferentiableAt ℝ (fun u => bivariateGaussianPDF t u y') x :=
          (bivariateGaussianPDF_differentiable_x t y').differentiableAt
        have h_diff_g : DifferentiableAt ℝ (fun u => (t * u - y') / (1 - t^2)) x := by
          apply DifferentiableAt.div_const
          exact (differentiableAt_id.const_mul t).sub (differentiableAt_const y')
        have h_diff_g' : DifferentiableAt ℝ (fun u => t * u - y') x :=
          (differentiableAt_id.const_mul t).sub (differentiableAt_const y')
        have h_hasderiv_f : HasDerivAt (fun u => bivariateGaussianPDF t u y')
            (bivariateGaussianPDF t x y' * (t * y' - x) / (1 - t^2)) x := by
          rw [← bivariateGaussianPDF_deriv_x_eq t x y' ht]
          exact h_diff_f.hasDerivAt
        have h_hasderiv_g : HasDerivAt (fun u => t * u - y') t x := by
          have := (hasDerivAt_id x).const_mul t
          simp only [mul_one] at this
          exact this.sub_const y'
        have h_hasderiv_prod : HasDerivAt (fun u => bivariateGaussianPDF t u y' * (t * u - y'))
            (bivariateGaussianPDF t x y' * (t * y' - x) / (1 - t^2) * (t * x - y') +
             bivariateGaussianPDF t x y' * t) x :=
          h_hasderiv_f.mul h_hasderiv_g
        have h_eq_form : (fun u => bivariateGaussianPDF t u y' * (t * u - y') / (1 - t^2)) =
            (fun u => (bivariateGaussianPDF t u y' * (t * u - y')) / (1 - t^2)) := by ext u; ring
        rw [h_eq_form, deriv_div_const, h_hasderiv_prod.deriv]
        ring
      simp_rw [h_formula]
      -- The explicit formula is continuous in y'
      have h_term1 : Continuous (fun y' => bivariateGaussianPDF t x y' * (t * y' - x) / (1 - t^2) *
          (t * x - y') / (1 - t^2)) := by
        have h1 : Continuous (fun y' => bivariateGaussianPDF t x y' * (t * y' - x)) :=
          h_pdf_cont.mul ((continuous_const.mul continuous_id).sub continuous_const)
        have h2 : Continuous (fun y' => bivariateGaussianPDF t x y' * (t * y' - x) / (1 - t^2)) :=
          h1.div_const _
        have h3 : Continuous (fun y' => bivariateGaussianPDF t x y' * (t * y' - x) / (1 - t^2) * (t * x - y')) :=
          h2.mul (continuous_const.sub continuous_id)
        exact h3.div_const _
      have h_term2 : Continuous (fun y' => bivariateGaussianPDF t x y' * t / (1 - t^2)) := by
        exact (h_pdf_cont.mul continuous_const).div_const _
      exact h_term1.add h_term2
    -- Pointwise bound
    have h_pt_bound : ∀ y, ‖deriv (fun s => bivariateGaussianPDF s x y) t‖ ≤ g_bound y := by
      intro y
      simp only [hg_bound_def, hC_def]
      have h_bound := bivariateGaussianPDF_deriv_rho_bound t x y ((1-t^2)/2) ht hc hc_le
      have hσsq_pos' : 0 < 1 - t^2 := hσsq_pos
      have h_exp_bound : Real.exp (-((1 - t^2)/2 / 2) * y^2) ≤ Real.exp (-((1 - t^2)/4) * y^2) := by
        apply Real.exp_le_exp_of_le; nlinarith [sq_nonneg y, hσsq_pos']
      have h_poly_bound : 2 + 2 * x^2 + 2 * y^2 ≤ 2 * (1 + x^2) * (1 + y^2) := two_add_two_sq_le x y
      calc ‖deriv (fun s => bivariateGaussianPDF s x y) t‖
          ≤ (2 * Real.pi * Real.sqrt ((1 - t^2)/2))⁻¹ * (1 / ((1 - t^2)/2)) *
              (2 + 2 * x^2 + 2 * y^2) * Real.exp (-((1 - t^2)/2 / 2) * y^2) := h_bound
        _ ≤ (2 * Real.pi * Real.sqrt ((1 - t^2)/2))⁻¹ * (1 / ((1 - t^2)/2)) *
              (2 * (1 + x^2) * (1 + y^2)) * Real.exp (-((1 - t^2)/4) * y^2) := by
            apply mul_le_mul _ h_exp_bound (Real.exp_nonneg _) (by positivity)
            apply mul_le_mul_of_nonneg_left h_poly_bound (by positivity)
        _ = (2 * Real.pi * Real.sqrt ((1 - t^2)/2))⁻¹ * (1 / ((1 - t^2)/2)) * 2 * (1 + x^2) *
              ((1 + y^2) * Real.exp (-((1 - t^2)/4) * y^2)) := by ring
    exact h_bound_int.mono' h_meas (Filter.Eventually.of_forall h_pt_bound)
  -- Fundamental theorem of calculus on (-∞, b]
  simp_rw [h_pde]
  have h_ftc := MeasureTheory.integral_Iic_of_hasDerivAt_of_tendsto'
    (fun y' hy' => by simp only [g] at h_g_deriv; exact h_g_deriv y' hy') h_g'_int h_g_decay
  simp only [sub_zero, g] at h_ftc
  convert h_ftc using 1
  exact (h_deriv_x b).symm

end Gaussian
