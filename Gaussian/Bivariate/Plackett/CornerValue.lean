import Gaussian.Bivariate.Plackett.FTC
import Gaussian.Bivariate.Density.Schwarz
import Gaussian.Bivariate.Density.DerivativeBounds
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# The integral of the cross partial is the corner value

For `|ρ| < 1`, the double integral of the mixed partial derivative `∂²f/∂x∂y` of the bivariate
Gaussian density over `(-∞, a] × (-∞, b]` equals `f(a, b)`. This is a step in the proof of
Plackett's formula. -/

/-- For `|ρ| < 1`,
`∫ x in Iic a, ∫ y in Iic b, ∂/∂x (∂f/∂y)(x, y) = f(a, b)` with `f = bivariateGaussianPDF ρ`.

The inner integral is computed by the fundamental theorem of calculus on `(-∞, b]`
(`integral_Iic_of_hasDerivAt_of_tendsto'`) applied to `y ↦ ∂f/∂x(x, y)`, whose `y`-derivative is
the mixed partial by `bivariateGaussianPDF_schwarz`; this gives `∂f/∂x(x, b)`, and
`bivariateGaussianPDF_ftc_x` integrates that in `x`. -/
lemma crossPartial_integral_eq_corner (ρ a b : ℝ) (hρ : |ρ| < 1) :
      ∫ x in Set.Iic a, ∫ y in Set.Iic b,
        deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x =
      bivariateGaussianPDF ρ a b := by
  have h_inner : ∀ x, ∫ y in Set.Iic b,
      deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x =
      deriv (fun u => bivariateGaussianPDF ρ u b) x := by
    intro x
    have h_ftc_y : ∀ u, ∫ y in Set.Iic b, deriv (fun v => bivariateGaussianPDF ρ u v) y =
        bivariateGaussianPDF ρ u b := fun u => bivariateGaussianPDF_ftc_y ρ u b hρ

    have h_deriv_x_formula : ∀ y', deriv (fun u => bivariateGaussianPDF ρ u y') x =
        bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) :=
      fun y' => bivariateGaussianPDF_deriv_x_eq ρ x y' hρ

    let g := fun y' => deriv (fun u => bivariateGaussianPDF ρ u y') x

    have h_g_tendsto : Filter.Tendsto g Filter.atBot (nhds 0) := by
      simp only [g]
      simp_rw [h_deriv_x_formula]
      have h_rewrite : ∀ y', bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) =
          (bivariateGaussianPDF ρ x y' * (ρ * y' - x)) * (1 - ρ^2)⁻¹ := fun y' => by ring
      simp_rw [h_rewrite]
      rw [show (0 : ℝ) = 0 * (1 - ρ^2)⁻¹ by ring]
      exact (tendsto_pdf_mul_linear_atBot ρ x hρ).mul_const _

    have h_g_deriv : ∀ y' ∈ Set.Iic b, HasDerivAt g
        (deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y') x) y' := by
      intro y' _
      simp only [g]
      have h_diff_in_y : DifferentiableAt ℝ (fun y'' => deriv (fun u => bivariateGaussianPDF ρ u y'') x) y' := by
        simp_rw [h_deriv_x_formula]
        apply DifferentiableAt.div_const
        apply DifferentiableAt.mul
        · exact bivariateGaussianPDF_differentiable_y ρ x y'
        · apply DifferentiableAt.sub
          · exact (differentiable_const ρ).differentiableAt.mul differentiableAt_id
          · exact differentiableAt_const x
      have h_schwarz := bivariateGaussianPDF_schwarz ρ x y' hρ
      rw [← h_schwarz]
      exact h_diff_in_y.hasDerivAt

    have h_integrable : IntegrableOn
        (fun y' => deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y') x)
        (Set.Iic b) := by
      have hσsq_pos' : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
      have hc_half : 0 < 1 / (2 * (1 - ρ^2)) := by
        apply div_pos one_pos
        apply mul_pos (by norm_num : (0:ℝ) < 2) hσsq_pos'

      have h_full_integrable : Integrable
          (fun y' => deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y') x) := by
        have h1 : Integrable (fun y' : ℝ => Real.exp (-(1/(2*(1-ρ^2))) * y'^2)) :=
          integrable_exp_neg_mul_sq hc_half
        have h2 : Integrable (fun y' : ℝ => y'^2 * Real.exp (-(1/(2*(1-ρ^2))) * y'^2)) := by
          have := integrable_rpow_mul_exp_neg_mul_sq hc_half (by norm_num : (-1:ℝ) < 2)
          convert this using 2 with y'
          simp only [Real.rpow_two]

        have h_bound_integrable : Integrable
            (fun y' : ℝ => (1 + y'^2) * Real.exp (-(1/(2*(1-ρ^2))) * y'^2)) := by
          have h_add := h1.add h2
          exact MeasureTheory.Integrable.congr h_add
            (Filter.Eventually.of_forall (fun y' => by
              simp [Pi.add_apply, add_mul, one_mul]))

        have h_slower_integrable : Integrable
            (fun y' : ℝ => (1 + y'^2) * Real.exp (-(1/2) * y'^2)) := by
          have hb : (0:ℝ) < 1/2 := by linarith
          have h_exp := integrable_exp_neg_mul_sq hb
          have h_sq : Integrable (fun y' => y'^2 * Real.exp (-(1/2) * y'^2)) := by
            have := integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1:ℝ) < 2)
            simp only [Real.rpow_two] at this
            exact this
          have h_add' := h_exp.add h_sq
          exact MeasureTheory.Integrable.congr h_add'
            (Filter.Eventually.of_forall (fun y' => by
              simp [Pi.add_apply, add_mul, one_mul]))

        have h_eq_formula : ∀ y',
            deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y') x =
            deriv (fun u => bivariateGaussianPDF ρ u y' * (ρ * u - y') / (1 - ρ^2)) x := by
          intro y'
          congr 1
          ext u
          exact bivariateGaussianPDF_deriv_y_eq ρ u y' hρ

        have h_aemeas : AEStronglyMeasurable
            (fun y' => deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y') x)
            volume := by
          have h_cont_pdf : Continuous (fun y' => bivariateGaussianPDF ρ x y') :=
            bivariateGaussianPDF_continuous_y ρ x
          have h_cont_deriv_x : Continuous (fun y' => deriv (fun u => bivariateGaussianPDF ρ u y') x) := by
            have h_formula : ∀ y', deriv (fun u => bivariateGaussianPDF ρ u y') x =
                bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) := fun y' =>
              bivariateGaussianPDF_deriv_x_eq ρ x y' hρ
            simp_rw [h_formula]
            apply Continuous.div_const
            apply Continuous.mul h_cont_pdf
            exact continuous_const.mul continuous_id |>.sub continuous_const
          have h_explicit : ∀ y', deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y') x =
              (deriv (fun u => bivariateGaussianPDF ρ u y') x * (ρ * x - y') +
                bivariateGaussianPDF ρ x y' * ρ) / (1 - ρ^2) := by
            intro y'
            rw [h_eq_formula y']
            rw [deriv_div_const]
            congr 1
            have hf_diff : DifferentiableAt ℝ (fun u => bivariateGaussianPDF ρ u y') x :=
              (bivariateGaussianPDF_differentiable_x ρ y').differentiableAt
            have hlin_diff : DifferentiableAt ℝ (fun u => ρ * u - y') x := by
              apply DifferentiableAt.sub
              · exact (differentiable_const ρ).mul differentiable_id |>.differentiableAt
              · exact differentiableAt_const y'
            have hderiv_lin : deriv (fun u => ρ * u - y') x = ρ := by
              have h1 : deriv (fun u : ℝ => ρ * u) x = ρ := by
                rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
              have h2 : deriv (fun _ : ℝ => y') x = 0 := deriv_const x y'
              have hdiff1 : DifferentiableAt ℝ (fun u : ℝ => ρ * u) x :=
                (differentiable_const ρ).mul differentiable_id |>.differentiableAt
              have hdiff2 : DifferentiableAt ℝ (fun _ : ℝ => y') x := differentiableAt_const y'
              have h_eq_sub : (fun u => ρ * u - y') = (fun u => ρ * u) - (fun _ => y') := by
                ext u; simp only [Pi.sub_apply]
              rw [h_eq_sub, deriv_sub hdiff1 hdiff2, h1, h2, sub_zero]
            have key := deriv_mul hf_diff hlin_diff
            change deriv ((fun u => bivariateGaussianPDF ρ u y') * (fun u => ρ * u - y')) x =
              deriv (fun u => bivariateGaussianPDF ρ u y') x * (ρ * x - y') +
                bivariateGaussianPDF ρ x y' * ρ
            rw [key, hderiv_lin]
          simp_rw [h_explicit]
          apply Continuous.aestronglyMeasurable
          apply Continuous.div_const
          apply Continuous.add
          · apply Continuous.mul h_cont_deriv_x
            exact continuous_const.sub continuous_id
          · exact h_cont_pdf.mul continuous_const

        let C_x : ℝ := (2 * Real.pi)⁻¹ * (1 - ρ^2)⁻¹ * (1 - ρ^2)⁻¹ * (1 - ρ^2)⁻¹ * (3 + 3 * x^2)
        have hC_pos : 0 < C_x := by
          simp only [C_x]
          apply mul_pos; apply mul_pos; apply mul_pos; apply mul_pos
          · exact inv_pos_of_pos (by positivity)
          · exact inv_pos_of_pos hσsq_pos'
          · exact inv_pos_of_pos hσsq_pos'
          · exact inv_pos_of_pos hσsq_pos'
          · nlinarith [sq_nonneg x]
        have h_scaled := h_slower_integrable.const_mul C_x
        apply h_scaled.mono' h_aemeas
        apply Filter.Eventually.of_forall
        intro y'
        rw [h_eq_formula y']

        have hf_diff : DifferentiableAt ℝ (fun u => bivariateGaussianPDF ρ u y') x :=
          (bivariateGaussianPDF_differentiable_x ρ y').differentiableAt
        have hlin_diff : DifferentiableAt ℝ (fun u => ρ * u - y') x := by
          apply DifferentiableAt.sub
          · exact (differentiable_const ρ).mul differentiable_id |>.differentiableAt
          · exact differentiableAt_const y'
        have hprod_deriv : deriv (fun u => bivariateGaussianPDF ρ u y' * (ρ * u - y') / (1 - ρ^2)) x =
            (deriv (fun u => bivariateGaussianPDF ρ u y') x * (ρ * x - y') +
              bivariateGaussianPDF ρ x y' * ρ) / (1 - ρ^2) := by
          rw [deriv_div_const]
          have hderiv_lin : deriv (fun u => ρ * u - y') x = ρ := by
            have h1 : deriv (fun u : ℝ => ρ * u) x = ρ := by
              rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
            have h2 : deriv (fun _ : ℝ => y') x = 0 := deriv_const x y'
            have hdiff1 : DifferentiableAt ℝ (fun u : ℝ => ρ * u) x :=
              (differentiable_const ρ).mul differentiable_id |>.differentiableAt
            have hdiff2 : DifferentiableAt ℝ (fun _ : ℝ => y') x := differentiableAt_const y'
            have h_eq_sub : (fun u => ρ * u - y') = (fun u => ρ * u) - (fun _ => y') := by
              ext u; simp only [Pi.sub_apply]
            rw [h_eq_sub, deriv_sub hdiff1 hdiff2, h1, h2, sub_zero]
          have hderiv_prod : deriv (fun u => bivariateGaussianPDF ρ u y' * (ρ * u - y')) x =
              deriv (fun u => bivariateGaussianPDF ρ u y') x * (ρ * x - y') +
              bivariateGaussianPDF ρ x y' * ρ := by
            have key := deriv_mul hf_diff hlin_diff
            change deriv ((fun u => bivariateGaussianPDF ρ u y') * (fun u => ρ * u - y')) x =
              deriv (fun u => bivariateGaussianPDF ρ u y') x * (ρ * x - y') +
                bivariateGaussianPDF ρ x y' * ρ
            rw [key, hderiv_lin]
          congr 1
        rw [hprod_deriv]

        rw [Real.norm_eq_abs, abs_div]
        have hσsq_abs : |1 - ρ^2| = 1 - ρ^2 := abs_of_pos hσsq_pos'
        rw [hσsq_abs]

        have hderiv_x_eq : deriv (fun u => bivariateGaussianPDF ρ u y') x =
            bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) :=
          bivariateGaussianPDF_deriv_x_eq ρ x y' hρ
        rw [hderiv_x_eq]

        have hσsq_pos'' : 0 < 1 - ρ^2 := hσsq_pos'
        have hρ_bound : |ρ| ≤ 1 := le_of_lt hρ

        have hf_bound : bivariateGaussianPDF ρ x y' ≤
            (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-(1/2) * y'^2) := by
          unfold bivariateGaussianPDF
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp_of_le
          have hquad_bound : x^2 - 2*ρ*x*y' + y'^2 ≥ (1 - ρ^2) * y'^2 := by
            have heq : x^2 - 2*ρ*x*y' + y'^2 = (x - ρ*y')^2 + (1 - ρ^2)*y'^2 := by ring
            rw [heq]; linarith [sq_nonneg (x - ρ*y')]
          have hdenom_pos : 0 < 2 * (1 - ρ^2) := by linarith
          have h_key : 2 * (x^2 - 2*ρ*x*y' + y'^2) ≥ y'^2 * (2 * (1 - ρ^2)) := by
            calc 2 * (x^2 - 2*ρ*x*y' + y'^2) ≥ 2 * ((1 - ρ^2) * y'^2) := by linarith [hquad_bound]
              _ = y'^2 * (2 * (1 - ρ^2)) := by ring
          have h_div_bound : (x^2 - 2*ρ*x*y' + y'^2) / (2 * (1 - ρ^2)) ≥ y'^2 / 2 := by
            rw [ge_iff_le, div_le_div_iff₀ (by linarith : (0:ℝ) < 2) hdenom_pos]
            calc y'^2 * (2 * (1 - ρ^2)) = 2 * ((1 - ρ^2) * y'^2) := by ring
              _ ≤ 2 * (x^2 - 2*ρ*x*y' + y'^2) := by linarith [hquad_bound]
              _ = (x^2 - 2*ρ*x*y' + y'^2) * 2 := by ring
          have h1 : (1/2) * y'^2 ≤ (x^2 - 2*ρ*x*y' + y'^2) / (2 * (1 - ρ^2)) := by
            calc (1/2) * y'^2 = y'^2 / 2 := by ring
              _ ≤ (x^2 - 2*ρ*x*y' + y'^2) / (2 * (1 - ρ^2)) := h_div_bound
          rw [neg_div]
          linarith [h1]

        have h_abs_bound : |bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) * (ρ * x - y') +
            bivariateGaussianPDF ρ x y' * ρ| / (1 - ρ^2) ≤
            bivariateGaussianPDF ρ x y' * ((|ρ * y' - x| * |ρ * x - y'|) / (1 - ρ^2) + |ρ|) / (1 - ρ^2) := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_pos'')
          calc |bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) * (ρ * x - y') +
                  bivariateGaussianPDF ρ x y' * ρ|
              ≤ |bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) * (ρ * x - y')| +
                  |bivariateGaussianPDF ρ x y' * ρ| := abs_add_le _ _
            _ = bivariateGaussianPDF ρ x y' * |ρ * y' - x| / (1 - ρ^2) * |ρ * x - y'| +
                  bivariateGaussianPDF ρ x y' * |ρ| := by
                have hf := bivariateGaussianPDF_nonneg ρ x y'
                simp only [abs_mul, abs_div, abs_of_nonneg hf, abs_of_pos hσsq_pos'']
            _ = bivariateGaussianPDF ρ x y' * ((|ρ * y' - x| * |ρ * x - y'|) / (1 - ρ^2) + |ρ|) := by
                field_simp

        have h_lin1 : |ρ * y' - x| ≤ |y'| + |x| := abs_rho_mul_sub_le ρ y' x hρ_bound
        have h_lin2 : |ρ * x - y'| ≤ |x| + |y'| := abs_rho_mul_sub_le ρ x y' hρ_bound
        have h_quad_bound : |ρ * y' - x| * |ρ * x - y'| ≤ (|y'| + |x|)^2 :=
          abs_rho_factor_product_le ρ y' x hρ_bound

        have h_poly_bound : (|ρ * y' - x| * |ρ * x - y'|) / (1 - ρ^2) + |ρ| ≤
            ((|y'| + |x|)^2 / (1 - ρ^2) + 1) := by
          apply add_le_add
          · exact div_le_div_of_nonneg_right h_quad_bound (le_of_lt hσsq_pos'')
          · exact hρ_bound

        calc |bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) * (ρ * x - y') +
                bivariateGaussianPDF ρ x y' * ρ| / (1 - ρ^2)
            ≤ bivariateGaussianPDF ρ x y' * ((|ρ * y' - x| * |ρ * x - y'|) / (1 - ρ^2) + |ρ|) / (1 - ρ^2) :=
              h_abs_bound
          _ ≤ bivariateGaussianPDF ρ x y' * ((|y'| + |x|)^2 / (1 - ρ^2) + 1) / (1 - ρ^2) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_pos'')
              apply mul_le_mul_of_nonneg_left h_poly_bound (bivariateGaussianPDF_nonneg ρ x y')
          _ ≤ (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-(1/2) * y'^2) *
                ((|y'| + |x|)^2 / (1 - ρ^2) + 1) / (1 - ρ^2) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_pos')
              apply mul_le_mul_of_nonneg_right hf_bound (by positivity)
          _ ≤ C_x * ((1 + y'^2) * Real.exp (-(1/2) * y'^2)) := by
              have h1 : (|y'| + |x|)^2 ≤ 2 * (y'^2 + x^2) := sq_abs_add_le_two_mul_sum_sq y' x
              have h_direct_bound : (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
                    ((|y'| + |x|)^2 / (1 - ρ^2) + 1) / (1 - ρ^2) ≤
                    C_x * (1 + y'^2) := by
                have hσ_le_1 : Real.sqrt (1 - ρ^2) ≤ 1 :=
                  Real.sqrt_le_one.mpr (one_sub_sq_le_one ρ)
                have hσsq_le_σ : 1 - ρ^2 ≤ Real.sqrt (1 - ρ^2) := sigma_sq_le_sigma ρ hρ
                have h_poly_bound : ((|y'| + |x|)^2 / (1 - ρ^2) + 1) ≤ 3 * (1 + x^2) * (1 + y'^2) / (1 - ρ^2) := by
                  have h_add : (|y'| + |x|)^2 + (1 - ρ^2) ≤ 3 * (1 + x^2) * (1 + y'^2) := by
                    calc (|y'| + |x|)^2 + (1 - ρ^2)
                        ≤ 2 * (y'^2 + x^2) + 1 := by nlinarith [h1, hσsq_pos']
                      _ ≤ 3 * (1 + x^2) * (1 + y'^2) := by
                          nlinarith [sq_nonneg y', sq_nonneg x, sq_nonneg (x*y')]
                  calc (|y'| + |x|)^2 / (1 - ρ^2) + 1
                      = ((|y'| + |x|)^2 + (1 - ρ^2)) / (1 - ρ^2) := by field_simp
                    _ ≤ 3 * (1 + x^2) * (1 + y'^2) / (1 - ρ^2) := by
                        apply div_le_div_of_nonneg_right h_add (le_of_lt hσsq_pos')
                calc (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
                      ((|y'| + |x|)^2 / (1 - ρ^2) + 1) / (1 - ρ^2)
                    ≤ (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
                      (3 * (1 + x^2) * (1 + y'^2) / (1 - ρ^2)) / (1 - ρ^2) := by
                      apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_pos')
                      apply mul_le_mul_of_nonneg_left h_poly_bound (by positivity)
                  _ ≤ (2 * Real.pi * (1 - ρ^2))⁻¹ *
                      (3 * (1 + x^2) * (1 + y'^2) / (1 - ρ^2)) / (1 - ρ^2) := by
                      apply div_le_div_of_nonneg_right _ (le_of_lt hσsq_pos')
                      apply mul_le_mul_of_nonneg_right _ (by positivity)
                      apply inv_anti₀ (by positivity)
                      apply mul_le_mul_of_nonneg_left hσsq_le_σ (by positivity)
                  _ = (2 * Real.pi)⁻¹ * (1 - ρ^2)⁻¹ * (1 - ρ^2)⁻¹ * (1 - ρ^2)⁻¹ *
                      (3 * (1 + x^2)) * (1 + y'^2) := by field_simp
                  _ = C_x * (1 + y'^2) := by simp only [C_x]; ring
              calc (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-(1/2) * y'^2) *
                    ((|y'| + |x|)^2 / (1 - ρ^2) + 1) / (1 - ρ^2)
                  = (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ *
                    ((|y'| + |x|)^2 / (1 - ρ^2) + 1) / (1 - ρ^2) * Real.exp (-(1/2) * y'^2) := by ring
                _ ≤ C_x * (1 + y'^2) * Real.exp (-(1/2) * y'^2) := by
                    apply mul_le_mul_of_nonneg_right h_direct_bound (Real.exp_nonneg _)
                _ = C_x * ((1 + y'^2) * Real.exp (-(1/2) * y'^2)) := by ring

      exact h_full_integrable.integrableOn

    have h_ftc := integral_Iic_of_hasDerivAt_of_tendsto' h_g_deriv h_integrable h_g_tendsto
    simp only [sub_zero, g] at h_ftc
    exact h_ftc

  simp_rw [h_inner]
  exact bivariateGaussianPDF_ftc_x ρ a b hρ

end Gaussian
