import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Plackett.PDE
import Gaussian.Bivariate.Density.DerivativeBounds
import Gaussian.Bivariate.Density.QuadraticForm
import Gaussian.Bivariate.Density.PDFProperties
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Differentiating the inner integral in the correlation parameter

For `0 < ρ < 1` this file proves that `t ↦ ∫ y ∈ Iic b, bivariateGaussianPDF t x y` is
differentiable at `ρ`, with derivative obtained by differentiating under the integral sign. The
proof applies `hasDerivAt_integral_of_dominated_loc_of_deriv_le`; on a ball around `ρ` the
`t`-derivative is dominated by `C (1 + y²) exp(-(c/2) y²)` (`bivariateGaussianPDF_deriv_rho_bound`).
-/

/-- For `0 < ρ < 1`, the inner integral `t ↦ ∫ y ∈ Iic b, bivariateGaussianPDF t x y` has
derivative `∫ y ∈ Iic b, ∂ₜ bivariateGaussianPDF t x y |_{t = ρ}` at `t = ρ`. -/
lemma innerIntegral_hasDerivAt_rho (ρ x b : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (fun t => ∫ y in Set.Iic b, bivariateGaussianPDF t x y)
      (∫ y in Set.Iic b, deriv (fun t => bivariateGaussianPDF t x y) ρ) ρ := by
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
  -- Choose ε so that the ball of radius ε around ρ lies inside (0, 1)
  let ε := min (ρ / 2) ((1 - ρ) / 2)
  have hε_pos : ε > 0 := by simp only [ε]; apply lt_min <;> linarith
  have hε_lt_bound : ε < 1 - |ρ| := by
    simp only [ε, abs_of_pos hρ]
    have h2 : min (ρ / 2) ((1 - ρ) / 2) ≤ (1 - ρ) / 2 := min_le_right _ _
    linarith
  have hε_bound : ∀ t ∈ Metric.ball ρ ε, |t| < 1 := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have h1 : min (ρ / 2) ((1 - ρ) / 2) ≤ ρ / 2 := min_le_left _ _
    have h2 : min (ρ / 2) ((1 - ρ) / 2) ≤ (1 - ρ) / 2 := min_le_right _ _
    have hlt1 : |t - ρ| < ρ / 2 := lt_of_lt_of_le ht h1
    have hlt2 : |t - ρ| < (1 - ρ) / 2 := lt_of_lt_of_le ht h2
    rw [abs_lt] at hlt1 hlt2 ⊢
    constructor <;> linarith [hlt1.1, hlt1.2, hlt2.1, hlt2.2]
  have h_pdf_smooth : ∀ t, |t| < 1 → ∀ x' y,
      DifferentiableAt ℝ (fun s => bivariateGaussianPDF s x' y) t := by
    intro t ht x' y
    exact differentiableAt_bivariateGaussianPDF_rho x' y ht
  have h_pde : ∀ x' y, deriv (fun t => bivariateGaussianPDF t x' y) ρ =
      deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x' :=
    fun x' y => bivariateGaussianPDF_pde ρ x' y hρ_abs
  -- On the ball, 1 - t² is bounded below by a positive constant c
  have h_sigma_lower : ∃ c > 0, ∀ t ∈ Metric.ball ρ ε, c ≤ 1 - t^2 := by
    use (1 - (|ρ| + ε)^2) / 2
    have h_sum_lt_1 : |ρ| + ε < 1 := by linarith [hε_lt_bound]
    have h_sum_nonneg : 0 ≤ |ρ| + ε := by positivity
    have h_sq_lt_1 : (|ρ| + ε)^2 < 1 := by
      have : |ρ| + ε < 1 := h_sum_lt_1
      nlinarith [sq_nonneg (|ρ| + ε), sq_nonneg (1 - (|ρ| + ε))]
    constructor
    · linarith
    · intro t ht
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have ht_abs : |t| ≤ |ρ| + ε := by
        calc |t| = |t - ρ + ρ| := by ring_nf
          _ ≤ |t - ρ| + |ρ| := abs_add_le _ _
          _ ≤ ε + |ρ| := by linarith [le_of_lt ht]
          _ = |ρ| + ε := by ring
      have ht_sq : t^2 ≤ (|ρ| + ε)^2 := by
        calc t^2 = |t|^2 := (sq_abs t).symm
          _ ≤ (|ρ| + ε)^2 := sq_le_sq' (by linarith [abs_nonneg t, h_sum_nonneg]) ht_abs
      linarith [ht_sq, h_sq_lt_1]
  obtain ⟨c, hc_pos, hc_bound⟩ := h_sigma_lower
  -- Differentiation under the integral sign, with dominating function
  -- C (1 + y²) exp(-(c/2) y²), where C = (2π√c)⁻¹ (1/c) (2 + 2x²)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun t y => deriv (fun s => bivariateGaussianPDF s x y) t)
      (bound := fun y => (2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) * (2 + 2 * x^2) * (1 + y^2) *
            Real.exp (-(c / 2) * y^2))
      (Metric.ball_mem_nhds ρ hε_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · -- Measurability of the integrands for t near ρ
    filter_upwards [Metric.ball_mem_nhds ρ hε_pos] with t ht
    exact (bivariateGaussianPDF_continuous_y t x).aestronglyMeasurable
  · -- Integrability of the integrand at ρ
      apply Integrable.integrableOn
      -- Completing the square in y: the density is C(x) exp(-(y - ρx)² / (2(1 - ρ²)))
      have hσsq_pos : 1 - ρ^2 > 0 := one_sub_sq_pos_of_abs_lt ρ hρ_abs
      have h_coeff_pos : 0 < (2 * (1 - ρ^2))⁻¹ := by positivity
      have h_base : Integrable (fun z : ℝ => Real.exp (-(2 * (1 - ρ^2))⁻¹ * z^2)) :=
        integrable_exp_neg_mul_sq h_coeff_pos
      have h_shifted : Integrable (fun y : ℝ => Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ * x)^2)) := by
        have := h_base.comp_sub_right (ρ * x)
        convert this using 2
      have h_factor : ∀ y, bivariateGaussianPDF ρ x y =
          (2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2) *
          Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ * x)^2) := by
        intro y
        unfold bivariateGaussianPDF
        rw [quadratic_completion_y]
        have h_exp_split : Real.exp (-((y - ρ*x)^2 + (1 - ρ^2)*x^2) / (2 * (1 - ρ^2))) =
            Real.exp (-x^2/2) * Real.exp (-(2 * (1 - ρ^2))⁻¹ * (y - ρ*x)^2) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
        rw [h_exp_split]; ring
      exact (h_shifted.const_mul
        ((2 * Real.pi * Real.sqrt (1 - ρ^2))⁻¹ * Real.exp (-x^2/2))).congr
        (Filter.Eventually.of_forall fun y => (h_factor y).symm)
  · -- Measurability of the derivative at ρ, which is continuous in y
    apply Measurable.aestronglyMeasurable
    apply Continuous.measurable
    have hσsq_pos : 1 - ρ^2 > 0 := one_sub_sq_pos_of_abs_lt ρ hρ_abs
    have hσsq_ne : (1 : ℝ) - ρ^2 ≠ 0 := ne_of_gt hσsq_pos
    have h_pdf_cont : Continuous (fun y => bivariateGaussianPDF ρ x y) :=
      bivariateGaussianPDF_continuous_y ρ x
    have h_poly_cont : Continuous (fun y => ρ / (1 - ρ^2) + (x - ρ * y) * (y - ρ * x) / (1 - ρ^2)^2) := by
      apply Continuous.add
      · exact continuous_const
      · apply Continuous.div_const
        apply Continuous.mul
        · exact continuous_const.sub (continuous_const.mul continuous_id)
        · exact continuous_id.sub continuous_const
    -- By `bivariateGaussianPDF_pde`, ∂_ρ φ = ∂_x ∂_y φ
    have h_pde_at : ∀ y', deriv (fun t => bivariateGaussianPDF t x y') ρ =
        deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y') x :=
      fun y' => h_pde x y'
    suffices h_cross_cont : Continuous (fun y' => deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y') x) by
      exact h_cross_cont.congr (fun y' => (h_pde_at y').symm)
    -- ∂_y φ(ρ, u, y') = φ(ρ, u, y') (ρu - y') / (1 - ρ²)
    have h_inner_formula : ∀ y' u, deriv (fun v => bivariateGaussianPDF ρ u v) y' =
        bivariateGaussianPDF ρ u y' * (ρ * u - y') / (1 - ρ^2) :=
      fun y' u => bivariateGaussianPDF_deriv_y_eq ρ u y' hρ_abs
    have h_cross_eq : ∀ y', deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y') x =
        deriv (fun u => bivariateGaussianPDF ρ u y' * (ρ * u - y') / (1 - ρ^2)) x := by
      intro y'; congr 1; ext u; exact h_inner_formula y' u
    suffices h_simpler : Continuous (fun y' => deriv (fun u => bivariateGaussianPDF ρ u y' * (ρ * u - y') / (1 - ρ^2)) x) by
      exact h_simpler.congr (fun y' => (h_cross_eq y').symm)
    have h_deriv_div : ∀ y', deriv (fun u => bivariateGaussianPDF ρ u y' * (ρ * u - y') / (1 - ρ^2)) x =
        deriv (fun u => bivariateGaussianPDF ρ u y' * (ρ * u - y')) x / (1 - ρ^2) := by
      intro y'
      exact deriv_div_const (1 - ρ^2)
    suffices h_prod_cont : Continuous (fun y' => deriv (fun u => bivariateGaussianPDF ρ u y' * (ρ * u - y')) x) by
      exact (h_prod_cont.div_const (1 - ρ^2)).congr (fun y' => (h_deriv_div y').symm)
    have h_f_diff : ∀ y', DifferentiableAt ℝ (fun u => bivariateGaussianPDF ρ u y') x :=
      fun y' => bivariateGaussianPDF_differentiable_x ρ y' x
    have h_g_diff : ∀ y', DifferentiableAt ℝ (fun u => ρ * u - y') x :=
      fun y' => (differentiableAt_const ρ).mul differentiableAt_id |>.sub (differentiableAt_const y')
    have h_lin_deriv : ∀ y', deriv (fun u => ρ * u - y') x = ρ := by
      intro y'
      have h1 : deriv (fun u => ρ * u) x = ρ := by
        rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
      have h2 : deriv (fun _ : ℝ => y') x = 0 := deriv_const x y'
      calc deriv (fun u => ρ * u - y') x
          = deriv (fun u => ρ * u) x - deriv (fun _ => y') x := by
              apply deriv_sub
              · exact differentiableAt_id.const_mul ρ
              · exact differentiableAt_const y'
        _ = ρ - 0 := by rw [h1, h2]
        _ = ρ := sub_zero ρ
    -- Product rule in u
    have h_deriv_eq : ∀ y', deriv (fun u => bivariateGaussianPDF ρ u y' * (ρ * u - y')) x =
        deriv (fun u => bivariateGaussianPDF ρ u y') x * (ρ * x - y') +
        bivariateGaussianPDF ρ x y' * deriv (fun u => ρ * u - y') x := by
      intro y'
      have hf := (h_f_diff y').hasDerivAt
      have hg := (h_g_diff y').hasDerivAt
      exact (hf.mul hg).deriv
    suffices h_sum_cont : Continuous (fun y' => deriv (fun u => bivariateGaussianPDF ρ u y') x * (ρ * x - y') +
        bivariateGaussianPDF ρ x y' * ρ) by
      exact h_sum_cont.congr (fun y' => by rw [h_deriv_eq y', h_lin_deriv y'])
    have h_f_cont : Continuous (fun y' => bivariateGaussianPDF ρ x y') := bivariateGaussianPDF_continuous_y ρ x
    have h_df_cont : Continuous (fun y' => deriv (fun u => bivariateGaussianPDF ρ u y') x) := by
      -- ∂_x φ = φ (ρy' - x) / (1 - ρ²)
      have h_df_eq : ∀ y', deriv (fun u => bivariateGaussianPDF ρ u y') x =
          bivariateGaussianPDF ρ x y' * (ρ * y' - x) / (1 - ρ^2) :=
        fun y' => bivariateGaussianPDF_deriv_x_eq ρ x y' hρ_abs
      exact (h_f_cont.mul (continuous_const.mul continuous_id |>.sub continuous_const) |>.div_const _).congr
        (fun y' => (h_df_eq y').symm)
    apply Continuous.add
    · exact h_df_cont.mul (continuous_const.sub continuous_id)
    · exact h_f_cont.mul continuous_const
  · -- Uniform bound on the t-derivative over the ball
    filter_upwards with y
    intro t ht
    have ht_abs := hε_bound t ht
    have hσsq_pos : 1 - t^2 > 0 := by
      rw [abs_lt] at ht_abs; nlinarith [sq_nonneg t]
    have hc_le_σsq : c ≤ 1 - t^2 := hc_bound t ht
    calc ‖deriv (fun s => bivariateGaussianPDF s x y) t‖
        ≤ (2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) * (2 + 2 * x^2 + 2 * y^2) *
          Real.exp (-(c / 2) * y^2) :=
          bivariateGaussianPDF_deriv_rho_bound t x y c ht_abs hc_pos hc_le_σsq
      _ ≤ (2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) * (2 + 2 * x^2) * (1 + y^2) *
          Real.exp (-(c / 2) * y^2) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          -- 2 + 2x² + 2y² ≤ (2 + 2x²)(1 + y²)
          have h_coeff_nonneg : 0 ≤ (2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) := by positivity
          have h_poly : 2 + 2 * x^2 + 2 * y^2 ≤ (2 + 2 * x^2) * (1 + y^2) := by
            have : (2 + 2 * x^2) * (1 + y^2) = 2 + 2*y^2 + 2*x^2 + 2*x^2*y^2 := by ring
            nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x*y)]
          calc (2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) * (2 + 2 * x^2 + 2 * y^2)
              ≤ (2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) * ((2 + 2 * x^2) * (1 + y^2)) := by
                apply mul_le_mul_of_nonneg_left h_poly h_coeff_nonneg
            _ = (2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) * (2 + 2 * x^2) * (1 + y^2) := by ring
  · -- Integrability of the dominating function
    have hc2_pos : c / 2 > 0 := by linarith
    -- y² exp(-(c/2) y²) is integrable
    have h_poly_int := integrable_rpow_mul_exp_neg_mul_sq hc2_pos (by norm_num : (-1 : ℝ) < 2)
    -- exp(-(c/2) y²) is integrable
    have h_exp_int := integrable_exp_neg_mul_sq hc2_pos
    simp only [Real.rpow_two] at h_poly_int
    have h_sum : Integrable (fun y => (1 + y^2) * Real.exp (-(c/2) * y^2)) := by
      have h1 : Integrable (fun y => Real.exp (-(c/2) * y^2)) := h_exp_int
      have h2 : Integrable (fun y => y^2 * Real.exp (-(c/2) * y^2)) := h_poly_int
      have h_eq : (fun y => (1 + y^2) * Real.exp (-(c/2) * y^2)) =
          (fun y => Real.exp (-(c/2) * y^2) + y^2 * Real.exp (-(c/2) * y^2)) := by
        ext y
        have : -(c/2) * y^2 = -(c/2) * y^2 := rfl
        ring
      rw [h_eq]
      exact h1.add h2
    have h_const_mul := h_sum.const_mul ((2 * Real.pi * Real.sqrt c)⁻¹ * (1 / c) * (2 + 2 * x^2))
    simpa [MeasureTheory.IntegrableOn, mul_assoc] using h_const_mul.integrableOn (s := Set.Iic b)
  · -- Differentiability in t at every point of the ball
    filter_upwards with y
    intro t ht
    exact (h_pdf_smooth t (hε_bound t ht) x y).hasDerivAt

end Gaussian
