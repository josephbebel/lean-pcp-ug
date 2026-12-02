import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.DifferentiabilityRho
import Gaussian.Bivariate.Plackett.PDE
import Gaussian.Bivariate.Plackett.MixedPartialHelpers
import Gaussian.Bivariate.Plackett.XDerivIntegral
import Gaussian.Bivariate.Plackett.MixedPartialBound
import Gaussian.Bivariate.Plackett.OuterIntegralHelpers
import Gaussian.Bivariate.Plackett.InnerIntegralDeriv
import Gaussian.Bivariate.Density.XDerivativeBounds
import Gaussian.Bivariate.Density.PDFProperties
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Differentiating the outer integral in the correlation parameter

For `0 < ρ < 1`, `t ↦ ∫ x in Iic a, ∫ y in Iic b, f_t(x, y)` is differentiable at `ρ`, with the
derivative computed under both integrals (`outerIntegral_hasDerivAt_rho`). Together with the
inner-integral version `innerIntegral_hasDerivAt_rho`, this is the differentiation step in the
proof of Plackett's formula `∂/∂ρ P[X ≤ a, Y ≤ b] = f_ρ(a, b)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

set_option maxHeartbeats 1900000
/-- Leibniz rule for the outer integral: for `0 < ρ < 1`, the map
`t ↦ ∫ x ∈ Iic a, ∫ y ∈ Iic b, f t x y` (with `f = bivariateGaussianPDF`) has derivative
`∫ x ∈ Iic a, ∫ y ∈ Iic b, ∂ₜ f t x y |_{t = ρ}` at `ρ`.

Proof outline:
* `epsilon_choice_bounds` gives `ε > 0` with `ε ≤ ρ/2`, `ε ≤ (1-ρ)/2` and `ε ≤ (1-ρ²)/4`, so
  every `t` in the ball of radius `ε` around `ρ` satisfies `0 < t < 1` and
  `1 - t² ≥ (1 - ρ²)/2` (`variance_lower_bound_in_ball`).
* Let `F t x := ∫ y ≤ b, f t x y`. The inner Leibniz rule (`innerIntegral_hasDerivAt_rho`) gives
  `d/dt F t x = ∫ y ≤ b, ∂ₜ f t x y`.
* Apply `hasDerivAt_integral_of_dominated_loc_of_deriv_le` to `∫ x ≤ a, F t x`. For the domination,
  the identity `∂ₜ f = ∂ₓ∂ᵧ f` (`bivariateGaussianPDF_pde`) and the fundamental theorem of calculus
  in `y` give `∫ y ≤ b, ∂ₜ f(t,x,y) dy = ∂ₓ f(t,x,b)` (`crossPartial_integral_eq_deriv_x`), and
  `deriv_x_bivariateGaussianPDF_norm_bound` bounds this by
  `(1-ρ²)⁻¹ (10 + 10(|b|+1)²) (1 + x²) exp(-x²/32)` for all `t` in the ball.

The constants in the dominating function are far from optimal; any integrable bound uniform in
`t` would do. -/
lemma outerIntegral_hasDerivAt_rho (ρ a b : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    HasDerivAt (fun t => ∫ x in Set.Iic a, ∫ y in Set.Iic b, bivariateGaussianPDF t x y)
      (∫ x in Set.Iic a, ∫ y in Set.Iic b, deriv (fun t => bivariateGaussianPDF t x y) ρ) ρ := by
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ1⟩
  have h_pde : ∀ x y, deriv (fun t => bivariateGaussianPDF t x y) ρ =
      deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x :=
    fun x y => bivariateGaussianPDF_pde ρ x y hρ_abs
  -- Choose ε with ε ≤ ρ/2 (so t > 0 on the ball), ε ≤ (1-ρ)/2 and ε ≤ (1-ρ²)/4
  obtain ⟨ε, hε_pos, hε_le_half, hε_le_half_minus, hε_small, hε_lt, hε_bound⟩ :=
    epsilon_choice_bounds ρ hρ hρ1
  have h_pdf_smooth : ∀ t, |t| < 1 → ∀ x y,
      DifferentiableAt ℝ (fun s => bivariateGaussianPDF s x y) t :=
    fun t ht x y => bivariateGaussianPDF_differentiableAt_rho t x y ht
  have h_inner_deriv : ∀ x, HasDerivAt (fun t => ∫ y in Set.Iic b, bivariateGaussianPDF t x y)
      (∫ y in Set.Iic b, deriv (fun t => bivariateGaussianPDF t x y) ρ) ρ :=
    fun x => innerIntegral_hasDerivAt_rho ρ x b hρ hρ1
  have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ_abs
  let F : ℝ → ℝ → ℝ := fun t x' => ∫ y in Set.Iic b, bivariateGaussianPDF t x' y
  let F' : ℝ → ℝ → ℝ := fun t x' => ∫ y in Set.Iic b, deriv (fun s => bivariateGaussianPDF s x' y) t
  -- Dominating function `boundCoeff (1 + x²) exp(-x²/32)` for the x-integrand; see
  -- `deriv_x_bivariateGaussianPDF_norm_bound`
  let boundCoeff : ℝ := (1 - ρ^2)⁻¹ * (10 + 10 * (|b| + 1)^2)
  let bound : ℝ → ℝ := fun x' => boundCoeff * (1 + x'^2) * Real.exp (-x'^2 / 32)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := bound) (μ := MeasureTheory.volume.restrict (Set.Iic a)) (Metric.ball_mem_nhds ρ hε_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · -- Measurability of F t for t near ρ
    filter_upwards [Metric.ball_mem_nhds ρ hε_pos] with t ht
    exact (innerIntegral_continuous_x t b (hε_bound t ht)).aestronglyMeasurable
  · -- Integrability of F ρ, bounded by `innerIntegral_le_exp_neg_sq`
    apply Integrable.integrableOn
    have h_quarter_pos : (0 : ℝ) < 1/4 := by norm_num
    have h_gauss_int : Integrable (fun x => Real.exp (-(1/4) * x^2)) :=
      integrable_exp_neg_mul_sq h_quarter_pos
    apply Integrable.mono' h_gauss_int
    · exact (innerIntegral_continuous_x ρ b hρ_abs).aestronglyMeasurable
    · filter_upwards with x
      have h_inner_nonneg : 0 ≤ ∫ y in Set.Iic b, bivariateGaussianPDF ρ x y := by
        apply setIntegral_nonneg measurableSet_Iic
        intro y _; exact le_of_lt (bivariateGaussianPDF_pos ρ x y hρ_abs)
      rw [Real.norm_of_nonneg h_inner_nonneg]
      exact innerIntegral_le_exp_neg_sq ρ x b hρ_abs
  · -- Measurability of F' ρ: it is continuous, by dominated convergence with
    -- `crossPartial_norm_bound`
    apply Continuous.aestronglyMeasurable
    apply continuous_of_dominated
      (F := fun x y => deriv (fun s => bivariateGaussianPDF s x y) ρ)
      (bound := fun y => (2 * Real.pi * (1 - ρ^2)^(3/2 : ℝ))⁻¹ * (2 + 2*y^2) * Real.exp (-y^2 / 4))
    · intro x
      have h_eq : (fun y => deriv (fun s => bivariateGaussianPDF s x y) ρ) =
          (fun y => deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x) := by
        ext y; exact h_pde x y
      rw [h_eq]
      exact (crossPartial_continuous_y ρ x hρ_abs).aestronglyMeasurable
    · intro x; filter_upwards with y
      rw [h_pde x y]
      exact crossPartial_norm_bound ρ x y hρ_abs
    · have h_quarter_pos : (0 : ℝ) < 1/4 := by norm_num
      have h_exp_int := integrable_exp_neg_mul_sq h_quarter_pos
      have h_poly_int := integrable_rpow_mul_exp_neg_mul_sq h_quarter_pos (by norm_num : (-1 : ℝ) < 2)
      simp only [Real.rpow_two] at h_poly_int
      have h_sum : Integrable (fun y => (2 + 2*y^2) * Real.exp (-(1/4) * y^2)) := by
        have h_eq : (fun y => (2 + 2*y^2) * Real.exp (-(1/4) * y^2)) =
            (fun y => 2 * Real.exp (-(1/4) * y^2) + 2 * (y^2 * Real.exp (-(1/4) * y^2))) := by ext y; ring
        rw [h_eq]
        exact (h_exp_int.const_mul 2).add (h_poly_int.const_mul 2)
      have h_bound_full : Integrable (fun y => (2 * Real.pi * (1 - ρ^2)^(3/2 : ℝ))⁻¹ *
          (2 + 2*y^2) * Real.exp (-y^2 / 4)) := by
        have h_eq : (fun y => (2 * Real.pi * (1 - ρ^2)^(3/2 : ℝ))⁻¹ * (2 + 2*y^2) * Real.exp (-y^2 / 4)) =
            (fun y => (2 * Real.pi * (1 - ρ^2)^(3/2 : ℝ))⁻¹ * ((2 + 2*y^2) * Real.exp (-(1/4) * y^2))) := by
          ext y
          have h_exp : Real.exp (-y^2 / 4) = Real.exp (-(1/4) * y^2) := by
            congr 1
            ring
          rw [h_exp]
          ring
        rw [h_eq]
        exact h_sum.const_mul _
      exact h_bound_full.integrableOn
    · filter_upwards with y
      have h_eq : (fun x' => deriv (fun s => bivariateGaussianPDF s x' y) ρ) =
          (fun x' => deriv (fun u => deriv (fun v => bivariateGaussianPDF ρ u v) y) x') := by
        ext x'; exact h_pde x' y
      rw [h_eq]
      exact crossPartial_continuous_x ρ y hρ_abs
  · -- Uniform bound on F' t x for t in the ball
    filter_upwards with x
    intro t ht
    have ht_abs : |t| < 1 := hε_bound t ht
    have ht_pos : 0 < t := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      linarith [ht.1, hε_le_half]
    have ht_lt1 : t < 1 := by rw [abs_lt] at ht_abs; exact ht_abs.2
    have hσsq_t : 0 < 1 - t^2 := one_sub_sq_pos_of_abs_lt t ht_abs
    -- By `bivariateGaussianPDF_pde` and the fundamental theorem of calculus in y,
    -- F' t x = ∂ₓ f(t, x, b)
    have h_ftc := crossPartial_integral_eq_deriv_x t x b ht_abs
    calc ‖F' t x‖
        = ‖∫ y in Set.Iic b, deriv (fun s => bivariateGaussianPDF s x y) t‖ := rfl
      _ = ‖deriv (fun u => bivariateGaussianPDF t u b) x‖ := by
          have h_eq : ∫ y in Set.Iic b, deriv (fun s => bivariateGaussianPDF s x y) t =
              deriv (fun u => bivariateGaussianPDF t u b) x := h_ftc
          rw [h_eq]
      _ ≤ boundCoeff * (1 + x^2) * Real.exp (-x^2 / 32) :=
        deriv_x_bivariateGaussianPDF_norm_bound ρ b x t ε hρ hρ1 hρ_abs hσsq_pos
              hε_pos hε_le_half hε_le_half_minus hε_small hε_bound ht
  · -- Integrability of the dominating function
    show Integrable bound (MeasureTheory.volume.restrict (Set.Iic a))
    have h_coeff_pos : (0 : ℝ) < 1/32 := by norm_num
    have h_exp_int := integrable_exp_neg_mul_sq h_coeff_pos
    have h_poly_int := integrable_rpow_mul_exp_neg_mul_sq h_coeff_pos (by norm_num : (-1 : ℝ) < 2)
    simp only [Real.rpow_two] at h_poly_int
    -- (1 + x²) exp(-x²/32) is integrable
    have h_sum : Integrable (fun x => (1 + x^2) * Real.exp (-(1/32) * x^2)) := by
      have h_eq : (fun x => (1 + x^2) * Real.exp (-(1/32) * x^2)) =
          (fun x => Real.exp (-(1/32) * x^2) + x^2 * Real.exp (-(1/32) * x^2)) := by ext x; ring
      rw [h_eq]
      exact h_exp_int.add h_poly_int
    have h_bound_eq : bound = (fun x' => boundCoeff * ((1 + x'^2) * Real.exp (-(1/32) * x'^2))) := by
      ext x'; simp only [bound]; ring_nf
    rw [h_bound_eq]
    exact (h_sum.const_mul boundCoeff).integrableOn
  · -- Differentiability of F · x on the ball, by `innerIntegral_hasDerivAt_rho`
    filter_upwards with x
    intro t ht
    have ht_abs : |t| < 1 := hε_bound t ht
    have ht_pos : 0 < t := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      -- t > ρ - ε ≥ ρ/2 > 0
      linarith [ht.1, hε_le_half]
    have ht_lt1 : t < 1 := by rw [abs_lt] at ht_abs; exact ht_abs.2
    exact innerIntegral_hasDerivAt_rho t x b ht_pos ht_lt1

end Gaussian
