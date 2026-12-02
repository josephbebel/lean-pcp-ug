import Gaussian.Bivariate.Density.Differentiability
import Gaussian.Bivariate.Density.PDFProperties
import Gaussian.Bivariate.Density.QuadraticForm
import Gaussian.Bivariate.LogConcavity
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# A Gaussian bound on the inner integral, and the radius for Plackett's formula

The bound `∫_{-∞}^b f_ρ(x, y) dy ≤ exp(-x²/4)` on the inner integral, and the choice of the
radius `ε` of the ball around `ρ` used for dominated convergence.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-- For `|ρ| < 1`, the inner integral `∫_{-∞}^b f_ρ(x, y) dy` is at most `exp(-x²/4)`.
It is at most the full integral over `y`, which is the standard normal density
`φ(x) = (2π)^{-1/2} exp(-x²/2) ≤ exp(-x²/4)` (`bivariateGaussian_marginal_eq_stdNormalPDF`). -/
lemma innerIntegral_le_exp_neg_sq (ρ x b : ℝ) (hρ_abs : |ρ| < 1) :
    ∫ y in Set.Iic b, bivariateGaussianPDF ρ x y ≤ Real.exp (-(1/4) * x^2) := by
  have h_subset_bound : ∫ y in Set.Iic b, bivariateGaussianPDF ρ x y ≤
      ∫ y, bivariateGaussianPDF ρ x y := by
    apply setIntegral_le_integral
    · have hσsq_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ_abs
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
      exact (h_shifted.const_mul _).congr (Filter.Eventually.of_forall fun y => (h_factor y).symm)
    · filter_upwards with y using le_of_lt (bivariateGaussianPDF_pos ρ x y hρ_abs)
  have h_marginal := bivariateGaussian_marginal_eq_stdNormalPDF hρ_abs x
  have h_pdf_eq : stdNormalPDF x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2/2) := by
    unfold stdNormalPDF; ring
  have h_final_bound : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2/2) ≤ Real.exp (-x^2/4) := by
    have h_sqrt_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
    have h_sqrt_gt_one : 1 < Real.sqrt (2 * Real.pi) := by
      calc Real.sqrt (2 * Real.pi) ≥ Real.sqrt 2 := by
            apply Real.sqrt_le_sqrt; nlinarith [Real.pi_gt_three]
        _ > 1 := Real.one_lt_sqrt_two
    have h_inv_lt_one : (Real.sqrt (2 * Real.pi))⁻¹ < 1 := (inv_lt_one₀ h_sqrt_pos).mpr h_sqrt_gt_one
    have h_exp_le_one : Real.exp (-x^2/4) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2/2)
        = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-x^2/4) * Real.exp (-x^2/4)) := by
            rw [← Real.exp_add]; ring_nf
      _ ≤ 1 * (Real.exp (-x^2/4) * Real.exp (-x^2/4)) := by
            apply mul_le_mul_of_nonneg_right (le_of_lt h_inv_lt_one)
            apply mul_nonneg <;> exact Real.exp_nonneg _
      _ ≤ 1 * (1 * Real.exp (-x^2/4)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply mul_le_mul_of_nonneg_right h_exp_le_one (Real.exp_nonneg _)
      _ = Real.exp (-x^2/4) := by ring
  have h_exp_eq : Real.exp (-x^2/4) = Real.exp (-(1/4) * x^2) := by ring_nf
  calc ∫ y in Set.Iic b, bivariateGaussianPDF ρ x y
      ≤ ∫ y, bivariateGaussianPDF ρ x y := h_subset_bound
    _ = stdNormalPDF x := h_marginal
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x^2/2) := h_pdf_eq
    _ ≤ Real.exp (-x^2/4) := h_final_bound
    _ = Real.exp (-(1/4) * x^2) := h_exp_eq

/-- For `ρ ∈ (0, 1)` there is `ε > 0` with `ε ≤ ρ/2`, `ε ≤ (1-ρ)/2`, `ε ≤ (1-ρ²)/4` and
`ε < 1 - |ρ|`, such that every `t` in the ball of radius `ε` around `ρ` has `|t| < 1`. The witness
is `ε = min(min(ρ/2, (1-ρ)/2), (1-ρ²)/4)`. -/
lemma epsilon_choice_bounds (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ ε > 0, (ε ≤ ρ / 2) ∧ (ε ≤ (1 - ρ) / 2) ∧ (ε ≤ (1 - ρ^2) / 4) ∧ (ε < 1 - |ρ|) ∧
    (∀ t ∈ Metric.ball ρ ε, |t| < 1) := by
  use min (min (ρ / 2) ((1 - ρ) / 2)) ((1 - ρ^2) / 4)
  have habs_eq : |ρ| = ρ := abs_of_pos hρ
  have hσsq_pos' : 0 < 1 - ρ^2 := one_sub_sq_pos_of_pos_lt_one ρ hρ hρ1
  have h_min_le_rho_half : min (min (ρ / 2) ((1 - ρ) / 2)) ((1 - ρ^2) / 4) ≤ ρ / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h_min_le_one_minus_rho_half : min (min (ρ / 2) ((1 - ρ) / 2)) ((1 - ρ^2) / 4) ≤ (1 - ρ) / 2 :=
    (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨?_, h_min_le_rho_half, h_min_le_one_minus_rho_half, min_le_right _ _, ?_, ?_⟩
  · -- 0 < ε
    apply lt_min
    · apply lt_min <;> linarith
    · linarith
  · -- ε < 1 - |ρ|
    rw [habs_eq]; linarith [h_min_le_one_minus_rho_half]
  · -- ∀ t ∈ ball ρ ε, |t| < 1
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hlt1 : |t - ρ| < ρ / 2 := lt_of_lt_of_le ht h_min_le_rho_half
    have hlt2 : |t - ρ| < (1 - ρ) / 2 := lt_of_lt_of_le ht h_min_le_one_minus_rho_half
    rw [abs_lt] at hlt1 hlt2 ⊢
    constructor <;> linarith [hlt1.1, hlt1.2, hlt2.1, hlt2.2]

end Gaussian
