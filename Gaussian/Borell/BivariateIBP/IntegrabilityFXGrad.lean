import Gaussian.Calculus.Gradient.Bridge
import Gaussian.OU.PolynomialGrowth.TimesGaussian
import Gaussian.Borell.BivariateIBP.Arithmetic

/-!
# Integrability of `f · xᵢ · ∂ᵢg` against the Gaussian

The drift term in the integration by parts for the Ornstein–Uhlenbeck generator is
Gaussian-integrable when `f` and `∇g` have polynomial growth.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-- Integrability of `f(x) · xᵢ · ∂ᵢg(x)` against the standard Gaussian measure on `ℝⁿ`, when
`f` and `fderiv g` have polynomial growth. This is the drift term in the integration by parts
for the Ornstein–Uhlenbeck generator. -/
lemma integrable_f_mul_x_mul_grad
    {f g : (Fin n → ℝ) → ℝ}
    (hf_diff : ContDiff ℝ 1 f)
    (hg_diff : ContDiff ℝ 2 g)
    {Cf mf Cg_grad mg_grad : ℝ}
    (hCf_pos : 0 < Cf) (hmf_nn : 0 ≤ mf)
    (hCg_grad_pos : 0 < Cg_grad) (hmg_grad_nn : 0 ≤ mg_grad)
    (hf_bound : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖^mf))
    (hg_grad_bound : ∀ z, ‖fderiv ℝ g z‖ ≤ Cg_grad * (1 + ‖z‖^mg_grad))
    (i : Fin n) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    MeasureTheory.Integrable (fun x => f x * (x i * gradient' g x i)) γn := by
  intro γn
  -- Polynomial bound with exponent `m = mf + 1 + mg_grad`
  let m := mf + 1 + mg_grad
  have hm_nn : 0 ≤ m := nonneg_add_one_add hmf_nn hmg_grad_nn
  let C := 8 * Cf * Cg_grad
  have h_bound : ∀ z : Fin n → ℝ, ‖f z * (z i * gradient' g z i)‖ ≤ C * (1 + ‖z‖^m) := fun z => by
    have h_xi : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
    have h_diff_g : DifferentiableAt ℝ g z :=
      (hg_diff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt
    have h_grad : ‖gradient' g z i‖ ≤ ‖fderiv ℝ g z‖ := norm_gradient'_le_norm_fderiv g z h_diff_g i
    -- Split into `‖z‖ ≤ 1` and `‖z‖ > 1`
    by_cases hz : ‖z‖ ≤ 1
    · -- For ‖z‖ ≤ 1: all polynomial terms ≤ 1
      have hf_bound' : ‖f z‖ ≤ 2 * Cf := by
        calc ‖f z‖ ≤ Cf * (1 + ‖z‖^mf) := hf_bound z
          _ ≤ Cf * 2 := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hCf_pos)
              exact one_add_le_two_of_rpow_le_one (Real.rpow_le_one (norm_nonneg z) hz hmf_nn)
          _ = 2 * Cf := by ring
      have hg_bound' : ‖fderiv ℝ g z‖ ≤ 2 * Cg_grad := by
        calc ‖fderiv ℝ g z‖ ≤ Cg_grad * (1 + ‖z‖^mg_grad) := hg_grad_bound z
          _ ≤ Cg_grad * 2 := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hCg_grad_pos)
              exact one_add_le_two_of_rpow_le_one (Real.rpow_le_one (norm_nonneg z) hz hmg_grad_nn)
          _ = 2 * Cg_grad := by ring
      calc ‖f z * (z i * gradient' g z i)‖ = ‖f z‖ * (‖z i‖ * ‖gradient' g z i‖) := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖f z‖ * (‖z‖ * ‖fderiv ℝ g z‖) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact mul_le_mul h_xi h_grad (norm_nonneg _) (norm_nonneg _)
        _ ≤ (2 * Cf) * (1 * (2 * Cg_grad)) := by
            apply mul_le_mul hf_bound' _ (by positivity) (by positivity)
            apply mul_le_mul hz hg_bound' (norm_nonneg _) zero_le_one
        _ = 4 * Cf * Cg_grad := by ring
        _ ≤ C * 1 := by simp only [C, mul_one]; exact four_le_eight_mul (le_of_lt hCf_pos) (le_of_lt hCg_grad_pos)
        _ ≤ C * (1 + ‖z‖^m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact one_le_one_add_rpow (Real.rpow_nonneg (norm_nonneg z) m)
    · -- For ‖z‖ > 1: use ‖z‖^a ≤ ‖z‖^m for a ≤ m
      push Not at hz
      have h_pos : 0 < ‖z‖ := pos_of_one_lt hz
      have h_mf_le : ‖z‖^mf ≤ ‖z‖^m := Real.rpow_le_rpow_of_exponent_le (le_of_lt hz) (le_add_one_add_right hmg_grad_nn)
      have h_mg_le : ‖z‖^mg_grad ≤ ‖z‖^m := Real.rpow_le_rpow_of_exponent_le (le_of_lt hz) (le_add_one_add_left hmf_nn)
      have h_1_le : ‖z‖^(1 : ℝ) ≤ ‖z‖^m := Real.rpow_le_rpow_of_exponent_le (le_of_lt hz) (one_le_add_one_add hmf_nn hmg_grad_nn)
      have hf_bound' : ‖f z‖ ≤ 2 * Cf * ‖z‖^mf := by
        have h1 : 1 ≤ ‖z‖^mf := Real.one_le_rpow (le_of_lt hz) hmf_nn
        calc ‖f z‖ ≤ Cf * (1 + ‖z‖^mf) := hf_bound z
          _ ≤ Cf * (‖z‖^mf + ‖z‖^mf) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hCf_pos)
              exact one_add_le_double_of_one_le h1
          _ = 2 * Cf * ‖z‖^mf := by ring
      have hg_bound' : ‖fderiv ℝ g z‖ ≤ 2 * Cg_grad * ‖z‖^mg_grad := by
        have h1 : 1 ≤ ‖z‖^mg_grad := Real.one_le_rpow (le_of_lt hz) hmg_grad_nn
        calc ‖fderiv ℝ g z‖ ≤ Cg_grad * (1 + ‖z‖^mg_grad) := hg_grad_bound z
          _ ≤ Cg_grad * (‖z‖^mg_grad + ‖z‖^mg_grad) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hCg_grad_pos)
              exact one_add_le_double_of_one_le h1
          _ = 2 * Cg_grad * ‖z‖^mg_grad := by ring
      have hprod : ‖z‖^mf * ‖z‖ * ‖z‖^mg_grad = ‖z‖^m := by
        have h1 : ‖z‖ = ‖z‖^(1 : ℝ) := (Real.rpow_one _).symm
        calc ‖z‖^mf * ‖z‖ * ‖z‖^mg_grad = ‖z‖^mf * ‖z‖^(1 : ℝ) * ‖z‖^mg_grad := by rw [← h1]
          _ = ‖z‖^(mf + 1) * ‖z‖^mg_grad := by rw [← Real.rpow_add h_pos]
          _ = ‖z‖^(mf + 1 + mg_grad) := by rw [← Real.rpow_add h_pos]
          _ = ‖z‖^m := by simp only [m]
      have h_rpow_pos : 0 < ‖z‖^m := Real.rpow_pos_of_pos h_pos m
      calc ‖f z * (z i * gradient' g z i)‖ = ‖f z‖ * (‖z i‖ * ‖gradient' g z i‖) := by
            rw [norm_mul, norm_mul]
        _ ≤ ‖f z‖ * (‖z‖ * ‖fderiv ℝ g z‖) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            exact mul_le_mul h_xi h_grad (norm_nonneg _) (norm_nonneg _)
        _ ≤ (2 * Cf * ‖z‖^mf) * (‖z‖ * (2 * Cg_grad * ‖z‖^mg_grad)) := by
            apply mul_le_mul hf_bound' _ (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_left hg_bound' (norm_nonneg _)
        _ = 4 * Cf * Cg_grad * (‖z‖^mf * ‖z‖ * ‖z‖^mg_grad) := by ring
        _ = 4 * Cf * Cg_grad * ‖z‖^m := by rw [hprod]
        _ ≤ C * ‖z‖^m := by
            simp only [C]
            exact mul_le_mul_of_nonneg_right
              (four_le_eight_mul (le_of_lt hCf_pos) (le_of_lt hCg_grad_pos)) (le_of_lt h_rpow_pos)
        _ ≤ C * (1 + ‖z‖^m) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact le_one_add_self'
  have h_meas : AEStronglyMeasurable (fun x => f x * (x i * gradient' g x i)) γn := by
    apply AEStronglyMeasurable.mul hf_diff.continuous.aestronglyMeasurable
    apply AEStronglyMeasurable.mul (continuous_apply i).aestronglyMeasurable
    exact (continuous_gradient' g hg_diff i).aestronglyMeasurable
  have hdom : Integrable (fun z => C * (1 + ‖z‖^m)) γn := polynomial_times_gaussian_integrable C m hm_nn
  exact Integrable.mono' hdom h_meas (ae_of_all _ h_bound)

end Gaussian
