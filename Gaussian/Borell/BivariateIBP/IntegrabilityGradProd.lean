import Gaussian.Calculus.Gradient.Bridge
import Gaussian.OU.PolynomialGrowth.TimesGaussian
import Gaussian.Borell.BivariateIBP.Arithmetic

/-!
# Integrability of `∂ᵢf · ∂ᵢg` against the Gaussian

The gradient product on the right-hand side of the integration by parts for the
Ornstein–Uhlenbeck generator is Gaussian-integrable when `∇f` and `∇g` have polynomial growth.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n : ℕ}

/-- Integrability of `∂ᵢf · ∂ᵢg` against the standard Gaussian measure on `ℝⁿ`, when
`fderiv f` and `fderiv g` have polynomial growth. This is the right-hand side of the
integration by parts for the Ornstein–Uhlenbeck generator. -/
lemma integrable_grad_prod
    {f g : (Fin n → ℝ) → ℝ}
    (hf_diff : ContDiff ℝ 1 f)
    (hg_diff : ContDiff ℝ 2 g)
    {Cf' mf' Cg_grad mg_grad : ℝ}
    (hCf'_pos : 0 < Cf') (hmf'_nn : 0 ≤ mf')
    (hCg_grad_pos : 0 < Cg_grad) (hmg_grad_nn : 0 ≤ mg_grad)
    (hf'_bound : ∀ z, ‖fderiv ℝ f z‖ ≤ Cf' * (1 + ‖z‖^mf'))
    (hg_grad_bound : ∀ z, ‖fderiv ℝ g z‖ ≤ Cg_grad * (1 + ‖z‖^mg_grad))
    (i : Fin n) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    MeasureTheory.Integrable (fun x => gradient' f x i * gradient' g x i) γn := by
  intro γn
  let m := mf' + mg_grad
  have hm_nn : 0 ≤ m := by positivity
  let C := 4 * Cf' * Cg_grad
  have h_bound : ∀ z : Fin n → ℝ, ‖gradient' f z i * gradient' g z i‖ ≤ C * (1 + ‖z‖^m) := fun z => by
    have h_diff_f : DifferentiableAt ℝ f z := hf_diff.differentiable (by norm_num) z
    have h_diff_g : DifferentiableAt ℝ g z :=
      (hg_diff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiable_one.differentiableAt
    have h_grad_f : ‖gradient' f z i‖ ≤ ‖fderiv ℝ f z‖ := norm_gradient'_le_norm_fderiv f z h_diff_f i
    have h_grad_g : ‖gradient' g z i‖ ≤ ‖fderiv ℝ g z‖ := norm_gradient'_le_norm_fderiv g z h_diff_g i
    have h_poly := polyGrowthProductExponentSumBoundNorm hmf'_nn hmg_grad_nn z
    calc ‖gradient' f z i * gradient' g z i‖ = ‖gradient' f z i‖ * ‖gradient' g z i‖ := norm_mul _ _
      _ ≤ ‖fderiv ℝ f z‖ * ‖fderiv ℝ g z‖ := mul_le_mul h_grad_f h_grad_g (norm_nonneg _) (norm_nonneg _)
      _ ≤ (Cf' * (1 + ‖z‖^mf')) * (Cg_grad * (1 + ‖z‖^mg_grad)) := by
          apply mul_le_mul (hf'_bound z) (hg_grad_bound z) (norm_nonneg _) (by positivity)
      _ ≤ C * (1 + ‖z‖^m) := by
          calc (Cf' * (1 + ‖z‖^mf')) * (Cg_grad * (1 + ‖z‖^mg_grad))
              = Cf' * Cg_grad * ((1 + ‖z‖^mf') * (1 + ‖z‖^mg_grad)) := by ring
            _ ≤ Cf' * Cg_grad * (4 * (1 + ‖z‖^m)) := mul_le_mul_of_nonneg_left h_poly (by positivity)
            _ = C * (1 + ‖z‖^m) := by simp only [C]; ring
  have h_meas : AEStronglyMeasurable (fun x => gradient' f x i * gradient' g x i) γn := by
    apply AEStronglyMeasurable.mul
    · exact (continuous_gradient'_one f hf_diff i).aestronglyMeasurable
    · exact (continuous_gradient' g hg_diff i).aestronglyMeasurable
  have hdom : Integrable (fun z => C * (1 + ‖z‖^m)) γn := polynomial_times_gaussian_integrable C m hm_nn
  exact Integrable.mono' hdom h_meas (ae_of_all _ h_bound)

end Gaussian
