import Gaussian.OU.Smoothness.HessGrowthHelpers
import Gaussian.OU.KernelDensity.CurriedNorm

/-!
# Polynomial growth of the Hessian of `P_t g`

For `t > 0` and bounded measurable `g`, every second partial derivative of `P_t g` has polynomial
growth.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 200000
/-- For `t > 0` and bounded measurable `g`, the second partial derivatives of `P_t g` grow at most
polynomially: there are `C > 0` and `m ≥ 0` with `|∂ⱼ∂ᵢ(P_t g)(y)| ≤ C (1 + ‖y‖^m)` for all
`i, j, y` (with `m = 4`, from `ornsteinUhlenbeck'_hess_component_bound_of_bdd`). -/
lemma ornsteinUhlenbeck'_hess_growth_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) y j‖ ≤ C * (1 + ‖y‖^m) := by
  classical
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  let C₁ : ℝ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let K₂ : ℝ := ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (2 : ℝ)) ∂γn
  let A₂ : ℝ := (1 + 2 ^ (2 : ℝ) * (|ouRho t| ^ (2 : ℝ) + |ouSigma t| ^ (2 : ℝ)))
  let Cbase : ℝ := (M * (32 * C₁ ^ 2)) * (A₂ * K₂)
  have hK₂_nonneg : 0 ≤ K₂ := by
    have : 0 ≤ ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (2 : ℝ)) ∂γn :=
      MeasureTheory.integral_nonneg (fun z => by positivity)
    simpa [K₂] using this
  have hC₁_nonneg : 0 ≤ C₁ := by
    dsimp [C₁]
    linarith [ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)]
  have hA₂_nonneg : 0 ≤ A₂ := by
    dsimp [A₂]
    positivity
  have hCbase_nonneg : 0 ≤ Cbase := by
    dsimp [Cbase]
    positivity
  refine ⟨1 + 2 * Cbase, (4 : ℝ), by linarith [hCbase_nonneg], by norm_num, ?_⟩
  intro i j y
  simpa [C₁, γn, K₂, A₂, Cbase] using
    ornsteinUhlenbeck'_hess_component_bound_of_bdd
      (n := n) (t := t) ht hg_meas hM hM_nonneg i j y

set_option maxSynthPendingDepth 2

end Regularization

end
end Gaussian
