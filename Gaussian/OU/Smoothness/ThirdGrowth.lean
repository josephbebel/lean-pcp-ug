import Gaussian.OU.Smoothness.ThirdGrowthHelpers
import Gaussian.OU.KernelDensity.CurriedNorm

/-!
# Polynomial growth of the third derivatives of `P_t g`

For `t > 0` and bounded measurable `g`, every third partial derivative of `P_t g` has polynomial
growth.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior
/-- For `t > 0` and bounded measurable `g`, the third partial derivatives of `P_t g` grow at most
polynomially: there are `C > 0` and `m ≥ 0` with `|∂ₖ∂ⱼ∂ᵢ(P_t g)(y)| ≤ C (1 + ‖y‖^m)` for all
`i, j, k, y` (with `m = 6`). Each such partial derivative is bounded by the operator norm of
`∫ g(z) D³_x K_t(y, z) dz` (`ouThirdDerivativeIntegral_norm_bound`). -/
lemma ornsteinUhlenbeck'_third_growth_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) · j) y k‖ ≤
        C * (1 + ‖y‖^m) := by
  classical
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  let C₁ : ℝ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  let γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let K₃ : ℝ := ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (3 : ℝ)) ∂γn
  let A₃ : ℝ := (1 + 2 ^ (3 : ℝ) * (|ouRho t| ^ (3 : ℝ) + |ouSigma t| ^ (3 : ℝ)))
  let Cbase : ℝ := (M * (256 * C₁ ^ 3)) * (A₃ * K₃)
  have hK₃_nonneg : 0 ≤ K₃ := by
    have : 0 ≤ ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ (3 : ℝ)) ∂γn :=
      MeasureTheory.integral_nonneg (fun _ => by positivity)
    simpa [K₃] using this
  have hA₃_nonneg : 0 ≤ A₃ := by
    dsimp [A₃]
    positivity
  have hC₁_nonneg : 0 ≤ C₁ := by
    dsimp [C₁]
    linarith [ouKernelDensity_fderiv_const_ge_one (n := n) (t := t)]
  have hCbase_nonneg : 0 ≤ Cbase := by
    dsimp [Cbase]
    have h0 : 0 ≤ M * (256 * C₁ ^ 3) := by
      have : 0 ≤ 256 * C₁ ^ 3 := by positivity
      exact mul_nonneg hM_nonneg this
    have h1 : 0 ≤ A₃ * K₃ := mul_nonneg hA₃_nonneg hK₃_nonneg
    exact mul_nonneg h0 h1
  refine ⟨1 + 2 * Cbase, (6 : ℝ), by linarith [hCbase_nonneg], by norm_num, ?_⟩
  intro i j k y
  let e_i : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) i (1 : ℝ)
  let e_j : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) j (1 : ℝ)
  let e_k : Fin n → ℝ := Pi.single (M := fun _ : Fin n => ℝ) k (1 : ℝ)
  have he_i : ‖e_i‖ = 1 := norm_pi_single_one i
  have he_j : ‖e_j‖ = 1 := norm_pi_single_one j
  have he_k : ‖e_k‖ = 1 := norm_pi_single_one k
  let f''' := ouThirdDerivativeIntegral t g
  have hgrad3_eq :
      gradient' (gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) · j) y k =
        ((f''' y e_k) e_j) e_i := by
    simpa [f''', e_i, e_j, e_k] using
      ornsteinUhlenbeck'_third_component_eq
        (n := n) (t := t) ht hg_meas hM i j k y
  have hf'''_norm :
      ‖f''' y‖ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (6 : ℝ)) := by
    simpa [f''', γn, K₃, A₃, Cbase] using
      ouThirdDerivativeIntegral_norm_bound
        (n := n) (t := t) (M := M) (C₁ := C₁) (K₃ := K₃) (A₃ := A₃)
        (Cbase := Cbase) ht hg_meas hM hM_nonneg hC₁_nonneg
        (by rfl) hCbase_nonneg (by rfl) (by rfl) (by rfl) y
  have hcomp : ‖((f''' y e_k) e_j) e_i‖ ≤ ‖f''' y‖ := by
    simpa using norm_clm3_apply_apply_apply_le_of_unit
      (T := f''' y) he_k he_j he_i
  calc
    ‖gradient' (gradient' (gradient' (ornsteinUhlenbeck' n t g) · i) · j) y k‖
        = ‖((f''' y e_k) e_j) e_i‖ := by simp [hgrad3_eq]
    _ ≤ ‖f''' y‖ := hcomp
    _ ≤ (1 + 2 * Cbase) * (1 + ‖y‖ ^ (6 : ℝ)) := hf'''_norm

end Regularization

end
end Gaussian
