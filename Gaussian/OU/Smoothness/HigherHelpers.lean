import Gaussian.OU.Smoothness.IntegralContinuity

/-!
# Smoothness of the kernel-derivative integral

For `t > 0` and bounded measurable `g`, `x ↦ ∫ g(y) D_x K_t(x, y) dy` is `C¹` and `C²`, with
the kernel density `K_t(x, y) = ouKernelDensity t x y`. These are the derivatives of the
Ornstein–Uhlenbeck semigroup `P_t g`, used to prove that `P_t g` is `C²` and `C³`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- For `t > 0`, `x ↦ ∫ g(y) D_x K_t(x,y) dy` is `C¹` for bounded measurable `g`. -/
lemma ornsteinUhlenbeck'_fderivIntegral_contDiff_one_of_bdd
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    ContDiff ℝ 1
      (fun x => ∫ y, g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x) := by
  rw [contDiff_one_iff_hasFDerivAt]
  let f'' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
    fun x => ∫ y, g y • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x
  refine ⟨f'', ?_, ?_⟩
  · exact ouSecondDerivativeIntegral_continuous_of_bdd ht hg_meas hg_bdd
  · intro x₀
    simpa [f''] using ornsteinUhlenbeck'_hasFDerivAt_fderivIntegral_of_bdd
      (n := n) (t := t) ht hg_meas hg_bdd x₀

/-- For `t > 0`, `x ↦ ∫ g(y) D_x K_t(x,y) dy` is `C²` for bounded measurable `g`. -/
lemma ornsteinUhlenbeck'_fderivIntegral_contDiff_two_of_bdd
    {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    ContDiff ℝ 2
      (fun x => ∫ y, g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x) := by
  show ContDiff ℝ ((1 : ℕ) + 1)
    (fun x => ∫ y, g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x)
  rw [contDiff_succ_iff_hasFDerivAt]
  let f'' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
    fun x => ∫ y, g y • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x
  use f''
  constructor
  · show ContDiff ℝ ((0 : ℕ) + 1) f''
    rw [contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∫ y, g y • fderiv ℝ (fun x' =>
        fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x') x, ?_, ?_⟩
    · simpa using (contDiff_zero (𝕜 := ℝ)
        (f := fun x => ∫ y, g y • fderiv ℝ (fun x' =>
          fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x') x)).2
        (ouThirdDerivativeIntegral_continuous_of_bdd ht hg_meas hg_bdd)
    · intro x₀
      simpa using ornsteinUhlenbeck'_hasFDerivAt_fderiv_fderivIntegral_of_bdd
        (n := n) (t := t) ht hg_meas hg_bdd x₀
  · intro x₀
    simpa [f''] using ornsteinUhlenbeck'_hasFDerivAt_fderivIntegral_of_bdd
      (n := n) (t := t) ht hg_meas hg_bdd x₀

end Regularization

end
end Gaussian
