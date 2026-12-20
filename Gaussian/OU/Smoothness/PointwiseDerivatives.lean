import Gaussian.OU.KernelDensity.Domination

/-!
# Differentiating the kernel-derivative integrals

For `t > 0` and bounded measurable `g`, the integrals `∫ g(y) D_x K_t(x, y) dy` and
`∫ g(y) D_x² K_t(x, y) dy` have Fréchet derivatives `∫ g(y) D_x² K_t(x, y) dy` and
`∫ g(y) D_x³ K_t(x, y) dy`, obtained by differentiating under the integral
(`hasFDerivAt_integral_of_dominated_of_fderiv_le`), with the kernel density
`K_t(x, y) = ouKernelDensity t x y`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- For `t > 0` and bounded measurable `g`, `x ↦ ∫ g(y) D_x K_t(x, y) dy` has Fréchet derivative
`∫ g(y) D_x² K_t(x₀, y) dy` at `x₀`. -/
lemma ornsteinUhlenbeck'_hasFDerivAt_fderivIntegral_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) (x₀ : Fin n → ℝ) :
    HasFDerivAt
        (fun x : Fin n → ℝ =>
          ∫ y, g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x)
        (∫ y, g y • fderiv ℝ (fun x' =>
          fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x₀)
        x₀ := by
  classical
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    fun x y => g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x
  let F' : (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
    fun x y => g y • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x
  let C₁ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  let a := ouKernelDomRate t
  let A := ouKernelDomConst t x₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (s := Metric.ball x₀ 1)
    (F := F) (F' := F')
    (bound := fun y =>
      M * 2 * C₁^2 * (1 + ‖x₀‖ + 1)^2 * A *
        (∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x₀ y)
    (hs := Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · -- measurability of the integrand near x₀
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x _hx
    have h_eq : ∀ y, fderiv ℝ (fun x' => ouKernelDensity t x' y) x =
        ouKernelDensity t x y • ((ouRho t / (ouSigma t)^2) •
          (∑ i : Fin n, (y i - ouRho t * x i) •
            (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := fun y =>
      ouKernelDensity_fderiv_eq ht x y
    simp_rw [F, h_eq]
    have hK_meas : Measurable (fun y => ouKernelDensity t x y) :=
      ouKernelDensity_measurable_snd t x
    have hL_cont : Continuous (fun (y : Fin n → ℝ) => (ouRho t / (ouSigma t)^2) •
        (∑ i : Fin n, (y i - ouRho t * x i) •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) := by
      change Continuous ((fun _ : Fin n → ℝ => ouRho t / (ouSigma t)^2) •
        (fun y : Fin n → ℝ => ∑ i : Fin n, (y i - ouRho t * x i) •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)))
      apply Continuous.smul continuous_const
      apply continuous_finsetSum
      intro i _
      change Continuous ((fun y : Fin n → ℝ => y i - ouRho t * x i) •
        fun _ : Fin n → ℝ => (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      exact ((continuous_apply i).sub continuous_const).smul continuous_const
    exact (hg_meas.aestronglyMeasurable.smul (hK_meas.aestronglyMeasurable.smul hL_cont.aestronglyMeasurable))
  · -- integrability at x₀
    exact integrable_bdd_smul_fderiv_ouKernelDensity ht hg_meas hM hM_nonneg x₀
  · -- measurability of the derivative at x₀
    have h2 := (measurable_fderiv_fderiv_ouKernelDensity ht x₀).aestronglyMeasurable (μ := volume)
    exact AEStronglyMeasurable.smul (β := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (hg_meas.aestronglyMeasurable) h2
  · -- uniform bound on the derivative near x₀
    refine ae_of_all _ (fun y => ?_)
    intro x hx
    simp only [F', norm_smul, Real.norm_eq_abs]
    exact fderiv_fderiv_domination_bound ht M hM hM_nonneg hx
  · -- integrability of the bound
    have h_int : Integrable (fun y : Fin n → ℝ =>
        (∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x₀ y) volume :=
      integrable_prod_exp_mul_abs_mul_ouKernelDensity (n := n) (t := t) ht (a + 2) x₀
    have hconst := h_int.const_mul (M * 2 * C₁^2 * (1 + ‖x₀‖ + 1)^2 * A)
    convert hconst using 1
    ext y
    ring
  · -- pointwise differentiability of the integrand
    exact fderiv_ouKernelDensity_differentiable_smul g x₀

set_option maxSynthPendingDepth 2 in set_option maxHeartbeats 500000 in set_option synthInstance.maxHeartbeats 200000 in
/-- For `t > 0` and bounded measurable `g`, `x ↦ ∫ g(y) D_x² K_t(x, y) dy` has Fréchet
derivative `∫ g(y) D_x³ K_t(x₀, y) dy` at `x₀`. -/
lemma ornsteinUhlenbeck'_hasFDerivAt_fderiv_fderivIntegral_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) (x₀ : Fin n → ℝ) :
    HasFDerivAt
        (fun x : Fin n → ℝ =>
          ∫ y, g y • fderiv ℝ (fun x' =>
            fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x)
        (∫ y, g y • fderiv ℝ (fun x' =>
          fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x') x₀)
        x₀ := by
  classical
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  let F :
      (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
    fun x y => g y • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x
  let F' :
      (Fin n → ℝ) → (Fin n → ℝ) →
        ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))) :=
    fun x y => g y • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x') x
  let C₁ : ℝ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  let a : ℝ := ouKernelDomRate t
  let A : ℝ := ouKernelDomConst t x₀
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (s := Metric.ball x₀ 1)
    (F := F) (F' := F')
    (bound := fun y =>
      M * 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
        (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y)
    (hs := Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · -- measurability of the integrand near x₀
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x _hx
    exact (hg_meas.aestronglyMeasurable.smul
      (measurable_fderiv_fderiv_ouKernelDensity (n := n) (t := t) ht x).aestronglyMeasurable)
  · -- integrability at x₀
    exact integrable_bdd_smul_fderiv_fderiv_ouKernelDensity (n := n) (t := t) ht hg_meas hM hM_nonneg x₀
  · -- measurability of the derivative at x₀
    exact (hg_meas.aestronglyMeasurable.smul
      (measurable_fderiv_fderiv_fderiv_ouKernelDensity (n := n) (t := t) ht x₀).aestronglyMeasurable)
  · -- uniform bound on the derivative near x₀
    refine ae_of_all _ (fun y => ?_)
    intro x hx
    let D3K :=
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y))) x
    have h_smul_le : ‖g y • D3K‖ ≤ |g y| * ‖D3K‖ := by
      calc ‖g y • D3K‖ ≤ ‖g y‖ * ‖D3K‖ := ContinuousLinearMap.opNorm_smul_le (g y) D3K
        _ = |g y| * ‖D3K‖ := by rw [Real.norm_eq_abs]
    calc ‖F' x y‖ = ‖g y • D3K‖ := by simp only [F', D3K]
      _ ≤ |g y| * ‖D3K‖ := h_smul_le
      _ ≤ M * 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
            (∏ i, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y := by
          simpa [D3K, C₁, a, A, mul_assoc] using
            fderiv_fderiv_fderiv_domination_bound (n := n) (t := t) ht M hM hM_nonneg hx
  · -- integrability of the bound
    have h_int : Integrable (fun y : Fin n → ℝ =>
        (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y) volume :=
      integrable_prod_exp_mul_abs_mul_ouKernelDensity (n := n) (t := t) ht (a + 3) x₀
    have hconst := h_int.const_mul (M * 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A)
    convert hconst using 1
    ext y
    ring
  · -- pointwise differentiability of the integrand
    exact fderiv_fderiv_ouKernelDensity_differentiable_smul (n := n) (t := t) g x₀


end Regularization

end
end Gaussian
