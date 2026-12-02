import Gaussian.OU.Smoothness.PointwiseDerivatives

/-!
# Continuity of the derivative integrals of `P_t g`

For `t > 0` and bounded measurable `g`, the integrals `x ↦ ∫ g(y) D²_x K_t(x, y) dy` and
`x ↦ ∫ g(y) D³_x K_t(x, y) dy` against the second and third derivatives of the
Ornstein–Uhlenbeck kernel are continuous. Both proofs apply `continuousAt_of_dominated` with an
integrable bound of the form `const · ∏ᵢ exp(c |yᵢ|) · K_t(x₀, y)` on the unit ball around `x₀`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

/-- For `t > 0` and bounded measurable `g`, `x ↦ ∫ g(y) D²_x K_t(x, y) dy` is continuous. -/
lemma ouSecondDerivativeIntegral_continuous_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    Continuous (fun x => ∫ y, g y • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x) := by
  classical
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  rw [continuous_iff_continuousAt]
  intro x₀
  let a : ℝ := |ouRho t| / (ouSigma t)^2
  let A : ℝ :=
    (∏ i : Fin n, Real.exp ((|ouRho t|^2 / (2 * (ouSigma t)^2)) * (2 * |x₀ i| + 1)))
  let C₁ : ℝ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) :=
    fun x y => g y • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x
  have h_cont : ∀ᵐ y : Fin n → ℝ, ContinuousAt (fun x => F x y) x₀ := by
    filter_upwards with y
    have hK_smooth : ContDiff ℝ ⊤ (fun x => ouKernelDensity t x y) :=
      ouKernelDensity_contDiff_fst y
    have hDf_c1 : ContDiff ℝ 1 (fderiv ℝ (fun x => ouKernelDensity t x y)) :=
      hK_smooth.fderiv_right (m := (1 : ℕ∞)) (by simp)
    have hD2_cont :
        Continuous (fun x => fderiv ℝ (fderiv ℝ (fun x' => ouKernelDensity t x' y)) x) :=
      hDf_c1.continuous_fderiv (by simp)
    exact hD2_cont.continuousAt.const_smul (g y)
  apply MeasureTheory.continuousAt_of_dominated
    (bound := fun y =>
      M * 2 * C₁^2 * (1 + ‖x₀‖ + 1)^2 * A *
        (∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x₀ y)
  ·
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x _hx
    have h_meas_fderiv_fderiv :
        Measurable (fun y : Fin n → ℝ =>
          fderiv ℝ (fun x' => fderiv ℝ (fun x'' => ouKernelDensity t x'' y) x') x) := by
      let fd : (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
        fun y x => fderiv ℝ (fun x' => ouKernelDensity t x' y) x
      have hfd_cont : Continuous fd.uncurry := by
        change Continuous
          (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
            fderiv ℝ (fun x' => ouKernelDensity t x' p.1) p.2)
        exact ouKernelDensity_fderiv_continuous_uncurry (n := n) (t := t) ht
      have hmeas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ (fd p.1) p.2) :=
        measurable_fderiv_with_param (𝕜 := ℝ) (f := fd) hfd_cont
      change Measurable
        ((fun p : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ (fd p.1) p.2) ∘
          fun y : Fin n → ℝ => (y, x))
      exact hmeas.comp (measurable_id.prodMk measurable_const)
    exact hg_meas.aestronglyMeasurable.smul h_meas_fderiv_fderiv.aestronglyMeasurable
  ·
    have hdom := continuity_domination_bound_C2 ht M hM hM_nonneg x₀
    filter_upwards [hdom] with x hx
    exact ae_of_all _ fun y => hx y
  ·
    have h_int :
        Integrable (fun y : Fin n → ℝ =>
          (∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x₀ y) volume :=
      integrable_prod_exp_mul_abs_mul_ouKernelDensity (n := n) (t := t) ht (a + 2) x₀
    have hconst : Integrable (fun y : Fin n → ℝ =>
        (M * 2 * C₁^2 * (1 + ‖x₀‖ + 1)^2 * A) *
          ((∏ i : Fin n, Real.exp ((a + 2) * |y i|)) * ouKernelDensity t x₀ y)) volume :=
      h_int.const_mul (M * 2 * C₁^2 * (1 + ‖x₀‖ + 1)^2 * A)
    convert hconst using 1
    ext y
    ring
  ·
    exact h_cont

/-- For `t > 0` and bounded measurable `g`, `x ↦ ∫ g(y) D³_x K_t(x, y) dy` is continuous. -/
lemma ouThirdDerivativeIntegral_continuous_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    Continuous (fun x => ∫ y, g y • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x') x) := by
  classical
  obtain ⟨M, hM⟩ := hg_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  let F :
      (Fin n → ℝ) → (Fin n → ℝ) →
        ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
    fun x y => g y • fderiv ℝ (fun x' =>
      fderiv ℝ (fun x'' => fderiv ℝ (fun x''' => ouKernelDensity t x''' y) x'') x') x
  change Continuous (fun x => ∫ y, F x y)
  have hK_smooth :
      ∀ y : Fin n → ℝ, ContDiff ℝ ⊤ (fun x : Fin n → ℝ => ouKernelDensity t x y) :=
    fun y => ouKernelDensity_contDiff_fst (n := n) (t := t) y
  rw [continuous_iff_continuousAt]
  intro x₀
  let a : ℝ := ouKernelDomRate t
  let A : ℝ := ouKernelDomConst t x₀
  let C₁ : ℝ := (n : ℝ) * (ouRho t + 1) / (ouSigma t)^2 + 1
  have h_cont : ∀ᵐ y : Fin n → ℝ,
      ContinuousAt (fun x => F x y) x₀ := by
    filter_upwards with y
    have h1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fun x => ouKernelDensity t x y))) :=
      (hK_smooth y).fderiv_right (m := 2) (by simp) |>.fderiv_right (m := 1) (by norm_num)
    have h2 : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun x => ouKernelDensity t x y)))) :=
      h1.continuous_fderiv (by simp)
    exact h2.continuousAt.const_smul (g y)
  have : SecondCountableTopology ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
    secondCountableTopology_clm3
  apply MeasureTheory.continuousAt_of_dominated
    (bound := fun y =>
      M * 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A *
        (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y)
  ·
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x _hx
    change AEStronglyMeasurable (fun y => F x y) volume
    unfold F
    let : AddCommMonoid
        ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.addCommMonoid
    let : SMul ℝ
        ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) :=
      ContinuousLinearMap.instSMul
    exact hg_meas.aestronglyMeasurable.smul
      (measurable_fderiv_fderiv_fderiv_ouKernelDensity (n := n) (t := t) ht x).aestronglyMeasurable
  ·
    have hdom := continuity_domination_bound_C3 (n := n) (t := t) ht M hM hM_nonneg x₀
    filter_upwards [hdom] with x hx
    exact ae_of_all _ fun y => hx y
  ·
    have h_int : Integrable (fun y : Fin n → ℝ =>
        (∏ i : Fin n, Real.exp ((a + 3) * |y i|)) * ouKernelDensity t x₀ y) volume :=
      integrable_prod_exp_mul_abs_mul_ouKernelDensity (n := n) (t := t) ht (a + 3) x₀
    have hconst := h_int.const_mul (M * 4 * C₁^3 * (1 + ‖x₀‖ + 1)^3 * A)
    convert hconst using 1
    ext y
    ring
  ·
    exact h_cont

end Regularization

end
end Gaussian
