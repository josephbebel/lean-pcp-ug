import Gaussian.Bivariate.Coupling.Matrix

/-!
# Marginals of the bivariate Gaussian

Both marginals of `bivariateGaussian ρ` are standard Gaussian (the second one under
`|ρ| ≤ 1`).
-/

namespace Gaussian
/-- For every `ρ`, the first marginal of `bivariateGaussian ρ` is the standard Gaussian. -/
lemma bivariateGaussian_fst_marginal (ρ : ℝ) :
    (bivariateGaussian ρ).fst = ProbabilityTheory.gaussianReal 0 1 := by
  have h_meas : Measurable (gaussianCoupling ρ) := (gaussianCoupling ρ).measurable
  unfold bivariateGaussian
  rw [MeasureTheory.Measure.fst]
  rw [MeasureTheory.Measure.map_map measurable_fst h_meas]
  -- The first coordinate is unchanged by the coupling map
  have h_id : Prod.fst ∘ gaussianCoupling ρ = Prod.fst := by
    ext ⟨z₁, z₂⟩
    simp [gaussianCoupling_apply]
  rw [h_id]
  rw [MeasureTheory.Measure.map_fst_prod]
  simp [MeasureTheory.measure_univ]

/-- For `|ρ| ≤ 1`, including the singular endpoints `ρ = ±1`, the second marginal of
`bivariateGaussian ρ` is the standard Gaussian. -/
lemma bivariateGaussian_snd_marginal (ρ : ℝ) (hρ : |ρ| ≤ 1) :
    (bivariateGaussian ρ).snd = ProbabilityTheory.gaussianReal 0 1 := by
  rw [MeasureTheory.Measure.snd]
  change MeasureTheory.Measure.map (ContinuousLinearMap.snd ℝ ℝ ℝ) (bivariateGaussian ρ) = _
  rw [ProbabilityTheory.IsGaussian.map_eq_gaussianReal (ContinuousLinearMap.snd ℝ ℝ ℝ)]
  congr 1
  · rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_id_comm
      ProbabilityTheory.IsGaussian.integrable_id]
    rw [Gaussian.bivariateGaussian_mean]
    rfl
  · have hVar : ProbabilityTheory.variance (ContinuousLinearMap.snd ℝ ℝ ℝ)
        (bivariateGaussian ρ) = 1 := by
      rw [← ProbabilityTheory.covariance_self
        (by fun_prop : AEMeasurable (ContinuousLinearMap.snd ℝ ℝ ℝ) (bivariateGaussian ρ))]
      simpa using Gaussian.covariance_bivariateGaussian_snd_snd ρ hρ
    rw [hVar]
    norm_num
end Gaussian
