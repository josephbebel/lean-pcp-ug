import Gaussian.Borell.J.Basic
import Gaussian.Bivariate.Interval
import Gaussian.NoiseStability.Basic
import Gaussian.Halfspace.Indicator
import Gaussian.Halfspace.CanonicalThreshold

/-!
# Noise stability of Gaussian halfspaces

The noise stability of the halfspace of Gaussian measure `μ` equals the Borell function value
`borelGamma ρ μ`.
-/

namespace Gaussian
/-- Noise stability of a Gaussian halfspace. For the indicator `H_t(x) = 1_{x₁ ≥ t}`,
`Stab_ρ(H_t) = P(X₁ ≥ t ∧ Y₁ ≥ t)` where `(X₁, Y₁)` is a `ρ`-correlated pair of standard
Gaussians. For `0 < ρ < 1`, `μ ∈ (0,1)` and `t = canonicalHalfspaceThreshold μ`, this equals
`borellJ μ μ ρ = borelGamma ρ μ`. -/
lemma gaussianHalfspace_noiseStability (n : ℕ) (hn : 0 < n) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    gaussianNoiseStability n ρ (gaussianHalfspaceIndicator n hn (canonicalHalfspaceThreshold μ)) =
    borelGamma ρ μ := by
  have ht : canonicalHalfspaceThreshold μ = stdNormalQuantile (1 - μ) := by
    unfold canonicalHalfspaceThreshold
    simp only [hμ0, hμ1, and_self, ite_true]
  unfold gaussianNoiseStability gaussianHalfspaceIndicator
  simp only [ht]
  set t := stdNormalQuantile (1 - μ) with ht_def
  -- `H_t(X) * H_t(Y)` is the indicator of `[t, ∞) × [t, ∞)` at the first coordinate pair
  have h_integrand : ∀ xy : Fin n → ℝ × ℝ,
      (if (xy ⟨0, hn⟩).1 ≥ t then (1 : ℝ) else 0) *
      (if (xy ⟨0, hn⟩).2 ≥ t then 1 else 0) =
      (Set.Ici t ×ˢ Set.Ici t).indicator (1 : ℝ × ℝ → ℝ) (xy ⟨0, hn⟩) := by
    intro xy
    simp only [Set.indicator, Set.mem_prod, Set.mem_Ici, Pi.one_apply, ge_iff_le]
    by_cases h1 : t ≤ (xy ⟨0, hn⟩).1 <;> by_cases h2 : t ≤ (xy ⟨0, hn⟩).2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [h_integrand]
  -- Push forward to the marginal on coordinate 0, which is `bivariateGaussian ρ`
  let i0 : Fin n := ⟨0, hn⟩
  let proj := fun xy : Fin n → ℝ × ℝ => xy i0
  have h_proj_meas : Measurable proj := measurable_pi_apply i0
  have h_ind_meas : Measurable ((Set.Ici t ×ˢ Set.Ici t).indicator (1 : ℝ × ℝ → ℝ)) :=
    Measurable.indicator measurable_const (measurableSet_Ici.prod measurableSet_Ici)
  rw [← MeasureTheory.integral_map h_proj_meas.aemeasurable h_ind_meas.aestronglyMeasurable]
  have h_prob : ∀ i : Fin n, MeasureTheory.IsProbabilityMeasure (bivariateGaussian ρ) := fun _ => inferInstance
  have h_marginal : (MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)).map proj =
      bivariateGaussian ρ := by
    rw [MeasureTheory.Measure.pi_map_eval]
    simp only [Finset.prod_eq_one (fun j _ => MeasureTheory.measure_univ), one_smul]
  rw [h_marginal]
  rw [MeasureTheory.integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  -- Reflect: `P(X ≥ t, Y ≥ t) = P(X ≤ -t, Y ≤ -t)`
  have h_abs_lt : |ρ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [hρ.1, hρ.2]
  rw [bivariateGaussian_Ici_eq_Iic ρ t]
  -- `-t = -Φ⁻¹(1 - μ) = Φ⁻¹(μ)`
  have h_neg_t : -t = stdNormalQuantile μ := by
    rw [ht_def, stdNormalQuantile_one_sub μ hμ0 hμ1]
    ring
  rw [h_neg_t]
  unfold borelGamma borellJ
  simp only [or_self, and_self]
  have h_not_ge_1 : ¬(μ ≥ 1) := by linarith
  have h_not_le_0 : ¬(μ ≤ 0) := by linarith
  simp only [h_not_le_0, h_not_ge_1, ite_false]
end Gaussian
