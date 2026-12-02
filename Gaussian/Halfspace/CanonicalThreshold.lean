import Gaussian.Halfspace.Indicator
import Gaussian.Halfspace.Measure
import Gaussian.Measure.Mean
import Gaussian.CDF.Quantile

/-!
# The canonical halfspace threshold

For `μ ∈ (0, 1)`, the threshold `t_μ = Φ⁻¹(1 - μ)` for which the halfspace `{x₁ ≥ t_μ}` has
Gaussian measure `μ`.
-/

namespace Gaussian
/-- The canonical halfspace threshold: for `μ ∈ (0,1)`, the number `t_μ = Φ⁻¹(1 - μ)`, so that
`γⁿ({x₁ ≥ t_μ}) = 1 - Φ(t_μ) = μ`. By symmetry of the Gaussian, `t_μ = -Φ⁻¹(μ)`. Outside `(0,1)`
it is `0`. -/
noncomputable def canonicalHalfspaceThreshold (μ : ℝ) : ℝ :=
  if 0 < μ ∧ μ < 1 then stdNormalQuantile (1 - μ) else 0

/-- For `μ ∈ (0,1)`, the halfspace `{x₁ ≥ t_μ}` has Gaussian measure `μ`: the Gaussian mean of
its indicator is `μ`. -/
lemma canonicalHalfspace_mean (n : ℕ) (hn : 0 < n) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    _root_.gaussianMean n (gaussianHalfspaceIndicator n hn (canonicalHalfspaceThreshold μ)) = μ := by
  unfold canonicalHalfspaceThreshold
  simp only [hμ0, hμ1, and_self, ite_true]
  rw [gaussianMeasure_halfspace]
  -- stdNormalCDF(stdNormalQuantile(1 - μ)) = 1 - μ by quantile specification
  have h1m_pos : 0 < 1 - μ := by linarith
  have h1m_lt1 : 1 - μ < 1 := by linarith
  rw [stdNormalQuantile_spec (1 - μ) h1m_pos h1m_lt1]
  ring
end Gaussian
