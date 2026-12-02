import Gaussian.CDF.Quantile
import Gaussian.Halfspace.Indicator
import Gaussian.Halfspace.Measure

/-!
# Halfspaces of prescribed Gaussian measure

For every `μ ∈ (0, 1)` there is a threshold `t` such that the halfspace indicator
`gaussianHalfspaceIndicator n hn t` has Gaussian mean `μ`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

/-- **Threshold for a given mean.** For `n > 0` and `μ ∈ (0, 1)` there is a threshold `t` such
that the halfspace indicator `gaussianHalfspaceIndicator n hn t` has Gaussian mean `μ`.

The proof takes `t = stdNormalQuantile (1 - μ)`: the halfspace has measure `1 - Φ(t)`
(`gaussianMeasure_halfspace`), and `Φ(t) = 1 - μ` by `stdNormalQuantile_spec`. -/
lemma exists_halfspace_threshold (n : ℕ) (hn : 0 < n) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ t : ℝ, gaussianMean n (gaussianHalfspaceIndicator n hn t) = μ := by
  use stdNormalQuantile (1 - μ)
  change _root_.gaussianMean n
      (gaussianHalfspaceIndicator n hn (stdNormalQuantile (1 - μ))) = μ
  rw [gaussianMeasure_halfspace]
  -- stdNormalCDF(stdNormalQuantile(1 - μ)) = 1 - μ by quantile specification
  have h1m_pos : 0 < 1 - μ := by linarith
  have h1m_lt1 : 1 - μ < 1 := by linarith
  rw [stdNormalQuantile_spec (1 - μ) h1m_pos h1m_lt1]
  ring

end Gaussian
