import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF

/-!
# The standard normal CDF

Defines `stdNormalCDF`, the CDF `Φ` of the standard Gaussian `N(0,1)`, and records its limits
at `±∞` and the bounds `0 ≤ Φ ≤ 1`.
-/

namespace Gaussian
/-- The standard normal CDF `Φ(x) = Pr[Z ≤ x]` for `Z ~ N(0,1)`, defined as mathlib's
`ProbabilityTheory.cdf` of `gaussianReal 0 1`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x)

/-- The standard normal CDF tends to 0 at -∞. -/
lemma stdNormalCDF_tendsto_atBot : Filter.Tendsto stdNormalCDF Filter.atBot (nhds 0) :=
  ProbabilityTheory.tendsto_cdf_atBot _

/-- The standard normal CDF tends to 1 at +∞. -/
lemma stdNormalCDF_tendsto_atTop : Filter.Tendsto stdNormalCDF Filter.atTop (nhds 1) :=
  ProbabilityTheory.tendsto_cdf_atTop _

/-- The standard normal CDF is non-negative. -/
lemma stdNormalCDF_nonneg (x : ℝ) : 0 ≤ stdNormalCDF x :=
  ProbabilityTheory.cdf_nonneg _ x

/-- The standard normal CDF is at most 1. -/
lemma stdNormalCDF_le_one (x : ℝ) : stdNormalCDF x ≤ 1 :=
  ProbabilityTheory.cdf_le_one _ x
end Gaussian
