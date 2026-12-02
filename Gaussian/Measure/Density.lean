import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# One-dimensional Gaussian density

The explicit density `gaussianDensity1D μ σ² y` of `N(μ, σ²)`, with real variance parameter.
-/

namespace Gaussian
/-- The 1D Gaussian density with mean μ and variance σ². -/
noncomputable def gaussianDensity1D (μ σsq : ℝ) (y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σsq))⁻¹ * Real.exp (-(y - μ)^2 / (2 * σsq))
end Gaussian
