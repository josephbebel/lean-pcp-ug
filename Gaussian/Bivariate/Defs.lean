import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Basic
import Gaussian.Bivariate.Coupling.Basic

/-!
# The bivariate Gaussian law

`bivariateGaussian ρ` is the pushforward of two independent standard Gaussians by the
coupling `(z₁, z₂) ↦ (z₁, ρz₁ + √(1-ρ²)z₂)`; it is a Gaussian probability measure on `ℝ × ℝ`.
-/

namespace Gaussian
open _root_.MeasureTheory

/-- The Gaussian coupling law at parameter `ρ`: the pushforward of two independent standard
Gaussians by `gaussianCoupling ρ`.

It is defined for every real `ρ`. For `|ρ| ≤ 1` it is the standard bivariate Gaussian law with
correlation `ρ`, singular at `ρ = ±1`. For `|ρ| > 1` it is still a Gaussian probability
measure, but its second coordinate has variance `ρ²`, so it is not a standard correlated
Gaussian pair. -/
noncomputable def bivariateGaussian (ρ : ℝ) : Measure (ℝ × ℝ) :=
  ((ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1)).map
    (gaussianCoupling ρ)

/-- `bivariateGaussian ρ` is a probability measure, as the pushforward of one. -/
instance (ρ : ℝ) : IsProbabilityMeasure (bivariateGaussian ρ) := by
  unfold bivariateGaussian
  infer_instance

/-- `bivariateGaussian ρ` is a Gaussian measure for every real `ρ`. -/
instance (ρ : ℝ) : ProbabilityTheory.IsGaussian (bivariateGaussian ρ) := by
  unfold bivariateGaussian
  infer_instance
end Gaussian
