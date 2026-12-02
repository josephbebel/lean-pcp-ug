import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The coordinate Gaussian measure

The abbreviation `gaussianMeasureCoord n` for the standard Gaussian measure on `Fin n → ℝ`, as the
product of `n` copies of `gaussianReal 0 1`: the coordinate model of Gaussian space, in which
functions on `ℝⁿ` are written as functions of `Fin n → ℝ`.
-/

namespace Gaussian

open Real _root_.MeasureTheory

open scoped Topology

/-- The standard Gaussian measure on `Fin n → ℝ`, the product of `n` copies of
`gaussianReal 0 1`. -/
noncomputable abbrev gaussianMeasureCoord (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

end Gaussian
