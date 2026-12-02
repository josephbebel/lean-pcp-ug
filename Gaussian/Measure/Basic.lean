import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Standard Gaussian measure on ℝⁿ

The product measure `gaussianPi n = ⊗ᵢ N(0,1)` on `Fin n → ℝ`, its probability-measure
instance, and the absence of atoms for `N(0,1)`.
-/

namespace Gaussian
open _root_.MeasureTheory ProbabilityTheory

/-- The `n`-dimensional standard Gaussian measure `γⁿ = ⊗ᵢ N(0,1)` on `Fin n → ℝ`. -/
noncomputable abbrev _root_.gaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

/-- The standard one-dimensional Gaussian measure has no singleton atoms. -/
lemma gaussianReal_std_measure_singleton (x : ℝ) :
    (gaussianReal 0 1) {x} = 0 :=
  (ProbabilityTheory.nullSingletonClass_gaussianReal
    (one_ne_zero : (1 : NNReal) ≠ 0)).measure_singleton x

/-- `gaussianPi n` is a probability measure. -/
instance : IsProbabilityMeasure (gaussianPi n) := by
  unfold gaussianPi
  infer_instance

section

/-- Namespace alias for the standard Gaussian product measure. -/
noncomputable abbrev gaussianPi := _root_.gaussianPi

end
end Gaussian
