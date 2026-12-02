import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian `L²` distance and norm

The distance `(∫ (f - g)² dγⁿ)^{1/2}` and the norm `(∫ f² dγⁿ)^{1/2}` of real functions on `ℝⁿ`.
-/

namespace Gaussian
/-- The Gaussian `L²` distance `‖f - g‖_{L²(γⁿ)} = √(∫ (f(x) - g(x))² dγⁿ(x))`, where `γⁿ` is
the standard Gaussian measure on `ℝⁿ`. -/
noncomputable def gaussianL2Distance' (n : ℕ) (f g : (Fin n → ℝ) → ℝ) : ℝ :=
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  Real.sqrt (∫ x, (f x - g x)^2 ∂γn)

/-- The Gaussian `L²` norm `‖f‖_{L²(γⁿ)} = √(∫ f(x)² dγⁿ(x))`. -/
noncomputable def gaussianL2Norm (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  Real.sqrt (∫ x, (f x)^2 ∂γn)

/-- The Gaussian `L²` distance is nonnegative. -/
lemma gaussianL2Distance'_nonneg (n : ℕ) (f g : (Fin n → ℝ) → ℝ) :
    0 ≤ gaussianL2Distance' n f g := by
  unfold gaussianL2Distance'
  apply Real.sqrt_nonneg

/-- Short name for `gaussianL2Distance'`. -/
noncomputable abbrev l2Dist {n : ℕ} := @gaussianL2Distance' n
end Gaussian
