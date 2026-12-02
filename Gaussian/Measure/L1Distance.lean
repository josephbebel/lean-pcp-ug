import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian `L¹` distance

The distance `∫ |f - g| dγⁿ` between real functions on `ℝⁿ`, and its nonnegativity.
-/

namespace Gaussian
/-- The Gaussian `L¹` distance `‖f - g‖_{L¹(γⁿ)} = ∫ |f(x) - g(x)| dγⁿ(x)`, where `γⁿ` is the
standard Gaussian measure on `ℝⁿ`. -/
noncomputable def gaussianL1Distance' (n : ℕ) (f g : (Fin n → ℝ) → ℝ) : ℝ :=
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  ∫ x, |f x - g x| ∂γn

/-- The Gaussian `L¹` distance is nonnegative. -/
lemma gaussianL1Distance'_nonneg (n : ℕ) (f g : (Fin n → ℝ) → ℝ) :
    0 ≤ gaussianL1Distance' n f g := by
  unfold gaussianL1Distance'
  apply MeasureTheory.integral_nonneg
  intro x
  exact abs_nonneg _

/-- Short name for `gaussianL1Distance'`. -/
noncomputable abbrev l1Dist {n : ℕ} := @gaussianL1Distance' n
end Gaussian
