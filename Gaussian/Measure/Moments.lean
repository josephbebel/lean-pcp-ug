import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# First two moments of the standard Gaussian

`E[Z] = 0` and `E[Z²] = 1` for `Z ~ N(0,1)`.
-/

namespace Gaussian
/-- The first two moments of the standard Gaussian: `E[Z] = 0` and `E[Z²] = 1` for
`Z ~ N(0,1)`. -/
lemma gaussian_moments :
    ∫ x, x ∂(ProbabilityTheory.gaussianReal 0 1) = 0 ∧
    ∫ x, x^2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  constructor
  -- The mean of `N(0,1)` is `0`.
  · exact ProbabilityTheory.integral_id_gaussianReal
  · -- Since the mean is `0`, `E[Z²]` is the variance, which is `1`.
    have h_mean_zero : ∫ x, x ∂(ProbabilityTheory.gaussianReal 0 1) = 0 :=
      ProbabilityTheory.integral_id_gaussianReal
    have h_var_one : ProbabilityTheory.variance id (ProbabilityTheory.gaussianReal 0 1) = 1 :=
      ProbabilityTheory.variance_id_gaussianReal
    rw [← ProbabilityTheory.variance_of_integral_eq_zero (by exact measurable_id.aemeasurable) h_mean_zero]
    exact h_var_one
end Gaussian
