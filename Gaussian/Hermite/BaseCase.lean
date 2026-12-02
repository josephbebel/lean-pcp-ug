import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Gaussian.Hermite.Derivative

namespace Gaussian
open ProbabilityTheory Polynomial MeasureTheory
/-! # Base cases for Hermite integrals

The three-term recursion `h_{n+1}(x) = x h_n(x) - n h_{n-1}(x)` for the (probabilists') Hermite
polynomials `Polynomial.hermite`, and their standard Gaussian integrals for `n = 0, 1`. -/

/-- The Hermite recursion at the level of evaluation:
`h_{n+1}(x) = x · h_n(x) - n · h_{n-1}(x)` (for `n = 0` the second term vanishes). -/
theorem aeval_hermite_succ (n : ℕ) (x : ℝ) :
    aeval x (hermite (n + 1)) = x * aeval x (hermite n) - n * aeval x (hermite (n - 1)) := by
  rw [hermite_succ, map_sub, map_mul, aeval_X, Gaussian.Hermite.aeval_derivative_hermite]

/-- The integral of h_0 = 1 against standard Gaussian is 1. -/
lemma integral_hermite_zero :
    ∫ x, aeval x (hermite 0) ∂(gaussianReal 0 1) = 1 := by
  simp only [hermite_zero, map_one]
  have : (gaussianReal 0 1 : Measure ℝ).real Set.univ = 1 := probReal_univ
  rw [integral_const, smul_eq_mul, mul_one]
  exact this

/-- The integral of h_1 = x against standard Gaussian is 0. -/
lemma integral_hermite_one :
    ∫ x, aeval x (hermite 1) ∂(gaussianReal 0 1) = 0 := by
  simp only [hermite_one, aeval_X]
  exact integral_id_gaussianReal
end Gaussian
