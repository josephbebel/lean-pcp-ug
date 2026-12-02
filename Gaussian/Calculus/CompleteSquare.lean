import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

namespace Gaussian

open Real

/-! # Complete-square algebra for Gaussian integrals

The identity `-c z² + a z = -c (z - a/(2c))² + a²/(4c)` for `c ≠ 0`, its sign-flipped form and
its exponential form. -/

/-- Complete the square: `-c*z² + a*z = -c*(z - a/(2c))² + a²/(4c)`. -/
lemma complete_square (a c z : ℝ) (hc : c ≠ 0) :
    -c * z ^ 2 + a * z = -c * (z - a / (2 * c)) ^ 2 + a ^ 2 / (4 * c) := by
  field_simp
  ring

/-- Complete the square with positive quadratic coefficient:
`c*z² - a*z = c*(z - a/(2c))² - a²/(4c)`. -/
lemma complete_square_pos (a c z : ℝ) (hc : c ≠ 0) :
    c * z ^ 2 - a * z = c * (z - a / (2 * c)) ^ 2 - a ^ 2 / (4 * c) := by
  field_simp
  ring

/-- Exponential form of `complete_square`:
`exp(-c*z² + a*z) = exp(a²/(4c)) * exp(-c*(z - a/(2c))²)`. -/
lemma exp_complete_square (a c z : ℝ) (hc : c ≠ 0) :
    Real.exp (-c * z ^ 2 + a * z) =
      Real.exp (a ^ 2 / (4 * c)) * Real.exp (-c * (z - a / (2 * c)) ^ 2) := by
  rw [complete_square a c z hc, Real.exp_add]
  ring

end Gaussian
