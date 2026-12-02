import Mathlib.Probability.Distributions.Gaussian.Real
import Gaussian.Calculus.Arithmetic

/-!
# Simplification lemmas for the standard Gaussian density

The density `gaussianPDFReal 0 1` is nonnegative, equals `(√(2π))⁻¹ exp(-z²/2)`, and is
bounded by `(√(2π))⁻¹`.
-/

namespace Gaussian
open ProbabilityTheory

/-- The standard Gaussian PDF is nonnegative, so its absolute value equals itself. -/
lemma gaussianPDFReal_abs_eq (z : ℝ) :
    |gaussianPDFReal 0 1 z| = gaussianPDFReal 0 1 z := by
  exact abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)

/-- The standard Gaussian PDF equals `(√(2π))⁻¹ * exp(-z²/2)`. -/
lemma gaussianPDFReal_standard_eq (z : ℝ) :
    gaussianPDFReal 0 1 z = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z^2 / 2)) := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, neg_div]

/-- Upper bound: `gaussianPDFReal 0 1 z ≤ (√(2π))⁻¹`. -/
lemma gaussianPDFReal_le_inv_sqrt_two_pi (z : ℝ) :
    gaussianPDFReal 0 1 z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_standard_eq]
  have h : Real.exp (-(z^2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg z])
  calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z^2 / 2))
    _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * 1 := by
        apply mul_le_mul_of_nonneg_left h
        exact le_of_lt (inv_pos.mpr sqrt_two_pi_pos)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := by ring
end Gaussian
