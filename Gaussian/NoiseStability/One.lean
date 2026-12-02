import Gaussian.NoiseOp.Basic

/-!
# The noise operator at `ρ = 1`

`U_1 f = f`.
-/

namespace Gaussian
/-- At `ρ = 1` the noise operator is the identity: `U_1 f = f`. -/
lemma gaussianNoiseOp_one (n : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gaussianNoiseOp n 1 f x = f x := by
  unfold gaussianNoiseOp
  simp only [one_pow, sub_self, Real.sqrt_zero, zero_mul, add_zero]
  conv_lhs => arg 2; ext z; arg 1; ext i; rw [one_mul]
  -- The integrand is the constant `f x`, and `γⁿ` is a probability measure.
  rw [MeasureTheory.integral_const]
  simp only [MeasureTheory.probReal_univ, one_smul]
end Gaussian
