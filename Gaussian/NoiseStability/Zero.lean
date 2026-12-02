import Gaussian.NoiseOp.Basic

/-!
# The noise operator at `ρ = 0`

`U_0 f` is the constant `E[f]`.
-/

namespace Gaussian
/-- At ρ = 0 (complete noise), the operator gives the global mean. -/
lemma gaussianNoiseOp_zero (n : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gaussianNoiseOp n 0 f x = _root_.gaussianMean n f := by
  unfold gaussianNoiseOp _root_.gaussianMean
  simp only [zero_pow two_ne_zero, sub_zero, Real.sqrt_one, one_mul, zero_mul, zero_add]
end Gaussian
