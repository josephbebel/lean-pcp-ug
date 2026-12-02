import Gaussian.OU.Basic
import Gaussian.NoiseOp.Interval

/-!
# The Ornstein–Uhlenbeck semigroup preserves `[0, 1]`
-/

namespace Gaussian
/-- The Ornstein–Uhlenbeck semigroup maps `[0,1]`-valued functions to `[0,1]`-valued functions:
`P_t f x` is an average of values of `f`. -/
lemma ornsteinUhlenbeck'_range_01 {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (t : ℝ) (x : Fin n → ℝ) :
    0 ≤ ornsteinUhlenbeck' n t f x ∧ ornsteinUhlenbeck' n t f x ≤ 1 := by
  simpa [ornsteinUhlenbeck'] using gaussianNoiseOp_mem_Icc01 n (Real.exp (-t)) f hf x
end Gaussian
