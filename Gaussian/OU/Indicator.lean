import Gaussian.NoiseStability.Indicator
import Gaussian.OU.Range

/-!
# Ornstein–Uhlenbeck smoothing of indicators

For every set `A` and time `t`, `P_t 1_A` takes values in `[0, 1]`.
-/

namespace Gaussian
open ForMathlib

open Real

variable {n : ℕ}

/-- Ornstein–Uhlenbeck smoothings of Gaussian indicators are `[0,1]`-valued. -/
lemma range01_ornsteinUhlenbeck'_gaussianIndicator
    (A : Set (Fin n → ℝ)) (t : ℝ) :
    ∀ x, 0 ≤ ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x ∧
      ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x ≤ 1 := by
  intro x
  exact ornsteinUhlenbeck'_range_01
    (f := gaussianIndicator (n := n) A)
    (hf := gaussianIndicator_range01 (n := n) A)
    t x

/-- `|P_t 1_A(x)| ≤ 1`. -/
lemma abs_ornsteinUhlenbeck'_gaussianIndicator_le_one
    (A : Set (Fin n → ℝ)) (t : ℝ) (x : Fin n → ℝ) :
    |ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x| ≤ 1 := by
  rcases range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) A t x with ⟨hx0, hx1⟩
  exact abs_le_one_of_zero_le_le_one hx0 hx1

end Gaussian
