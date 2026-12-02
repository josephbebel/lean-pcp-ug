import Gaussian.NoiseStability.BorellDefs

namespace Gaussian

variable {n : ℕ}

/-!
# Boundedness of set and halfspace indicators

Elementary `[0,1]`-boundedness facts for the Gaussian set indicator and Gaussian halfspace
indicator.
-/

/-- Set indicator is {0,1}-valued. -/
lemma setIndicator'_indicator (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    setIndicator' A x = 0 ∨ setIndicator' A x = 1 := by
  unfold setIndicator'
  split_ifs <;> simp

/-- Set indicator is bounded in [0,1]. -/
lemma setIndicator'_bounded (A : Set (Fin n → ℝ)) (x : Fin n → ℝ) :
    0 ≤ setIndicator' A x ∧ setIndicator' A x ≤ 1 := by
  unfold setIndicator'
  split_ifs <;> norm_num

/-- Gaussian halfspace indicator (general form) is bounded. -/
lemma gaussianHalfspaceIndicator'_bounded (n : ℕ) (a : Fin n → ℝ) (b : ℝ) (x : Fin n → ℝ) :
    0 ≤ gaussianHalfspaceIndicator' n a b x ∧ gaussianHalfspaceIndicator' n a b x ≤ 1 := by
  unfold gaussianHalfspaceIndicator'
  split_ifs <;> norm_num

end Gaussian
