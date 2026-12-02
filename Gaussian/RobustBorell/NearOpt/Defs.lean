import Mathlib
import Gaussian.Measure.Range01.Distance

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-!
# Choosing a time parameter from a correlation

For `0 < ρ < 1` there is a time `t > 0` with `exp(-t) = ρ` (namely `t = -log ρ`), used in Section 6
of the one-function robust Borell argument.
-/

/-- For `0 < ρ < 1` there is `t > 0` with `exp(-t) = ρ`. -/
lemma exists_pos_time_exp_neg_eq (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    ∃ t : ℝ, 0 < t ∧ Real.exp (-t) = ρ := by
  refine ⟨-Real.log ρ, ?_, ?_⟩
  · have hlog : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
    linarith
  · simp [Real.exp_log hρ.1]

end Gaussian.RobustBorell
