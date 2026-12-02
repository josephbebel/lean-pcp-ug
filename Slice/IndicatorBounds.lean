import Slice.Walk

/-!
# Bounds on slice indicators

A real-valued slice indicator takes only the values `0` and `1`, so it lies in `[0, 1]`.
-/

namespace Slice

variable {n m : ℕ} [DecidableEq (Fin n)]

omit [DecidableEq (Fin n)] in
/-- A real-valued slice indicator takes only the values `0` and `1`. -/
lemma indicator_eq_zero_or_one (U : Finset (Slice n m)) (S : Slice n m) :
    indicator U S = 0 ∨ indicator U S = 1 := by
  classical
  unfold indicator
  by_cases hS : S ∈ U <;> simp [hS]

omit [DecidableEq (Fin n)] in
/-- Indicator values are bounded above by `1`. -/
lemma indicator_le_one (U : Finset (Slice n m)) (S : Slice n m) :
    indicator U S ≤ 1 := by
  rcases indicator_eq_zero_or_one U S with h | h <;> simp [h]

omit [DecidableEq (Fin n)] in
/-- Indicator values are nonnegative. -/
lemma indicator_nonneg (U : Finset (Slice n m)) (S : Slice n m) :
    0 ≤ indicator U S := by
  rcases indicator_eq_zero_or_one U S with h | h <;> simp [h]

end Slice
