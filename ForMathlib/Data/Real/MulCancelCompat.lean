import Mathlib.Basic.Real.Basic

namespace ForMathlib.Compat

/-!
# Cancellation and monotonicity of multiplication on `ℝ`

The general lemmas such as `mul_lt_mul_of_pos_left` and `le_of_mul_le_mul_left` are stated with
order typeclasses (`PosMulStrictMono`, `PosMulReflectLE`) whose instances for `ℝ` are not always
found by elaboration. These lemmas are `ℝ`-specific versions that do not go through those
typeclasses.
-/

lemma mul_le_mul_of_nonneg_left_real {a b c : ℝ} (ha : 0 ≤ a) (hbc : b ≤ c) :
    a * b ≤ a * c := by
  exact mul_le_mul_of_nonneg_left hbc ha

lemma mul_lt_mul_of_pos_left_real {a b c : ℝ} (ha : 0 < a) (hbc : b < c) :
    a * b < a * c := by
  -- Work with right-multiplication and use `lt_div_iff₀` to avoid `PosMulStrictMono`.
  have hbc' : b < (c * a) / a := by
    simpa [mul_div_cancel_right₀, ha.ne'] using hbc
  have : b * a < c * a := (lt_div_iff₀ ha).1 hbc'
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

lemma le_of_mul_le_mul_left_of_pos_real {a b c : ℝ} (ha : 0 < a) (h : a * b ≤ a * c) :
    b ≤ c := by
  have h' : (a * b) / a ≤ (a * c) / a := div_le_div_of_nonneg_right h ha.le
  simpa [mul_div_cancel_left₀, ha.ne'] using h'

lemma lt_of_mul_lt_mul_left_of_pos_real {a b c : ℝ} (ha : 0 < a) (h : a * b < a * c) :
    b < c := by
  have h' : (a * b) / a < (a * c) / a := div_lt_div_of_pos_right h ha
  simpa [mul_div_cancel_left₀, ha.ne'] using h'

end ForMathlib.Compat
