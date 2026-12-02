import Mathlib.Data.Nat.Log

/-!
# Positive digit widths for bounded naturals

A width must be positive and large enough to represent every natural from
zero through a given cap. For bases at least two, the width defined below
is minimal and its predecessor power is bounded by the cap plus one.
-/

namespace Codes.Framing

/-- The smallest positive width sufficient to represent all naturals
through `s` in base `b`, for `b ≥ 2`. -/
def positiveDigitHeight (b s : ℕ) : ℕ :=
  max 1 (Nat.clog b (s + 1))

theorem positiveDigitHeight_pos (b s : ℕ) : 0 < positiveDigitHeight b s := by
  simp [positiveDigitHeight]

theorem positiveDigitHeight_le_iff {b s D : ℕ} (hb : 1 < b) :
    positiveDigitHeight b s ≤ D ↔ 1 ≤ D ∧ s + 1 ≤ b ^ D := by
  rw [positiveDigitHeight, max_le_iff, Nat.clog_le_iff_le_pow hb]

theorem succ_le_pow_positiveDigitHeight {b s : ℕ} (hb : 1 < b) :
    s + 1 ≤ b ^ positiveDigitHeight b s :=
  ((positiveDigitHeight_le_iff hb).mp le_rfl).2

theorem positiveDigitHeight_le_of_digits {b s D : ℕ} (hD : 1 ≤ D)
    (hdigits : s + 1 ≤ b ^ D) : positiveDigitHeight b s ≤ D :=
  max_le hD (Nat.clog_le_of_le_pow hdigits)

theorem pow_pred_positiveDigitHeight_lt_succ {b s : ℕ} (hb : 1 < b) (hs : 0 < s) :
    b ^ (positiveDigitHeight b s - 1) < s + 1 := by
  have hclog : 0 < Nat.clog b (s + 1) := Nat.clog_pos hb (Nat.succ_lt_succ hs)
  rw [positiveDigitHeight, max_eq_right (Nat.succ_le_of_lt hclog)]
  exact Nat.pow_pred_clog_lt_self b (Nat.succ_lt_succ hs)

theorem pow_pred_positiveDigitHeight_le_succ {b s : ℕ} (hb : 1 < b) :
    b ^ (positiveDigitHeight b s - 1) ≤ s + 1 := by
  cases s with
  | zero => simp [positiveDigitHeight, Nat.clog_one_right]
  | succ s => exact (pow_pred_positiveDigitHeight_lt_succ hb (Nat.succ_pos s)).le

end Codes.Framing
