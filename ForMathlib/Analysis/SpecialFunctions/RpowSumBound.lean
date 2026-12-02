import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounds for real powers of nonnegative sums

The inequality `(a + b)^m ≤ 2^m * (a^m + b^m)` for `m, a, b ≥ 0`, used in coordinate-update
estimates and polynomial growth bounds.
-/

namespace ForMathlib
/-- `(a + b)^m ≤ 2^m * (a^m + b^m)` for `m ≥ 0`, `a, b ≥ 0`. -/
lemma add_rpow_le_two_rpow_mul_add_rpow {m a b : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
  have hab : a + b ≤ (2 : ℝ) * max a b := by
    have ha' : a ≤ max a b := le_max_left _ _
    have hb' : b ≤ max a b := le_max_right _ _
    linarith
  have h1 : (a + b) ^ m ≤ ((2 : ℝ) * max a b) ^ m :=
    Real.rpow_le_rpow (by positivity) hab hm
  have h2 : ((2 : ℝ) * max a b) ^ m = (2 : ℝ) ^ m * (max a b) ^ m := by
    simpa [mul_assoc] using
      (Real.mul_rpow (show 0 ≤ (2 : ℝ) by norm_num) (by positivity : 0 ≤ max a b) (z := m))
  have h3 : (max a b) ^ m ≤ a ^ m + b ^ m := by
    by_cases h : a ≤ b
    · have hmax : max a b = b := max_eq_right h
      have ha_nonneg : 0 ≤ a ^ m := Real.rpow_nonneg ha _
      simpa [hmax] using (le_add_of_nonneg_left (a := b ^ m) (b := a ^ m) ha_nonneg)
    · have h' : b ≤ a := le_of_not_ge h
      have hmax : max a b = a := max_eq_left h'
      have hb_nonneg : 0 ≤ b ^ m := Real.rpow_nonneg hb _
      simpa [hmax] using (le_add_of_nonneg_right (a := a ^ m) (b := b ^ m) hb_nonneg)
  have h2_nonneg : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by positivity : 0 ≤ (2 : ℝ)) _
  calc
    (a + b) ^ m ≤ ((2 : ℝ) * max a b) ^ m := h1
    _ = (2 : ℝ) ^ m * (max a b) ^ m := h2
    _ ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := by
      exact mul_le_mul_of_nonneg_left h3 h2_nonneg
end ForMathlib


