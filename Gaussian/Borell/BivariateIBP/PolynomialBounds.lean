import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset

namespace Gaussian

open BigOperators Real

variable {n : ℕ}

/-!
# Polynomial growth bounds

Elementary bounds converting between polynomial-growth envelopes, such as
`(a + b‖z‖ + 1)^m ≤ (a + b + 1)^m (1 + ‖z‖^m)`.
-/

/-- `(a + b‖z‖ + 1)^m ≤ (a + b + 1)^m * (1 + ‖z‖^m)` for `a, b, m ≥ 0`. -/
lemma affine_poly_bound (a b m : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (z : Fin n → ℝ) :
    (a + b * ‖z‖ + 1) ^ m ≤ (a + b + 1) ^ m * (1 + ‖z‖ ^ m) := by
  by_cases hz : ‖z‖ ≤ 1
  · -- Case ‖z‖ ≤ 1: use (a + b*‖z‖ + 1) ≤ (a + b + 1)
    have hK_le : a + b * ‖z‖ + 1 ≤ a + b + 1 := by nlinarith [hz, hb]
    have hKpow : (a + b * ‖z‖ + 1) ^ m ≤ (a + b + 1) ^ m :=
      Real.rpow_le_rpow (by nlinarith [ha, hb, norm_nonneg z]) hK_le hm
    have hmul : (a + b + 1) ^ m ≤ (a + b + 1) ^ m * (1 + ‖z‖ ^ m) := by
      have hK0_nn : 0 ≤ (a + b + 1) ^ m := Real.rpow_nonneg (by linarith) m
      have hzpow : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
      nlinarith
    exact hKpow.trans hmul
  · -- Case ‖z‖ > 1: use (a + b*‖z‖ + 1) ≤ (a + b + 1) * ‖z‖
    have hz1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz)
    have hK_le : a + b * ‖z‖ + 1 ≤ (a + b + 1) * ‖z‖ := by nlinarith [hz1, ha, hb]
    have hKpow : (a + b * ‖z‖ + 1) ^ m ≤ ((a + b + 1) * ‖z‖) ^ m :=
      Real.rpow_le_rpow (by nlinarith [ha, hb, norm_nonneg z]) hK_le hm
    have hKpow' : ((a + b + 1) * ‖z‖) ^ m = (a + b + 1) ^ m * ‖z‖ ^ m := by
      rw [Real.mul_rpow (by linarith) (norm_nonneg z)]
    have hK_le' : (a + b * ‖z‖ + 1) ^ m ≤ (a + b + 1) ^ m * ‖z‖ ^ m := by
      nlinarith [hKpow, hKpow']
    have hmul : (a + b + 1) ^ m * ‖z‖ ^ m ≤ (a + b + 1) ^ m * (1 + ‖z‖ ^ m) := by
      have hK0_nn : 0 ≤ (a + b + 1) ^ m := Real.rpow_nonneg (by linarith) m
      have hzpow : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
      nlinarith
    exact hK_le'.trans hmul

/-- `(‖x‖ + 1)^m ≤ 2^m * (1 + ‖x‖^m)` for `m ≥ 0`. -/
lemma add_one_poly_bound (m : ℝ) (hm : 0 ≤ m) (x : Fin n → ℝ) :
    (‖x‖ + 1) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := by
  by_cases hx : ‖x‖ ≤ 1
  · have h1 : ‖x‖ + 1 ≤ 2 := by linarith
    have hpow : (‖x‖ + 1) ^ m ≤ (2 : ℝ) ^ m :=
      Real.rpow_le_rpow (by linarith [norm_nonneg x]) h1 hm
    have hmul : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := by
      have h2nn : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) m
      have hxpow : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg x) m
      nlinarith
    exact hpow.trans hmul
  · have hx1 : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx)
    have h1 : ‖x‖ + 1 ≤ 2 * ‖x‖ := by nlinarith [hx1]
    have hpow : (‖x‖ + 1) ^ m ≤ (2 * ‖x‖) ^ m :=
      Real.rpow_le_rpow (by linarith [norm_nonneg x]) h1 hm
    have hpow' : (2 * ‖x‖) ^ m = (2 : ℝ) ^ m * ‖x‖ ^ m := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg x)]
    have hmul : (2 : ℝ) ^ m * ‖x‖ ^ m ≤ (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := by
      have h2nn : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) m
      have hxpow : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg x) m
      nlinarith
    calc (‖x‖ + 1) ^ m ≤ (2 * ‖x‖) ^ m := hpow
      _ = (2 : ℝ) ^ m * ‖x‖ ^ m := hpow'
      _ ≤ (2 : ℝ) ^ m * (1 + ‖x‖ ^ m) := hmul

end Gaussian
