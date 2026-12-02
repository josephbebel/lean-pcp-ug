import Slice.Harmonic.Extension.Defs
open Finset

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

/-!
# Johnson eigenvalue bounds

For `1 ≤ d ≤ n`, the quantity `d(1 - (d-1)/n) = d(n-d+1)/n` attached to degree `d` in the
Johnson walk lies in `[1, d]` (the upper bound holds for every `d` when `0 < n`). These bounds
are used in harmonic-influence estimates.
-/

/-- For `1 ≤ d ≤ n`, the degree-`d` Johnson eigenvalue `λ_d = d(1 - (d-1)/n)` is at least 1.

Proof: `λ_d = d(n - d + 1)/n` and `d(n - d + 1) - n = (d - 1)(n - d) ≥ 0`. -/
lemma eigenval_ge_one {n : ℕ} (d : ℕ) (hd : 1 ≤ d) (hn : d ≤ n) :
    (1 : ℝ) ≤ (d : ℝ) * (1 - (d - 1) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hd hn)
  have hd_real : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hn_real : (d : ℝ) ≤ n := Nat.cast_le.mpr hn
  have h_rewrite : (d : ℝ) * (1 - (d - 1) / n) = (d * n - d * (d - 1)) / n := by
    field_simp
  rw [h_rewrite]
  rw [le_div_iff₀ hn_pos]
  have h_rhs : (d : ℝ) * n - d * (d - 1) = d * (n - d + 1) := by ring
  rw [h_rhs]
  -- d(n - d + 1) - n = (d - 1)(n - d) ≥ 0
  have h_diff : (d : ℝ) * (n - d + 1) - n = (d - 1) * (n - d) := by ring
  have h1 : (0 : ℝ) ≤ (d - 1) * (n - d) := by
    apply mul_nonneg
    · linarith  -- d - 1 ≥ 0 since d ≥ 1
    · linarith  -- n - d ≥ 0 since d ≤ n
  linarith

/-- For `0 < n`, the degree-`d` Johnson eigenvalue `d(1 - (d-1)/n)` is at most `d`. -/
lemma eigenval_le_deg {n : ℕ} (d : ℕ) (hn : 0 < n) :
    (d : ℝ) * (1 - (d - 1) / n) ≤ d := by
  -- d(1 - (d-1)/n) = d - d(d-1)/n ≤ d since d(d-1)/n ≥ 0
  by_cases hd : d = 0
  · simp [hd]
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_frac_nonneg : 0 ≤ (d - 1 : ℝ) / n := by
      apply div_nonneg _ (le_of_lt hn_pos)
      have h1 : 1 ≤ (d : ℕ) := Nat.one_le_iff_ne_zero.mpr hd
      have h2 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr h1
      linarith
    have h_sub_le_one : 1 - (d - 1 : ℝ) / n ≤ 1 := by linarith
    have h_goal : (d : ℝ) * (1 - (d - 1) / n) ≤ d * 1 := by
      apply mul_le_mul_of_nonneg_left h_sub_le_one (le_of_lt hd_pos)
    linarith

end Slice
