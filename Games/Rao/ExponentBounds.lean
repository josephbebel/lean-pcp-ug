import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Probability.FDist.Information.RelativeEntropy

/-!
# Exponent bounds for the constants of Rao's theorem

This file proves the elementary real inequalities that fix the explicit constants in the large-`n`
parallel repetition theorem of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*: the chord bound `2^(-x) ≤ 1 - x / 2` on `[0, 1]` and its powers, and the
estimates for the stopping exponent `k = ⌊ε n / 500000⌋`, namely `n - k ≥ 19n/20` and
`ε k ≤ (ε / 200)² (n - k)`.
-/

namespace Games.Rao
open Probability

noncomputable section

/-- Base-two exponentials multiply over natural-number scaling of the exponent. -/
theorem pow2_mul_natCast (x : ℝ) (n : ℕ) :
    pow2 (x * (n : ℝ)) = pow2 x ^ n := by
  unfold pow2
  rw [Real.rpow_mul_natCast]
  norm_num

/-- The chord bound for the convex function `x ↦ 2^x`, specialized to the segment from
`0` to `-1`. -/
theorem pow2_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    pow2 (-x) ≤ 1 - x / 2 := by
  have hconv := convexOn_rpow_left (b := (2 : ℝ)) (by norm_num : (0 : ℝ) < 2)
  have h := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (sub_nonneg.mpr hx1) hx0 (by ring : (1 - x) + x = (1 : ℝ))
  calc
    pow2 (-x) ≤ 1 - x + x * (2 : ℝ) ^ (-1 : ℝ) := by
      simpa [pow2, smul_eq_mul] using h
    _ = 1 - x / 2 := by
      norm_num [Real.rpow_natCast]
      ring

/-- Natural-power version of `pow2_neg_le_one_sub_half`. -/
theorem pow2_neg_mul_natCast_le_one_sub_half_pow
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    pow2 (-(x * (n : ℝ))) ≤ (1 - x / 2) ^ n := by
  calc
    pow2 (-(x * (n : ℝ))) = pow2 ((-x) * (n : ℝ)) := by
      ring_nf
    _ = pow2 (-x) ^ n := by
      rw [pow2_mul_natCast]
    _ ≤ (1 - x / 2) ^ n := by
      exact pow_le_pow_left₀ (pow2_nonneg (-x)) (pow2_neg_le_one_sub_half hx0 hx1) n

/-- If `0 ≤ x ≤ 1` and `x n ≤ y`, then `2^(-y) ≤ (1 - x / 2)^n`. -/
theorem pow2_neg_le_one_sub_half_pow_of_natCast_mul_le
    {x y : ℝ} {n : ℕ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : x * (n : ℝ) ≤ y) :
    pow2 (-y) ≤ (1 - x / 2) ^ n := by
  calc
    pow2 (-y) ≤ pow2 (-(x * (n : ℝ))) := by
      exact pow2_le_pow2 (by linarith)
    _ ≤ (1 - x / 2) ^ n :=
      pow2_neg_mul_natCast_le_one_sub_half_pow hx0 hx1 n

/-- For `0 ≤ ε`, the stopping exponent `⌊ε n / 500000⌋` is at most `ε n / 500000`. -/
theorem raoFloor_le_mul_div {ε : ℝ} {n : ℕ} (hε0 : 0 ≤ ε) :
    ((Nat.floor ((ε * (n : ℝ)) / 500000) : ℕ) : ℝ) ≤
      (ε * (n : ℝ)) / 500000 := by
  exact Nat.floor_le (by positivity)

/-- For `0 ≤ ε ≤ 1`, at least `19n/20` coordinates remain after removing `⌊ε n / 500000⌋`. -/
theorem raoOutside_floor_lower {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (19 / 20 : ℝ) * (n : ℝ) ≤
      ((n - Nat.floor ((ε * (n : ℝ)) / 500000) : ℕ) : ℝ) := by
  let k : ℕ := Nat.floor ((ε * (n : ℝ)) / 500000)
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hk_le_real : (k : ℝ) ≤ (n : ℝ) / 500000 := by
    calc
      (k : ℝ) ≤ (ε * (n : ℝ)) / 500000 := by
        dsimp [k]
        exact Nat.floor_le (by positivity)
      _ ≤ (1 * (n : ℝ)) / 500000 := by
        gcongr
      _ = (n : ℝ) / 500000 := by
        ring
  have hk_le_n_real : (k : ℝ) ≤ (n : ℝ) := by
    calc
      (k : ℝ) ≤ (n : ℝ) / 500000 := hk_le_real
      _ ≤ (n : ℝ) := by
        nlinarith [hn0]
  have hk_le_n : k ≤ n := by
    exact_mod_cast hk_le_n_real
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    exact Nat.cast_sub hk_le_n
  have hk_twentieth : (k : ℝ) ≤ (n : ℝ) / 20 := by
    calc
      (k : ℝ) ≤ (n : ℝ) / 500000 := hk_le_real
      _ ≤ (n : ℝ) / 20 := by
        nlinarith [hn0]
  dsimp [k] at hcast
  rw [hcast]
  nlinarith [hk_twentieth]

/-- For `0 ≤ ε ≤ 1` and `k = ⌊ε n / 500000⌋`, `ε k ≤ (ε / 200)² (n - k)`. -/
theorem raoExponentBudget_le {ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε * (Nat.floor ((ε * (n : ℝ)) / 500000) : ℝ) ≤
      (ε / 200) ^ 2 *
        ((n - Nat.floor ((ε * (n : ℝ)) / 500000) : ℕ) : ℝ) := by
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hk_le := raoFloor_le_mul_div (n := n) hε0
  have hout := raoOutside_floor_lower (n := n) hε0 hε1
  have hlhs :
      ε * (Nat.floor ((ε * (n : ℝ)) / 500000) : ℝ) ≤
        ε * ((ε * (n : ℝ)) / 500000) := by
    exact mul_le_mul_of_nonneg_left hk_le hε0
  have hrhs :
      (ε / 200) ^ 2 * ((19 / 20 : ℝ) * (n : ℝ)) ≤
        (ε / 200) ^ 2 *
          ((n - Nat.floor ((ε * (n : ℝ)) / 500000) : ℕ) : ℝ) := by
    exact mul_le_mul_of_nonneg_left hout (sq_nonneg (ε / 200))
  nlinarith [hlhs, hrhs, hε0, hn0]

end

end Games.Rao
