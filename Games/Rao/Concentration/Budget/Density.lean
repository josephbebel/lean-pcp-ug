import Games.Rao.Concentration.Budget.TimeBounds

/-!
# The density threshold time for Rao's concentration bound

Rao's main lemma, in the form used for the concentration bound, applies to a set `S` of
coordinates whose win event has probability at least `2^{-β² |outside S|}`. This file defines
the real time `raoDensityBudgetTime β n c a = β² n / (c + β² - log₂ a)` at which `a^t` meets that
threshold (with an extra slack term `c t`), and proves `(-log₂ a) · t ≤ β² (n - t)`, both for `t`
itself and, under a slack hypothesis, for `⌈t⌉`. The last theorem specializes to the base
`a = 1 - ε + δ / 4` and `β = δ / 400`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- The real time `t = β² n / (c + β² - log₂ a)`, the solution of
`-β²(n - t) + c t = t log₂ a`, i.e. of `2^{-β²(n-t)+tc} = a^t`. -/
def raoDensityBudgetTime (β n c a : ℝ) : ℝ :=
  β ^ 2 * n / (c + β ^ 2 - log2 a)

/-- Linear form of the defining equation for `raoDensityBudgetTime`. -/
theorem raoDensityBudgetTime_linear_identity {β n c a : ℝ}
    (hden : c + β ^ 2 - log2 a ≠ 0) :
    β ^ 2 * n = raoDensityBudgetTime β n c a * (c + β ^ 2 - log2 a) := by
  unfold raoDensityBudgetTime
  field_simp [hden]

/-- `raoDensityBudgetTime β n c a ≥ 0` when `n ≥ 0` and the denominator is positive. -/
theorem raoDensityBudgetTime_nonneg {β n c a : ℝ}
    (hn : 0 ≤ n)
    (hden : 0 < c + β ^ 2 - log2 a) :
    0 ≤ raoDensityBudgetTime β n c a := by
  unfold raoDensityBudgetTime
  exact div_nonneg (mul_nonneg (sq_nonneg β) hn) hden.le

/-- For `c ≥ 0`, `n ≥ 0` and a positive denominator, the time `t = raoDensityBudgetTime β n c a`
satisfies `(-log₂ a) · t ≤ β² (n - t)`. -/
theorem neg_log2_mul_raoDensityBudgetTime_le_beta_sq_remaining {β n c a : ℝ}
    (hc : 0 ≤ c)
    (hn : 0 ≤ n)
    (hden : 0 < c + β ^ 2 - log2 a) :
    (-log2 a) * raoDensityBudgetTime β n c a ≤
      β ^ 2 * (n - raoDensityBudgetTime β n c a) := by
  let t : ℝ := raoDensityBudgetTime β n c a
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact raoDensityBudgetTime_nonneg hn hden
  have hlin : β ^ 2 * n = t * (c + β ^ 2 - log2 a) := by
    dsimp [t]
    exact raoDensityBudgetTime_linear_identity (ne_of_gt hden)
  have hc_t : 0 ≤ c * t := mul_nonneg hc ht0
  nlinarith

/-- The bound `(-log₂ a) · k ≤ β² (n - k)` for `k = ⌈t⌉`, where `t = raoDensityBudgetTime β n c a`
and `k ≤ n`. The slack hypothesis `-log₂ a + β² ≤ c t` absorbs the rounding: since `k - t < 1`,
the extra cost `(-log₂ a + β²)(k - t)` is at most `c t`. -/
theorem raoDensityBudgetTime_ceil_log_budget_of_slack {n : ℕ} {β c a : ℝ}
    (hlogNonneg : 0 ≤ -log2 a)
    (hden : 0 < c + β ^ 2 - log2 a)
    (hceiln : Nat.ceil (raoDensityBudgetTime β (n : ℝ) c a) ≤ n)
    (hslack : -log2 a + β ^ 2 ≤ c * raoDensityBudgetTime β (n : ℝ) c a) :
    (-log2 a) * (Nat.ceil (raoDensityBudgetTime β (n : ℝ) c a) : ℝ) ≤
      β ^ 2 * ((n - Nat.ceil (raoDensityBudgetTime β (n : ℝ) c a) : ℕ) : ℝ) := by
  let t : ℝ := raoDensityBudgetTime β (n : ℝ) c a
  let k : ℕ := Nat.ceil t
  have hk_le_n : k ≤ n := by simpa [k, t] using hceiln
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact raoDensityBudgetTime_nonneg (Nat.cast_nonneg n) hden
  have hlin : β ^ 2 * (n : ℝ) = t * (c + β ^ 2 - log2 a) := by
    dsimp [t]
    exact raoDensityBudgetTime_linear_identity (ne_of_gt hden)
  have hceil_le : (k : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  have hceil_sub_le_one : (k : ℝ) - t ≤ 1 := by linarith
  have hcoef_nonneg : 0 ≤ -log2 a + β ^ 2 := by positivity
  have hslack' : (-log2 a + β ^ 2) * ((k : ℝ) - t) ≤ c * t := by
    calc
      (-log2 a + β ^ 2) * ((k : ℝ) - t) ≤ (-log2 a + β ^ 2) * 1 := by
        exact mul_le_mul_of_nonneg_left hceil_sub_le_one hcoef_nonneg
      _ = -log2 a + β ^ 2 := by ring
      _ ≤ c * t := hslack
  have htarget_real : (-log2 a) * (k : ℝ) ≤ β ^ 2 * ((n : ℝ) - (k : ℝ)) := by
    nlinarith
  have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
    rw [Nat.cast_sub hk_le_n]
  simpa [k, t, hcast] using htarget_real

/-- The rounded bound of `raoDensityBudgetTime_ceil_log_budget_of_slack` for the base
`a = 1 - ε + δ / 4` and `β = δ / 400`, with `0 ≤ δ ≤ ε`. -/
theorem raoDensityBudgetTime_delta_over_four_hundred_ceil_log_budget_of_slack
    {n : ℕ} {c ε δ : ℝ}
    (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hden : 0 < c + (δ / 400) ^ 2 - log2 (1 - ε + δ / 4))
    (hceiln :
      Nat.ceil (raoDensityBudgetTime (δ / 400) (n : ℝ) c (1 - ε + δ / 4)) ≤ n)
    (hslack :
      -log2 (1 - ε + δ / 4) + (δ / 400) ^ 2 ≤
        c * raoDensityBudgetTime (δ / 400) (n : ℝ) c (1 - ε + δ / 4)) :
    (-log2 (1 - ε + δ / 4)) *
        (Nat.ceil (raoDensityBudgetTime (δ / 400) (n : ℝ) c (1 - ε + δ / 4)) : ℝ) ≤
      (δ / 400) ^ 2 *
        ((n - Nat.ceil (raoDensityBudgetTime (δ / 400) (n : ℝ) c (1 - ε + δ / 4)) : ℕ) :
          ℝ) := by
  have hbaseLeOne : 1 - ε + δ / 4 ≤ 1 := by nlinarith
  have hlogNonneg : 0 ≤ -log2 (1 - ε + δ / 4) := by
    exact neg_nonneg.mpr (log2_nonpos_of_pos_le_one hbasePos hbaseLeOne)
  exact raoDensityBudgetTime_ceil_log_budget_of_slack
    (n := n) (β := δ / 400) (c := c) (a := 1 - ε + δ / 4)
    hlogNonneg hden hceiln hslack

end

end Games.Rao
