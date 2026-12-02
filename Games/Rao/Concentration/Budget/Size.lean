import Games.Rao.Concentration.Budget.Density

/-!
# The size condition for Rao's concentration bound

The formal main lemma requires a lower bound on the number of coordinates outside the conditioned
set. This file derives it from the paper's estimate `⌈t⌉ ≤ δ n / 4` on the prefix length: if
`k ≤ η n` then `n - k ≥ (1 - η) n`, so a lower bound on `(1 - η) n` bounds `n - k`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- If `k ≤ n` and `k ≤ η n`, then `(1 - η) n ≤ n - k`. -/
theorem nat_sub_cast_ge_one_sub_mul_of_cast_le_mul {n k : ℕ} {η : ℝ}
    (hkn : k ≤ n)
    (hk : (k : ℝ) ≤ η * (n : ℝ)) :
    (1 - η) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
  rw [Nat.cast_sub hkn]
  nlinarith

/-- If `k ≤ n`, `k ≤ η n` and `L ≤ (1 - η) n`, then `L ≤ n - k`. -/
theorem size_budget_of_fraction_remaining {n k : ℕ} {η L : ℝ}
    (hkn : k ≤ n)
    (hk : (k : ℝ) ≤ η * (n : ℝ))
    (hL : L ≤ (1 - η) * (n : ℝ)) :
    L ≤ ((n - k : ℕ) : ℝ) :=
  le_trans hL (nat_sub_cast_ge_one_sub_mul_of_cast_le_mul hkn hk)

/-- For `k = ⌈raoConcentrationTime (δ/100) n c ε⌉`, `c ≥ 1` and `0 < δ ≤ ε`: if
`(δ/4 - (δ/100)²) n ≥ 1` and `(1 - δ/4) n` is at least the size threshold
`log₂((5(δ/400)²)⁻¹) / (2(δ/400)²)` of the main lemma, then so is `n - k`. -/
theorem rao_concentration_size_global_of_time_bounds
    {n : ℕ} {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hδε : δ ≤ ε)
    (hlarge : 1 ≤ (δ / 4 - (δ / 100) ^ 2) * (n : ℝ))
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hsizeLarge :
      log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
        (1 - δ / 4) * (n : ℝ)) :
    log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
      ((n - Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℕ) : ℝ) := by
  let t : ℝ := raoConcentrationTime (δ / 100) (n : ℝ) c ε
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact raoConcentrationTime_delta_over_hundred_nonneg_of_delta_le_epsilon
      (n := n) (c := c) (ε := ε) (δ := δ) hc0 hδ hδε hbasePos
  have hceiln : Nat.ceil t ≤ n := by
    dsimp [t]
    exact ceil_raoConcentrationTime_delta_over_hundred_le_nat_of_delta_le_epsilon
      (n := n) (c := c) (ε := ε) (δ := δ) hc0 hδ hδε hbasePos
  have hdenOneDelta :
      1 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + δ / 4) :=
    raoConcentrationTime_delta_over_hundred_denominator_one_of_delta_le_epsilon
      hc hδ.le hδε hbasePos
  have hbaseEq : 1 - ε + 25 * (δ / 100) = 1 - ε + δ / 4 := by ring
  have hdenOne :
      1 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + 25 * (δ / 100)) := by
    simpa [hbaseEq] using hdenOneDelta
  have htSmall : t + 1 ≤ (δ / 4) * (n : ℝ) := by
    dsimp [t]
    exact raoConcentrationTime_delta_over_hundred_add_one_le_delta_div_four_mul_nat
      (n := n) (c := c) (ε := ε) (δ := δ) hdenOne hlarge
  have hceilSmall : (Nat.ceil t : ℝ) ≤ (δ / 4) * (n : ℝ) :=
    ceil_le_of_nonneg_add_one_le ht0 htSmall
  exact size_budget_of_fraction_remaining (n := n) (k := Nat.ceil t)
    (η := δ / 4) hceiln hceilSmall hsizeLarge

end

end Games.Rao
