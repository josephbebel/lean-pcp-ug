import Games.Rao.Concentration.Decay

/-!
# Rao's concentration exponent rate

Rao defines the time `t` by equation (4) and then observes that, for a small universal constant
`α`, the Theorem 7 exponent `r` is at most `⌈t⌉`.  This file proves that real-variable comparison
for the explicit choice `α = 1 / 20000`, in the regime `0 < δ ≤ ε` of Theorem 7.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- For `0 ≤ c`, `0 ≤ δ ≤ ε` and `0 < 1 - ε + δ / 4`, the denominator
`c - log₂(1 - ε + δ / 4)` is at least Rao's slack `(δ / 100)^2`. -/
theorem rao_concentration_denominator_dominates_beta_sq {c ε δ : ℝ}
    (hc : 0 ≤ c)
    (hδ : 0 ≤ δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4) :
    (δ / 100) ^ 2 ≤ c - log2 (1 - ε + δ / 4) := by
  let a : ℝ := 1 - ε + δ / 4
  have ha_le_one : a ≤ 1 := by
    dsimp [a]
    nlinarith
  have hlog := one_sub_sq_le_log2_inv (x := a) (by simpa [a] using hbasePos) ha_le_one
  have hbeta_le_gap : δ / 100 ≤ 1 - a := by
    dsimp [a]
    nlinarith
  have hbeta_nonneg : 0 ≤ δ / 100 := by positivity
  have hsq : (δ / 100) ^ 2 ≤ (1 - a) ^ 2 :=
    pow_le_pow_left₀ hbeta_nonneg hbeta_le_gap 2
  have hneglog : (1 - a) ^ 2 ≤ -log2 a := by
    simpa [log2_inv] using hlog
  calc
    (δ / 100) ^ 2 ≤ (1 - a) ^ 2 := hsq
    _ ≤ -log2 a := hneglog
    _ ≤ c - log2 a := by linarith
    _ = c - log2 (1 - ε + δ / 4) := by rfl

/-- If `β^2 ≤ D`, then `(β^2 / 2) n / D` (the exponent with denominator `D`) is at most
`β^2 n / (D + β^2)` (Rao's equation-(4) time with denominator `D + β^2`). -/
theorem half_beta_sq_mul_div_le_beta_sq_mul_div_add {β D n : ℝ}
    (hn : 0 ≤ n) (hD : 0 < D) (hβD : β ^ 2 ≤ D) :
    (β ^ 2 / 2) * n / D ≤ β ^ 2 * n / (D + β ^ 2) := by
  have hβ0 : 0 ≤ β ^ 2 := sq_nonneg β
  have hDadd : 0 < D + β ^ 2 := add_pos_of_pos_of_nonneg hD hβ0
  have hden : D + β ^ 2 ≤ 2 * D := by linarith
  have hright : (β ^ 2 * n) / (2 * D) ≤ β ^ 2 * n / (D + β ^ 2) := by
    exact div_le_div_of_nonneg_left (by positivity) hDadd hden
  calc
    (β ^ 2 / 2) * n / D = (β ^ 2 * n) / (2 * D) := by ring
    _ ≤ β ^ 2 * n / (D + β ^ 2) := hright

/-- With `β = δ / 100`, the real-valued Theorem 7 exponent `(β^2 / 2) n / (c - log₂(1 - ε + δ / 4))`
is at most Rao's concentration time `raoConcentrationTime (δ / 100) n c ε`. -/
theorem rao_theorem7_rate_le_concentration_time {n c ε δ : ℝ}
    (hn : 0 ≤ n)
    (hD : 0 < c - log2 (1 - ε + δ / 4))
    (hdom : (δ / 100) ^ 2 ≤ c - log2 (1 - ε + δ / 4)) :
    (((δ / 100) ^ 2) / 2) * n / (c - log2 (1 - ε + δ / 4)) ≤
      raoConcentrationTime (δ / 100) n c ε := by
  let β : ℝ := δ / 100
  let D : ℝ := c - log2 (1 - ε + δ / 4)
  have hcore : (β ^ 2 / 2) * n / D ≤ β ^ 2 * n / (D + β ^ 2) := by
    exact half_beta_sq_mul_div_le_beta_sq_mul_div_add (n := n)
      hn (by simpa [D] using hD) (by simpa [β, D] using hdom)
  have hbase : 1 - ε + 25 * β = 1 - ε + δ / 4 := by
    dsimp [β]
    ring
  have hden : D + β ^ 2 = c + β ^ 2 - log2 (1 - ε + 25 * β) := by
    dsimp [D]
    rw [hbase]
    ring
  unfold raoConcentrationTime
  rw [← hden]
  exact hcore

/-- Ceiling version of `rao_theorem7_rate_le_concentration_time`. -/
theorem rao_theorem7_rate_le_ceil_concentration_time {n : ℕ} {c ε δ : ℝ}
    (hD : 0 < c - log2 (1 - ε + δ / 4))
    (hdom : (δ / 100) ^ 2 ≤ c - log2 (1 - ε + δ / 4)) :
    (((δ / 100) ^ 2) / 2) * (n : ℝ) / (c - log2 (1 - ε + δ / 4)) ≤
      (Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ) := by
  exact le_trans
    (rao_theorem7_rate_le_concentration_time (n := (n : ℝ)) (c := c) (ε := ε) (δ := δ)
      (Nat.cast_nonneg n) hD hdom)
    (Nat.le_ceil _)

/-- The exponent bound of `rao_theorem7_rate_le_ceil_concentration_time` written with the explicit
universal constant `α = 1 / 20000`: `δ^2 / 20000 · n / (c - log₂(1 - ε + δ / 4)) ≤ ⌈t⌉`, where
`t = raoConcentrationTime (δ / 100) n c ε`. -/
theorem rao_theorem7_alpha_rate_le_ceil_concentration_time {n : ℕ} {c ε δ : ℝ}
    (hD : 0 < c - log2 (1 - ε + δ / 4))
    (hdom : (δ / 100) ^ 2 ≤ c - log2 (1 - ε + δ / 4)) :
    (δ ^ 2 / 20000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4)) ≤
      (Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ) := by
  convert rao_theorem7_rate_le_ceil_concentration_time (n := n) (c := c)
    (ε := ε) (δ := δ) hD hdom using 1
  ring

/-- In Rao's concentration regime `0 < δ ≤ ε` (with `0 ≤ c` and `0 < 1 - ε + δ / 4`), the
Theorem 7 exponent `δ^2 / 20000 · n / (c - log₂(1 - ε + δ / 4))` is at most `⌈t⌉`. -/
theorem rao_theorem7_alpha_rate_le_ceil_concentration_time_of_delta_le_epsilon
    {n : ℕ} {c ε δ : ℝ}
    (hc : 0 ≤ c)
    (hδ : 0 < δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4) :
    (δ ^ 2 / 20000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4)) ≤
      (Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ) := by
  have hdom : (δ / 100) ^ 2 ≤ c - log2 (1 - ε + δ / 4) :=
    rao_concentration_denominator_dominates_beta_sq hc hδ.le hδε hbasePos
  have hD : 0 < c - log2 (1 - ε + δ / 4) := by
    exact lt_of_lt_of_le (by positivity : 0 < (δ / 100) ^ 2) hdom
  exact rao_theorem7_alpha_rate_le_ceil_concentration_time (n := n) (c := c)
    (ε := ε) (δ := δ) hD hdom

end

end Games.Rao
