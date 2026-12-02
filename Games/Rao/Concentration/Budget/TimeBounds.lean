import Games.Rao.Concentration.Theorem7

/-!
# Bounds on Rao's concentration time

Section 8 of Rao's paper uses the real time `t = raoConcentrationTime γ n c ε` and then samples
`⌈t⌉` coordinates. This file proves the elementary bounds on `t` the argument needs: `t ≥ 0`,
`⌈t⌉ ≤ n`, and Rao's estimate `t / n ≤ (δ/100)² ≤ δ/4` for `γ = δ / 100`, including the form
`t + 1 ≤ (δ/4) n` that survives rounding. The last theorem states Theorem 7 (with exponent
constant `1 / 20000`) with these conditions discharged.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- Base-two logarithm is nonpositive on `(0, 1]`. -/
theorem log2_nonpos_of_pos_le_one {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    log2 a ≤ 0 := by
  unfold log2
  exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos ha0.le ha1)
    (le_of_lt (Real.log_pos one_lt_two))

/-- If `c ≥ 0` and `0 < 1 - ε + 25γ ≤ 1` (the base of Lemma 31), the denominator
`c + γ² - log₂(1 - ε + 25γ)` of Rao's time formula is at least `γ²`. -/
theorem raoConcentrationTime_denominator_ge_gamma_sq {γ c ε : ℝ}
    (hc : 0 ≤ c)
    (hbasePos : 0 < 1 - ε + 25 * γ)
    (hbaseLeOne : 1 - ε + 25 * γ ≤ 1) :
    γ ^ 2 ≤ c + γ ^ 2 - log2 (1 - ε + 25 * γ) := by
  have hlog : log2 (1 - ε + 25 * γ) ≤ 0 :=
    log2_nonpos_of_pos_le_one hbasePos hbaseLeOne
  linarith

/-- `raoConcentrationTime γ n c ε ≥ 0` when `n ≥ 0` and the denominator is positive. -/
theorem raoConcentrationTime_nonneg {γ n c ε : ℝ}
    (hn : 0 ≤ n)
    (hden : 0 < c + γ ^ 2 - log2 (1 - ε + 25 * γ)) :
    0 ≤ raoConcentrationTime γ n c ε := by
  unfold raoConcentrationTime
  exact div_nonneg (mul_nonneg (sq_nonneg γ) hn) hden.le

/-- If the denominator is positive and at least `γ²`, then `raoConcentrationTime γ n c ε ≤ n`
(for `n ≥ 0`). -/
theorem raoConcentrationTime_le_n_of_denominator_ge_gamma_sq {γ n c ε : ℝ}
    (hn : 0 ≤ n)
    (hdenPos : 0 < c + γ ^ 2 - log2 (1 - ε + 25 * γ))
    (hdenGe : γ ^ 2 ≤ c + γ ^ 2 - log2 (1 - ε + 25 * γ)) :
    raoConcentrationTime γ n c ε ≤ n := by
  unfold raoConcentrationTime
  rw [div_le_iff₀ hdenPos]
  have hmul := mul_le_mul_of_nonneg_left hdenGe hn
  nlinarith

/-- Ceiling form of `raoConcentrationTime_le_n_of_denominator_ge_gamma_sq`. -/
theorem ceil_raoConcentrationTime_le_nat_of_denominator_ge_gamma_sq {n : ℕ} {γ c ε : ℝ}
    (hdenPos : 0 < c + γ ^ 2 - log2 (1 - ε + 25 * γ))
    (hdenGe : γ ^ 2 ≤ c + γ ^ 2 - log2 (1 - ε + 25 * γ)) :
    Nat.ceil (raoConcentrationTime γ (n : ℝ) c ε) ≤ n := by
  exact Nat.ceil_le.mpr
    (raoConcentrationTime_le_n_of_denominator_ge_gamma_sq (n := (n : ℝ))
      (γ := γ) (c := c) (ε := ε) (Nat.cast_nonneg n) hdenPos hdenGe)

/-- If the denominator is at least one, then `raoConcentrationTime γ n c ε ≤ γ² n`. -/
theorem raoConcentrationTime_le_gamma_sq_mul_n_of_one_le_denominator {γ n c ε : ℝ}
    (hn : 0 ≤ n)
    (hdenOne : 1 ≤ c + γ ^ 2 - log2 (1 - ε + 25 * γ)) :
    raoConcentrationTime γ n c ε ≤ γ ^ 2 * n := by
  have hnumNonneg : 0 ≤ γ ^ 2 * n := mul_nonneg (sq_nonneg γ) hn
  have hdenPos : 0 < c + γ ^ 2 - log2 (1 - ε + 25 * γ) :=
    lt_of_lt_of_le zero_lt_one hdenOne
  unfold raoConcentrationTime
  rw [div_le_iff₀ hdenPos]
  have hmul :
      γ ^ 2 * n ≤ γ ^ 2 * n * (c + γ ^ 2 - log2 (1 - ε + 25 * γ)) :=
    le_mul_of_one_le_right hnumNonneg hdenOne
  simpa [mul_assoc] using hmul

/-- `(δ/100)² ≤ δ/4` for `0 ≤ δ ≤ 1`. -/
theorem delta_over_hundred_sq_le_delta_div_four {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (δ / 100) ^ 2 ≤ δ / 4 := by
  nlinarith [sq_nonneg δ]

/-- With `c ≥ 0`, `0 ≤ δ ≤ ε` and `1 - ε + δ/4 > 0`, the denominator for `γ = δ / 100` is at
least `(δ/100)²`. -/
theorem raoConcentrationTime_delta_over_hundred_denominator_ge_sq_of_delta_le_epsilon
    {c ε δ : ℝ}
    (hc : 0 ≤ c)
    (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4) :
    (δ / 100) ^ 2 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + 25 * (δ / 100)) := by
  have hbaseEq : 1 - ε + 25 * (δ / 100) = 1 - ε + δ / 4 := by ring
  have hbaseLeOne : 1 - ε + 25 * (δ / 100) ≤ 1 := by
    rw [hbaseEq]
    nlinarith
  exact raoConcentrationTime_denominator_ge_gamma_sq hc
    (by simpa [hbaseEq] using hbasePos) hbaseLeOne

/-- For `c ≥ 1`, the denominator for `γ = δ / 100` is at least one (given `0 ≤ δ ≤ ε` and
`1 - ε + δ/4 > 0`). -/
theorem raoConcentrationTime_delta_over_hundred_denominator_one_of_delta_le_epsilon
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ0 : 0 ≤ δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4) :
    1 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + δ / 4) := by
  have hbaseLeOne : 1 - ε + δ / 4 ≤ 1 := by nlinarith
  have hlog : log2 (1 - ε + δ / 4) ≤ 0 :=
    log2_nonpos_of_pos_le_one hbasePos hbaseLeOne
  nlinarith [sq_nonneg (δ / 100)]

/-- `raoConcentrationTime (δ/100) n c ε ≥ 0` for `c ≥ 0`, `0 < δ ≤ ε` and `1 - ε + δ/4 > 0`. -/
theorem raoConcentrationTime_delta_over_hundred_nonneg_of_delta_le_epsilon
    {n : ℕ} {c ε δ : ℝ}
    (hc : 0 ≤ c)
    (hδ : 0 < δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4) :
    0 ≤ raoConcentrationTime (δ / 100) (n : ℝ) c ε := by
  have hdenGe :=
    raoConcentrationTime_delta_over_hundred_denominator_ge_sq_of_delta_le_epsilon
      hc hδ.le hδε hbasePos
  have hdenPos :
      0 < c + (δ / 100) ^ 2 - log2 (1 - ε + 25 * (δ / 100)) :=
    lt_of_lt_of_le (by positivity : 0 < (δ / 100) ^ 2) hdenGe
  exact raoConcentrationTime_nonneg (n := (n : ℝ)) (γ := δ / 100) (c := c)
    (ε := ε) (Nat.cast_nonneg n) hdenPos

/-- `⌈raoConcentrationTime (δ/100) n c ε⌉ ≤ n` for `c ≥ 0`, `0 < δ ≤ ε` and
`1 - ε + δ/4 > 0`. -/
theorem ceil_raoConcentrationTime_delta_over_hundred_le_nat_of_delta_le_epsilon
    {n : ℕ} {c ε δ : ℝ}
    (hc : 0 ≤ c)
    (hδ : 0 < δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4) :
    Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) ≤ n := by
  have hdenGe :=
    raoConcentrationTime_delta_over_hundred_denominator_ge_sq_of_delta_le_epsilon
      hc hδ.le hδε hbasePos
  have hdenPos :
      0 < c + (δ / 100) ^ 2 - log2 (1 - ε + 25 * (δ / 100)) :=
    lt_of_lt_of_le (by positivity : 0 < (δ / 100) ^ 2) hdenGe
  exact ceil_raoConcentrationTime_le_nat_of_denominator_ge_gamma_sq
    (n := n) (γ := δ / 100) (c := c) (ε := ε) hdenPos hdenGe

/-- Rao's estimate `t ≤ (δ/100)² n ≤ (δ/4) n` for `t = raoConcentrationTime (δ/100) n c ε`,
when `0 ≤ δ ≤ 1` and the denominator is at least one. -/
theorem raoConcentrationTime_delta_over_hundred_le_delta_div_four_mul_n
    {n c ε δ : ℝ}
    (hn : 0 ≤ n)
    (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (hdenOne : 1 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + 25 * (δ / 100))) :
    raoConcentrationTime (δ / 100) n c ε ≤ (δ / 4) * n := by
  have ht := raoConcentrationTime_le_gamma_sq_mul_n_of_one_le_denominator
    (γ := δ / 100) (n := n) (c := c) (ε := ε) hn hdenOne
  have hgamma : (δ / 100) ^ 2 ≤ δ / 4 :=
    delta_over_hundred_sq_le_delta_div_four hδ0 hδ1
  exact le_trans ht (mul_le_mul_of_nonneg_right hgamma hn)

/-- Rao's small-prefix estimate in the form `t + 1 ≤ (δ/4) n`, which bounds `⌈t⌉ < t + 1`. The
hypothesis `(δ/4 - (δ/100)²) n ≥ 1` supplies the extra `1`. -/
theorem raoConcentrationTime_delta_over_hundred_add_one_le_delta_div_four_mul_nat
    {n : ℕ} {c ε δ : ℝ}
    (hdenOne : 1 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + 25 * (δ / 100)))
    (hlarge : 1 ≤ (δ / 4 - (δ / 100) ^ 2) * (n : ℝ)) :
    raoConcentrationTime (δ / 100) (n : ℝ) c ε + 1 ≤ (δ / 4) * (n : ℝ) := by
  have ht := raoConcentrationTime_le_gamma_sq_mul_n_of_one_le_denominator
    (γ := δ / 100) (n := (n : ℝ)) (c := c) (ε := ε)
    (Nat.cast_nonneg n) hdenOne
  nlinarith

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Theorem 7 of Rao for `k = ⌈raoConcentrationTime (δ/100) n c ε⌉`: if the game has value at
most `1 - ε`, `c ≥ 1`, `0 < δ ≤ ε`, `1 - ε + δ/4 > 0`, `(δ/4 - (δ/100)²) n ≥ 1`, and `n - k`
satisfies the size condition and `(-log₂(1 - ε + δ/4)) k ≤ (δ/400)² (n - k)`, then
`P[at least ⌈(1 - ε + δ) n⌉ wins] ≤ 2 q^r` with `q = 1 - (δ/2) / (1 - ε + 3δ/4)` and
`r = (δ²/20000) n / (c - log₂(1 - ε + δ/4))`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_theorem7_alpha_rate_of_time_bounds
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hδε : δ ≤ ε)
    (hlarge : 1 ≤ (δ / 4 - (δ / 100) ^ 2) * (n : ℝ))
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hval : G.value ≤ 1 - ε)
    (hsizeGlobal :
      log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
        ((n - Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℕ) : ℝ))
    (hbudgetGlobal :
      (-log2 (1 - ε + δ / 4)) *
          (Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ) ≤
        (δ / 400) ^ 2 *
          ((n - Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℕ) : ℝ)) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 20000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have hdenOneDelta :
      1 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + δ / 4) :=
    raoConcentrationTime_delta_over_hundred_denominator_one_of_delta_le_epsilon
      hc hδ.le hδε hbasePos
  have hbaseEq : 1 - ε + 25 * (δ / 100) = 1 - ε + δ / 4 := by ring
  have hdenOne :
      1 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + 25 * (δ / 100)) := by
    simpa [hbaseEq] using hdenOneDelta
  exact G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_theorem7_alpha_rate
    n σ hc0 hδε
    (raoConcentrationTime_delta_over_hundred_nonneg_of_delta_le_epsilon
      (n := n) (c := c) (ε := ε) (δ := δ) hc0 hδ hδε hbasePos)
    (raoConcentrationTime_delta_over_hundred_add_one_le_delta_div_four_mul_nat
      (n := n) (c := c) (ε := ε) (δ := δ) hdenOne hlarge)
    (ceil_raoConcentrationTime_delta_over_hundred_le_nat_of_delta_le_epsilon
      (n := n) (c := c) (ε := ε) (δ := δ) hc0 hδ hδε hbasePos)
    hbasePos hdenBase hval hδ hsizeGlobal hbudgetGlobal

end

end

end Games.Rao
