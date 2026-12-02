import Games.Rao.Concentration.General.Decay
import Games.Rao.Concentration.Budget.TimeBounds

/-!
# Rao's concentration bound for arbitrary games at the floored time parameter

This file proves the concentration bound of Anup Rao, *Parallel Repetition in Projection Games and
a Concentration Bound*, for arbitrary finite games with prefix length `k = ⌊t⌋`, where
`t = raoConcentrationTime (δ/100) n c ε` is Rao's time parameter from equation (4). The arithmetic
input is `global_log_budget_floor_raoConcentrationTime`:
`(c - log₂(1 - ε + δ/4)) k ≤ (δ/100)² (n - k)`. The bound is proved for a fixed deterministic
strategy, for the best deterministic strategy, and for strategies with finite shared randomness.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Probability Games.Game

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- With `k = ⌊t⌋` for Rao's time `t = raoConcentrationTime (δ/100) n c ε` of equation (4), and
`0 ≤ c`, `0 < δ ≤ ε`, `0 < 1 - ε + δ/4`, we have `(c - log₂(1 - ε + δ/4)) k ≤ (δ/100)² (n - k)`. -/
theorem _root_.Games.Game.global_log_budget_floor_raoConcentrationTime
    {n : ℕ} {c ε δ : ℝ}
    (hc : 0 ≤ c)
    (hδ : 0 < δ)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4) :
    (c - log2 (1 - ε + δ / 4)) *
        (Nat.floor (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ) ≤
      (δ / 100) ^ 2 *
        ((n - Nat.floor (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℕ) : ℝ) := by
  let β : ℝ := δ / 100
  let a : ℝ := 1 - ε + δ / 4
  let t : ℝ := raoConcentrationTime β (n : ℝ) c ε
  let k : ℕ := Nat.floor t
  let D : ℝ := c - log2 a
  have hbaseEq : 1 - ε + 25 * β = a := by
    dsimp [β, a]
    ring
  have hdom : β ^ 2 ≤ D := by
    dsimp [β, D, a]
    exact rao_concentration_denominator_dominates_beta_sq hc hδ.le hδε hbasePos
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity : 0 < β ^ 2) hdom
  have hdenGe : β ^ 2 ≤ c + β ^ 2 - log2 (1 - ε + 25 * β) := by
    rw [hbaseEq]
    dsimp [D, a] at hdom ⊢
    nlinarith [sq_nonneg β]
  have hdenPos : 0 < c + β ^ 2 - log2 (1 - ε + 25 * β) :=
    lt_of_lt_of_le (by positivity : 0 < β ^ 2) hdenGe
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact raoConcentrationTime_nonneg (n := (n : ℝ)) (γ := β) (c := c)
      (ε := ε) (Nat.cast_nonneg n) hdenPos
  have ht_le_n : t ≤ (n : ℝ) := by
    dsimp [t]
    exact raoConcentrationTime_le_n_of_denominator_ge_gamma_sq
      (n := (n : ℝ)) (γ := β) (c := c) (ε := ε)
      (Nat.cast_nonneg n) hdenPos hdenGe
  have hk_le_n : k ≤ n := by
    dsimp [k]
    exact Nat.floor_le_of_le ht_le_n
  have hk_le_t : (k : ℝ) ≤ t := by
    dsimp [k]
    exact Nat.floor_le ht0
  have hlin0 :
      β ^ 2 * (n : ℝ) =
        t * (c + β ^ 2 - log2 (1 - ε + 25 * β)) := by
    dsimp [t]
    exact raoConcentrationTime_linear_identity (γ := β) (n := (n : ℝ)) (c := c)
      (ε := ε) (ne_of_gt hdenPos)
  have hlin : D * t = β ^ 2 * ((n : ℝ) - t) := by
    dsimp [D, a] at hlin0 ⊢
    rw [hbaseEq] at hlin0
    nlinarith
  have hleft : D * (k : ℝ) ≤ D * t :=
    mul_le_mul_of_nonneg_left hk_le_t hDpos.le
  have hright : β ^ 2 * ((n : ℝ) - t) ≤ β ^ 2 * ((n : ℝ) - (k : ℝ)) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
  calc
    (c - log2 (1 - ε + δ / 4)) *
        (Nat.floor (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ)
        = D * (k : ℝ) := by
          rfl
    _ ≤ D * t := hleft
    _ = β ^ 2 * ((n : ℝ) - t) := hlin
    _ ≤ β ^ 2 * ((n : ℝ) - (k : ℝ)) := hright
    _ = (δ / 100) ^ 2 *
        ((n - Nat.floor (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℕ) : ℝ) := by
          rw [Nat.cast_sub hk_le_n]

/-- Concentration for a fixed deterministic strategy in an arbitrary game: if `1 ≤ c`,
`0 < δ ≤ min ε 1`, the game has value at most `1 - ε`, `|A| ≤ 2^c`, and `r ≤ ⌊t⌋` for Rao's time
`t = raoConcentrationTime (δ/100) n c ε`, then `σ` wins at least `⌈(1 - ε + δ) n⌉` coordinates with
probability at most `2 (1 - (δ/2) / (1 - ε + 3δ/4))^r`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_floor_time
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ r : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c)
    (hrfloor :
      r ≤ (Nat.floor (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ)) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^ r := by
  let k : ℕ := Nat.floor (raoConcentrationTime (δ / 100) (n : ℝ) c ε)
  have hc0 : 0 ≤ c := le_trans zero_le_one hc
  have ht0 :
      0 ≤ raoConcentrationTime (δ / 100) (n : ℝ) c ε :=
    raoConcentrationTime_delta_over_hundred_nonneg_of_delta_le_epsilon
      (n := n) (c := c) (ε := ε) (δ := δ) hc0 hδ hδε hbasePos
  have hkn : k ≤ n := by
    have hceil :=
      ceil_raoConcentrationTime_delta_over_hundred_le_nat_of_delta_le_epsilon
        (n := n) (c := c) (ε := ε) (δ := δ) hc0 hδ hδε hbasePos
    have hfloor_le_n_real :
        (k : ℝ) ≤ (n : ℝ) := by
      have ht_le_n_real :
          raoConcentrationTime (δ / 100) (n : ℝ) c ε ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
      exact le_trans (by dsimp [k]; exact Nat.floor_le ht0) ht_le_n_real
    exact_mod_cast hfloor_le_n_real
  have hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ) := by
    have hdenOneDelta :
        1 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + δ / 4) :=
      raoConcentrationTime_delta_over_hundred_denominator_one_of_delta_le_epsilon
        hc hδ.le hδε hbasePos
    have hbaseEq : 1 - ε + 25 * (δ / 100) = 1 - ε + δ / 4 := by
      ring
    have hdenOne :
        1 ≤ c + (δ / 100) ^ 2 - log2 (1 - ε + 25 * (δ / 100)) := by
      simpa [hbaseEq] using hdenOneDelta
    have htSmall :
        raoConcentrationTime (δ / 100) (n : ℝ) c ε ≤ (δ / 4) * (n : ℝ) :=
      raoConcentrationTime_delta_over_hundred_le_delta_div_four_mul_n
        (n := (n : ℝ)) (c := c) (ε := ε) (δ := δ)
        (Nat.cast_nonneg n) hδ.le hδ1 hdenOne
    exact le_trans (by dsimp [k]; exact Nat.floor_le ht0) htSmall
  have hkm :
      k ≤ Nat.ceil ((1 - ε + δ) * (n : ℝ)) := by
    have htarget : (δ / 4) * (n : ℝ) ≤ (1 - ε + δ) * (n : ℝ) := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have hcoef : δ / 4 ≤ 1 - ε + δ := by
        have hv0 := G.value_nonneg
        nlinarith
      exact mul_le_mul_of_nonneg_right hcoef hn0
    have hkm_real :
        (k : ℝ) ≤ (Nat.ceil ((1 - ε + δ) * (n : ℝ)) : ℝ) :=
      le_trans hkSmall (le_trans htarget (Nat.le_ceil _))
    exact_mod_cast hkm_real
  have hm :
      (1 - ε + δ) * (n : ℝ) ≤
        (Nat.ceil ((1 - ε + δ) * (n : ℝ)) : ℝ) :=
    Nat.le_ceil _
  exact
    G.rawWinsAtLeastProb_le_two_mul_one_sub_decay_of_global_log_budget
      n σ hrfloor hkn hkm hbasePos hdenBase hm hkSmall hval hδ hA hc0
      (global_log_budget_floor_raoConcentrationTime
        (n := n) (c := c) (ε := ε) (δ := δ) hc0 hδ hδε hbasePos)

/-- The bound of `rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_floor_time` for the best
deterministic strategy. -/
theorem _root_.Games.Game.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_floor_time
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {c ε δ r : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c)
    (hrfloor :
      r ≤ (Nat.floor (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ)) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^ r := by
  exact G.rawWinsAtLeastValue_le_of_forall_strategy (by
    intro σ
    exact
      G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_floor_time
        n σ hc hδ hδ1 hδε hbasePos hdenBase hval hA hrfloor)

/-- The bound of `rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_floor_time` for a strategy
using finite shared randomness. -/
theorem _root_.Games.Game.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_floor_time
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {R : Type*} [Fintype R]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {c ε δ r : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hδε : δ ≤ ε)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hval : G.value ≤ 1 - ε)
    (hA : AnswerAlphabetBound A c)
    (hrfloor :
      r ≤ (Nat.floor (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ)) :
    (∑ r, (ρ.p r : ℝ) *
      G.rawWinsAtLeastProb n (sa r, sb r)
        (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^ r := by
  have hvalue :
      G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
        2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^ r :=
    G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_floor_time
      n hc hδ hδ1 hδε hbasePos hdenBase hval hA hrfloor
  exact le_trans
    (G.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue ρ n sa sb
      (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) hvalue

end

end

end Games.Rao
