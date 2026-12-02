import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Games.Projection.BlockRepetition
import Games.Rao.Edge.Statements
import Games.Rao.Edge.Paper.FixedEventProductLaw
import Games.Rao.Projection.FromEdge

/-!
# Removing the large-`n` side condition by block repetition

Rao observes after Lemma 18 that a theorem proved for all sufficiently large repetition counts
extends to every repetition count: if `G^n` had value too large, then independently playing that
strategy across `r` blocks would make `G^(r * n)` too large for sufficiently large `r`.

This file formalizes that argument with the explicit constants of `largeEnoughForRao`.  Since the
large-`n` theorem uses denominator `500000`, the block argument gives the all-`n` bound with the
conservative denominator `1000000`.
-/

namespace Games.Rao
open Probability

noncomputable section

/-- For `n > 0`, some multiple `r * n` with `r ≠ 0` satisfies `largeEnoughForRao ε`. -/
theorem exists_largeEnoughForRao_mul (ε : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, r ≠ 0 ∧ largeEnoughForRao ε (r * n) := by
  let C : ℝ := (1000000 : ℝ) * ε⁻¹ ^ 2 * log2 ((1000000 : ℝ) * ε⁻¹ ^ 2)
  rcases exists_nat_ge (C / (n : ℝ)) with ⟨r0, hr0⟩
  refine ⟨r0 + 1, Nat.succ_ne_zero r0, ?_⟩
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hmul : C ≤ (r0 : ℝ) * (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hr0 (le_of_lt hnpos)
    field_simp [hnpos.ne'] at h
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hmono : (r0 : ℝ) * (n : ℝ) ≤ ((r0 + 1 : ℕ) : ℝ) * (n : ℝ) := by
    gcongr
    exact_mod_cast Nat.le_succ r0
  have hC : C ≤ ((r0 + 1 : ℕ) : ℝ) * (n : ℝ) := le_trans hmul hmono
  simpa [largeEnoughForRao, C, Nat.cast_mul] using hC

/-- Exponent comparison for the block argument: `r · ⌊εn / 10⁶⌋ ≤ ⌊ε r n / 500000⌋`
for `ε ≥ 0`. -/
theorem raoBlockFloor_le {ε : ℝ} (hε0 : 0 ≤ ε) (r n : ℕ) :
    Nat.floor ((ε * (n : ℝ)) / 1000000) * r ≤
      Nat.floor ((ε * ((r * n : ℕ) : ℝ)) / 500000) := by
  let K : ℕ := Nat.floor ((ε * (n : ℝ)) / 1000000)
  have hargK : 0 ≤ ε * (n : ℝ) / 1000000 := by positivity
  have hK_le : (K : ℝ) ≤ ε * (n : ℝ) / 1000000 := by
    exact Nat.floor_le hargK
  have htarget_nonneg : 0 ≤ ε * ((r * n : ℕ) : ℝ) / 500000 := by positivity
  rw [Nat.le_floor_iff htarget_nonneg]
  calc
    ((K * r : ℕ) : ℝ) = (K : ℝ) * (r : ℝ) := by norm_num
    _ ≤ (ε * (n : ℝ) / 1000000) * (r : ℝ) := by
          exact mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ ≤ ε * ((r * n : ℕ) : ℝ) / 500000 := by
          have hn0 : 0 ≤ (n : ℝ) := by positivity
          have hr0 : 0 ≤ (r : ℝ) := by positivity
          norm_num [Nat.cast_mul]
          nlinarith [mul_nonneg hε0 hn0, hr0]

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Rao's Theorem 4 for edge-sampled projection games, for every repetition count: if
`0 < ε ≤ 1` and `G` has value at most `1 - ε`, then `G^n` has value at most
`(1 - ε/2)^⌊εn / 10⁶⌋`.  The proof applies the large-`n` bound to `G^(r n)` for a block count `r`
given by `exists_largeEnoughForRao_mul` and uses `val(G^n)^r ≤ val(G^(r n))`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_all_n_from_block
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 1000000) := by
  classical
  by_cases hnzero : n = 0
  · subst hnzero
    simpa using (G.parallelRepeat 0).value_le_one
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hnzero
    let b : ℝ := 1 - ε / 2
    let K : ℕ := Nat.floor ((ε * (n : ℝ)) / 1000000)
    change (G.parallelRepeat n).value ≤ b ^ K
    by_contra hnot
    have hlt : b ^ K < (G.parallelRepeat n).value := lt_of_not_ge hnot
    rcases exists_largeEnoughForRao_mul ε hnpos with ⟨r, hr_ne, hr_large⟩
    let M : ℕ := Nat.floor ((ε * ((r * n : ℕ) : ℝ)) / 500000)
    have hbase0 : 0 ≤ b := by
      dsimp [b]
      nlinarith
    have hbase1 : b ≤ 1 := by
      dsimp [b]
      nlinarith
    have hKM : K * r ≤ M := by
      dsimp [K, M]
      exact raoBlockFloor_le (le_of_lt hε0) r n
    have hanti : b ^ M ≤ b ^ (K * r) :=
      pow_le_pow_of_le_one hbase0 hbase1 hKM
    have hstrict : b ^ M < (G.parallelRepeat n).value ^ r := by
      have hpow := pow_lt_pow_left₀ hlt (pow_nonneg hbase0 K) hr_ne
      exact lt_of_le_of_lt hanti (by simpa [pow_mul] using hpow)
    have hblock := G.parallelRepeat_value_pow_le_parallelRepeat_mul_value r n
    have hupper : (G.parallelRepeat (r * n)).value ≤ b ^ M := by
      dsimp [M, b]
      exact G.parallel_repetition_large_arMinus hε0 hε1 hval hr_large
    exact (not_lt_of_ge (le_trans hblock hupper)) hstrict

end

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Rao's Theorem 4 for projection games, for every `n`: value at most `1 - ε` with
`0 < ε ≤ 1` gives `val(G^n) ≤ (1 - ε/2)^⌊εn / 10⁶⌋`.  Obtained from the edge-sampled version
through the canonical edge presentation `G.toEdge`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_all_n_from_edge_block
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 1000000) := by
  simpa using
    EdgeProjectionGame.parallel_repetition_all_n_from_block
      (G := G.toEdge) (ε := ε) n hε0 hε1 (by simpa using hval)

end

section

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Rao's Theorem 4 for unique games, for every `n`: value at most `1 - ε` with `0 < ε ≤ 1`
gives `val(G^n) ≤ (1 - ε/2)^⌊εn / 10⁶⌋`. -/
theorem _root_.Games.UniqueGame.parallel_repetition_all_n_from_edge_block
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 1000000) := by
  simpa [UniqueGame.value] using
    ProjectionGame.parallel_repetition_all_n_from_edge_block
      (G := G.toProjectionGame) (ε := ε) n hε0 hε1
      (by simpa [UniqueGame.value] using hval)

end

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Rao's Theorem 4 for edge-sampled unique games, for every `n`: value at most `1 - ε` with
`0 < ε ≤ 1` gives `val(G^n) ≤ (1 - ε/2)^⌊εn / 10⁶⌋`. -/
theorem _root_.Games.EdgeUniqueGame.parallel_repetition_all_n_from_block
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 1000000) := by
  simpa [EdgeUniqueGame.value] using
    EdgeProjectionGame.parallel_repetition_all_n_from_block
      (G := G.toEdgeProjectionGame) (ε := ε) n hε0 hε1
      (by simpa [EdgeUniqueGame.value] using hval)

end

end

end Games.Rao
