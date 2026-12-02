import Games.Rao.Edge.StatementsSharp
import Games.Rao.Soundness.AllN

/-!
# All-`n` parallel repetition bound with denominator `100000`

`Games.Rao.Soundness.AllN` turns the large-`n` denominator `500000` into an all-`n` denominator
`1000000` by block repetition.  The sharper edge bound of `Games.Rao.Edge.StatementsSharp` has
large-`n` denominator `50000`, so the same block argument gives
`val(G^n) ≤ (1 - ε/2)^⌊εn / 100000⌋` for every `n`, for edge-sampled projection games,
projection games, unique games and edge-sampled unique games.
-/

namespace Games.Rao

noncomputable section

/-- Exponent comparison for the block argument: `r · ⌊εn / 100000⌋ ≤ ⌊ε r n / 50000⌋` for
`ε ≥ 0`. -/
theorem raoSharpBlockFloor_le {ε : ℝ} (hε0 : 0 ≤ ε) (r n : ℕ) :
    Nat.floor ((ε * (n : ℝ)) / 100000) * r ≤
      Nat.floor ((ε * ((r * n : ℕ) : ℝ)) / 50000) := by
  let K : ℕ := Nat.floor ((ε * (n : ℝ)) / 100000)
  have hargK : 0 ≤ ε * (n : ℝ) / 100000 := by positivity
  have hK_le : (K : ℝ) ≤ ε * (n : ℝ) / 100000 := by
    exact Nat.floor_le hargK
  have htarget_nonneg : 0 ≤ ε * ((r * n : ℕ) : ℝ) / 50000 := by positivity
  rw [Nat.le_floor_iff htarget_nonneg]
  calc
    ((K * r : ℕ) : ℝ) = (K : ℝ) * (r : ℝ) := by norm_num
    _ ≤ (ε * (n : ℝ) / 100000) * (r : ℝ) := by
          exact mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ ≤ ε * ((r * n : ℕ) : ℝ) / 50000 := by
          have hn0 : 0 ≤ (n : ℝ) := by positivity
          have hr0 : 0 ≤ (r : ℝ) := by positivity
          norm_num [Nat.cast_mul]
          nlinarith [mul_nonneg hε0 hn0, hr0]

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Rao's Theorem 4 for edge-sampled projection games, for every `n`: value at most `1 - ε` with
`0 < ε ≤ 1` gives `val(G^n) ≤ (1 - ε/2)^⌊εn / 100000⌋`. -/
theorem _root_.Games.EdgeProjectionGame.parallel_repetition_all_n_from_block_slack
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 100000) := by
  classical
  by_cases hnzero : n = 0
  · subst hnzero
    simpa using (G.parallelRepeat 0).value_le_one
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hnzero
    let b : ℝ := 1 - ε / 2
    let K : ℕ := Nat.floor ((ε * (n : ℝ)) / 100000)
    change (G.parallelRepeat n).value ≤ b ^ K
    by_contra hnot
    have hlt : b ^ K < (G.parallelRepeat n).value := lt_of_not_ge hnot
    rcases exists_largeEnoughForRao_mul ε hnpos with ⟨r, hr_ne, hr_large⟩
    let M : ℕ := Nat.floor ((ε * ((r * n : ℕ) : ℝ)) / 50000)
    have hbase0 : 0 ≤ b := by
      dsimp [b]
      nlinarith
    have hbase1 : b ≤ 1 := by
      dsimp [b]
      nlinarith
    have hKM : K * r ≤ M := by
      dsimp [K, M]
      exact raoSharpBlockFloor_le (le_of_lt hε0) r n
    have hanti : b ^ M ≤ b ^ (K * r) :=
      pow_le_pow_of_le_one hbase0 hbase1 hKM
    have hstrict : b ^ M < (G.parallelRepeat n).value ^ r := by
      have hpow := pow_lt_pow_left₀ hlt (pow_nonneg hbase0 K) hr_ne
      exact lt_of_le_of_lt hanti (by simpa [pow_mul] using hpow)
    have hblock := G.parallelRepeat_value_pow_le_parallelRepeat_mul_value r n
    have hupper : (G.parallelRepeat (r * n)).value ≤ b ^ M := by
      dsimp [M, b]
      exact G.parallel_repetition_large_arMinus_slack hε0 hε1 hval hr_large
    exact (not_lt_of_ge (le_trans hblock hupper)) hstrict

end

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Rao's Theorem 4 for projection games, for every `n`, with denominator `100000`: value at most
`1 - ε` with `0 < ε ≤ 1` gives `val(G^n) ≤ (1 - ε/2)^⌊εn / 100000⌋`. -/
theorem _root_.Games.ProjectionGame.parallel_repetition_all_n_from_edge_block_slack
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 100000) := by
  simpa using
    EdgeProjectionGame.parallel_repetition_all_n_from_block_slack
      (G := G.toEdge) (ε := ε) n hε0 hε1 (by simpa using hval)

end

section

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Rao's Theorem 4 for unique games, for every `n`, with denominator `100000`. -/
theorem _root_.Games.UniqueGame.parallel_repetition_all_n_from_edge_block_slack
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 100000) := by
  simpa [UniqueGame.value] using
    ProjectionGame.parallel_repetition_all_n_from_edge_block_slack
      (G := G.toProjectionGame) (ε := ε) n hε0 hε1
      (by simpa [UniqueGame.value] using hval)

end

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Rao's Theorem 4 for edge-sampled unique games, for every `n`, with denominator `100000`. -/
theorem _root_.Games.EdgeUniqueGame.parallel_repetition_all_n_from_block_slack
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε : ℝ} (n : ℕ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 100000) := by
  simpa [EdgeUniqueGame.value] using
    EdgeProjectionGame.parallel_repetition_all_n_from_block_slack
      (G := G.toEdgeProjectionGame) (ε := ε) n hε0 hε1
      (by simpa [EdgeUniqueGame.value] using hval)

end

end

end Games.Rao
