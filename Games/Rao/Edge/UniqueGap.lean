import Games.Projection.Edge.Completeness
import Games.Rao.UniqueGap

/-!
# Gap amplification for edge-unique games

This file combines the completeness bound for repeated edge-unique games (unique games whose
verifier samples a hidden edge, each prover seeing one endpoint): value at least `1 - η` gives
repeated value at least `1 - nη`, with the soundness bound of Anup Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*, for edge-sampled projection games
(`EdgeProjectionGame.parallel_repetition_large`). The result `exists_repeat_gap_amplification`
chooses `n` and `η` so that repetition maps value `≥ 1 - η` to `≥ 1 - ρ` and value `≤ 1 - ε` to
`≤ δ`.
-/

namespace Games.Rao

noncomputable section

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- If the base edge-unique game has value at least `1 - η`, then its repetition has value at
least `1 - nη`. -/
theorem _root_.Games.EdgeUniqueGame.one_sub_nat_mul_le_parallelRepeat_value
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    {η : ℝ} (n : ℕ)
    (hη1 : η ≤ 1)
    (hyes : 1 - η ≤ G.value) :
    1 - (n : ℝ) * η ≤ (G.parallelRepeat n).value := by
  have hbase_nonneg : 0 ≤ 1 - η := by linarith
  have hpow_mono : (1 - η) ^ n ≤ G.value ^ n :=
    pow_le_pow_left₀ hbase_nonneg hyes n
  exact le_trans (UniqueGame.one_sub_nat_mul_le_pow_one_sub hη1 n)
    (le_trans hpow_mono (G.value_pow_le_parallelRepeat_value n))

/-- The value of a repeated edge-unique game is nonnegative. -/
theorem _root_.Games.EdgeUniqueGame.parallelRepeat_value_nonneg
    (G : EdgeUniqueGame X Y S E) [Nonempty S] (n : ℕ) :
    0 ≤ (G.parallelRepeat n).value := by
  simpa [EdgeUniqueGame.value] using
    EdgeProjectionGame.value_nonneg (G := (G.parallelRepeat n).toEdgeProjectionGame)

/-- The bound `1 - nη ≤` repeated value of `one_sub_nat_mul_le_parallelRepeat_value`, without the
assumption `η ≤ 1` (for `η > 1` and `n ≥ 1` the left side is nonpositive). -/
theorem _root_.Games.EdgeUniqueGame.one_sub_nat_mul_le_parallelRepeat_value'
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    {η : ℝ} (n : ℕ)
    (hyes : 1 - η ≤ G.value) :
    1 - (n : ℝ) * η ≤ (G.parallelRepeat n).value := by
  by_cases hη1 : η ≤ 1
  · exact G.one_sub_nat_mul_le_parallelRepeat_value n hη1 hyes
  · have hηgt : 1 < η := lt_of_not_ge hη1
    cases n with
    | zero =>
        simpa using G.value_pow_le_parallelRepeat_value 0
    | succ k =>
        have hn_ge : (1 : ℝ) ≤ (Nat.succ k : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
        have hmul_ge : 1 ≤ (Nat.succ k : ℝ) * η :=
          one_le_mul_of_one_le_of_one_le hn_ge (le_of_lt hηgt)
        have hleft : 1 - (Nat.succ k : ℝ) * η ≤ 0 := by
          linarith
        exact le_trans hleft (G.parallelRepeat_value_nonneg (Nat.succ k))

/-- Both sides of the gap for repeated edge-unique games: if `1 - η ≤ G.value ≤ 1 - ε` with
`η ≤ 1`, `0 < ε ≤ 1` and `largeEnoughForRao ε n`, then the repeated value lies between `1 - nη`
and `(1 - ε / 2)^⌊ε n / 500000⌋`. -/
theorem _root_.Games.EdgeUniqueGame.repeat_gap
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {η ε : ℝ} {n : ℕ}
    (_hη0 : 0 ≤ η)
    (hη1 : η ≤ 1)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hyes : 1 - η ≤ G.value)
    (hno : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    1 - (n : ℝ) * η ≤ (G.parallelRepeat n).value ∧
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  constructor
  · exact G.one_sub_nat_mul_le_parallelRepeat_value n hη1 hyes
  · exact G.parallel_repetition_large hε0 hε1 hno hn

/-- Correctness of repetition with a fixed count `n` for edge-unique games: if `nη ≤ ρ`,
`0 < ε ≤ 1`, `largeEnoughForRao ε n` and `(1 - ε / 2)^⌊ε n / 500000⌋ ≤ δ`, then value at least
`1 - η` gives repeated value at least `1 - ρ`, and value at most `1 - ε` gives repeated value at
most `δ`. -/
theorem _root_.Games.EdgeUniqueGame.repeat_reduction_correct
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {η ε ρ δ : ℝ} {n : ℕ}
    (_hη0 : 0 ≤ η)
    (hηsmall : (n : ℝ) * η ≤ ρ)
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hn_large : largeEnoughForRao ε n)
    (hn_sound :
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ δ) :
    (1 - η ≤ G.value →
      1 - ρ ≤ (G.parallelRepeat n).value) ∧
    (G.value ≤ 1 - ε →
      (G.parallelRepeat n).value ≤ δ) := by
  constructor
  · intro hyes
    have hlower := G.one_sub_nat_mul_le_parallelRepeat_value' n hyes
    linarith
  · intro hno
    exact le_trans (G.parallel_repetition_large hε0 hε1 hno hn_large) hn_sound

/-- Gap amplification for edge-unique games: for `0 < ε ≤ 1`, `0 < ρ` and `0 < δ < 1` there are a
repetition count `n` and an `η > 0`, depending only on `ε`, `ρ`, `δ`, such that for every
edge-unique game `G`, value at least `1 - η` gives repeated value at least `1 - ρ`, and value at
most `1 - ε` gives repeated value at most `δ`. -/
theorem _root_.Games.EdgeUniqueGame.exists_repeat_gap_amplification
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ n : ℕ, ∃ η : ℝ,
      0 < η ∧
      ∀ G : EdgeUniqueGame X Y S E,
        (1 - η ≤ G.value →
          1 - ρ ≤ (G.parallelRepeat n).value) ∧
        (G.value ≤ 1 - ε →
          (G.parallelRepeat n).value ≤ δ) := by
  rcases UniqueGame.exists_repetition_params_for_gap_amplification
      hε0 hε1 hρ0 hδ0 hδ1 with
    ⟨n, η, hη0, hηsmall, hn_large, hn_sound⟩
  refine ⟨n, η, hη0, ?_⟩
  intro G
  exact G.repeat_reduction_correct (le_of_lt hη0) hηsmall hε0 hε1 hn_large hn_sound

end

end

end Games.Rao
