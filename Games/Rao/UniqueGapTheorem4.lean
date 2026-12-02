import Games.Rao.Edge.UniqueGap
import Games.Rao.Soundness.Theorem4

/-!
# Unique-game gap amplification from Rao's Theorem 4

This file derives unique-game gap amplification from the all-`n` form of Rao's Theorem 4,
`val(G^n) ≤ (1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋` for every `n` when `val(G) ≤ 1 - ε`, together
with the completeness bound `val(G^n) ≥ 1 - nη` when `val(G) ≥ 1 - η`.  Unlike
`Games.Rao.UniqueGap`, no `largeEnoughForRao` hypothesis appears on the soundness side.  The
results are stated for unique games and edge-sampled unique games.
-/

namespace Games.Rao

noncomputable section

section
open Games.UniqueGame

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Gap statement for repeated unique games: if `ε > 0` and `1 - η ≤ val(G) ≤ 1 - ε`, then
`1 - nη ≤ val(G^n) ≤ (1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋`. -/
theorem _root_.Games.UniqueGame.repeat_gap_theorem4
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {η ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hyes : 1 - η ≤ G.value)
    (hno : G.value ≤ 1 - ε) :
    1 - (n : ℝ) * η ≤ (G.parallelRepeat n).value ∧
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) := by
  constructor
  · exact G.one_sub_nat_mul_le_parallelRepeat_value' n hyes
  · exact G.parallel_repetition_theorem4_explicit n hε0 hno

/-- Repetition with a fixed count `n` as a gap reduction: if `nη ≤ ρ`, `ε > 0` and
`(1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋ ≤ δ`, then `val(G) ≥ 1 - η` implies `val(G^n) ≥ 1 - ρ`,
and `val(G) ≤ 1 - ε` implies `val(G^n) ≤ δ`. -/
theorem _root_.Games.UniqueGame.repeat_reduction_correct_theorem4
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {η ε ρ δ : ℝ} {n : ℕ}
    (hηsmall : (n : ℝ) * η ≤ ρ)
    (hε0 : 0 < ε)
    (hn_sound :
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤ δ) :
    (1 - η ≤ G.value →
      1 - ρ ≤ (G.parallelRepeat n).value) ∧
    (G.value ≤ 1 - ε →
      (G.parallelRepeat n).value ≤ δ) := by
  constructor
  · intro hyes
    have hlower := G.one_sub_nat_mul_le_parallelRepeat_value' n hyes
    linarith
  · intro hno
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hno) hn_sound

/-- For `0 < ε ≤ 1` and `δ > 0` there is `n` with
`(1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋ ≤ δ`. -/
theorem _root_.Games.UniqueGame.exists_repetition_count_soundness_theorem4
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤ δ :=
  exists_raoTheorem4_pow_le hε0 hε1 hδ0

/-- For `0 < ε ≤ 1`, `ρ > 0` and `δ > 0` there are `n` and `η > 0` with `nη ≤ ρ` and
`(1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋ ≤ δ`. -/
theorem _root_.Games.UniqueGame.exists_repetition_params_for_gap_amplification_theorem4
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ, ∃ η : ℝ,
      0 < η ∧
      (n : ℝ) * η ≤ ρ ∧
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤ δ := by
  rcases exists_repetition_count_soundness_theorem4 hε0 hε1 hδ0 with
    ⟨n, hn_sound⟩
  refine ⟨n, ρ / ((n : ℝ) + 1), ?_, ?_, hn_sound⟩
  · positivity
  · have hden_pos : 0 < (n : ℝ) + 1 := by positivity
    calc
      (n : ℝ) * (ρ / ((n : ℝ) + 1))
          = ρ * ((n : ℝ) / ((n : ℝ) + 1)) := by
            ring
      _ ≤ ρ * 1 := by
            exact mul_le_mul_of_nonneg_left
              (by
                rw [div_le_one hden_pos]
                linarith)
              (le_of_lt hρ0)
      _ = ρ := by
            ring

/-- Unique-game gap amplification from Theorem 4: for `0 < ε ≤ 1`, `ρ > 0` and `δ > 0` there
are `n` and `η > 0` such that every unique game `G` on the given types satisfies
`val(G) ≥ 1 - η → val(G^n) ≥ 1 - ρ` and `val(G) ≤ 1 - ε → val(G^n) ≤ δ`. -/
theorem _root_.Games.UniqueGame.exists_repeat_gap_amplification_theorem4
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ, ∃ η : ℝ,
      0 < η ∧
      ∀ G : UniqueGame X Y S,
        (1 - η ≤ G.value →
          1 - ρ ≤ (G.parallelRepeat n).value) ∧
        (G.value ≤ 1 - ε →
          (G.parallelRepeat n).value ≤ δ) := by
  rcases exists_repetition_params_for_gap_amplification_theorem4
      hε0 hε1 hρ0 hδ0 with
    ⟨n, η, hη0, hηsmall, hn_sound⟩
  refine ⟨n, η, hη0, ?_⟩
  intro G
  exact G.repeat_reduction_correct_theorem4 hηsmall hε0 hn_sound

end

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Gap statement for repeated edge-sampled unique games: if `ε > 0` and
`1 - η ≤ val(G) ≤ 1 - ε`, then `1 - nη ≤ val(G^n) ≤ (1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋`. -/
theorem _root_.Games.EdgeUniqueGame.repeat_gap_theorem4
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {η ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hyes : 1 - η ≤ G.value)
    (hno : G.value ≤ 1 - ε) :
    1 - (n : ℝ) * η ≤ (G.parallelRepeat n).value ∧
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) := by
  constructor
  · exact G.one_sub_nat_mul_le_parallelRepeat_value' n hyes
  · exact G.parallel_repetition_theorem4_explicit n hε0 hno

/-- Repetition with a fixed count `n` as a gap reduction for edge-sampled unique games, under the
hypotheses of `UniqueGame.repeat_reduction_correct_theorem4`. -/
theorem _root_.Games.EdgeUniqueGame.repeat_reduction_correct_theorem4
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {η ε ρ δ : ℝ} {n : ℕ}
    (hηsmall : (n : ℝ) * η ≤ ρ)
    (hε0 : 0 < ε)
    (hn_sound :
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤ δ) :
    (1 - η ≤ G.value →
      1 - ρ ≤ (G.parallelRepeat n).value) ∧
    (G.value ≤ 1 - ε →
      (G.parallelRepeat n).value ≤ δ) := by
  constructor
  · intro hyes
    have hlower := G.one_sub_nat_mul_le_parallelRepeat_value' n hyes
    linarith
  · intro hno
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hno) hn_sound

/-- Gap amplification for edge-sampled unique games from Theorem 4: for `0 < ε ≤ 1`, `ρ > 0`
and `δ > 0` there are `n` and `η > 0` such that every edge-sampled unique game on the given
types satisfies `val(G) ≥ 1 - η → val(G^n) ≥ 1 - ρ` and `val(G) ≤ 1 - ε → val(G^n) ≤ δ`. -/
theorem _root_.Games.EdgeUniqueGame.exists_repeat_gap_amplification_theorem4
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ, ∃ η : ℝ,
      0 < η ∧
      ∀ G : EdgeUniqueGame X Y S E,
        (1 - η ≤ G.value →
          1 - ρ ≤ (G.parallelRepeat n).value) ∧
        (G.value ≤ 1 - ε →
          (G.parallelRepeat n).value ≤ δ) := by
  rcases UniqueGame.exists_repetition_params_for_gap_amplification_theorem4
      hε0 hε1 hρ0 hδ0 with
    ⟨n, η, hη0, hηsmall, hn_sound⟩
  refine ⟨n, η, hη0, ?_⟩
  intro G
  exact G.repeat_reduction_correct_theorem4 hηsmall hε0 hn_sound

end

end

end Games.Rao
