import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Games.Projection.Completeness
import Games.Rao.Edge.Statements
import Games.Rao.Projection.FromEdge
import Games.Rao.Statements

/-!
# Unique-game gap amplification

This file combines the completeness lower bound under repetition, `val(G^n) ≥ 1 - nη` when
`val(G) ≥ 1 - η`, with the large-`n` form of Rao's soundness bound,
`val(G^n) ≤ (1 - ε/2)^⌊εn / 500000⌋` when `val(G) ≤ 1 - ε` and `largeEnoughForRao ε n`.  The main
result, `UniqueGame.exists_repeat_gap_amplification`, chooses one repetition count `n` and a
completeness parameter `η > 0` that turn a `(1 - η, 1 - ε)` gap into a `(1 - ρ, δ)` gap for all
unique games on the given types.
-/

namespace Games.Rao

noncomputable section

section
open Games.UniqueGame Probability

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Large-`n` Rao bound for unique games, via the canonical edge presentation: if `0 < ε ≤ 1`,
`G` has value at most `1 - ε` and `largeEnoughForRao ε n`, then
`val(G^n) ≤ (1 - ε/2)^⌊εn / 500000⌋`. -/
theorem _root_.Games.UniqueGame.parallel_repetition_large_from_edge
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  simpa [UniqueGame.value] using
    ProjectionGame.parallel_repetition_large_from_edge
      (G := G.toProjectionGame) (ε := ε) (n := n) hε0 hε1 hval hn

/-- Bernoulli's inequality: `1 - nη ≤ (1 - η)^n` for `η ≤ 1`. -/
theorem _root_.Games.UniqueGame.one_sub_nat_mul_le_pow_one_sub
    {η : ℝ} (hη1 : η ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * η ≤ (1 - η) ^ n := by
  have hbern := one_add_mul_le_pow (a := -η) (by linarith) n
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, mul_neg] using hbern

/-- If the base unique game has value at least `1 - η`, then its repetition has value at least
`1 - nη`. -/
theorem _root_.Games.UniqueGame.one_sub_nat_mul_le_parallelRepeat_value
    (G : UniqueGame X Y S) [Nonempty S]
    {η : ℝ} (n : ℕ)
    (hη1 : η ≤ 1)
    (hyes : 1 - η ≤ G.value) :
    1 - (n : ℝ) * η ≤ (G.parallelRepeat n).value := by
  have hbase_nonneg : 0 ≤ 1 - η := by linarith
  have hpow_mono : (1 - η) ^ n ≤ G.value ^ n :=
    pow_le_pow_left₀ hbase_nonneg hyes n
  exact le_trans (one_sub_nat_mul_le_pow_one_sub hη1 n)
    (le_trans hpow_mono (G.value_pow_le_parallelRepeat_value n))

/-- The value of a repeated unique game is nonnegative. -/
theorem _root_.Games.UniqueGame.parallelRepeat_value_nonneg
    (G : UniqueGame X Y S) [Nonempty S] (n : ℕ) :
    0 ≤ (G.parallelRepeat n).value := by
  simpa [UniqueGame.value] using
    ProjectionGame.value_nonneg (G := (G.parallelRepeat n).toProjectionGame)

/-- `val(G) ≥ 1 - η` implies `val(G^n) ≥ 1 - nη`, without the assumption `η ≤ 1`.  If `η > 1`, the
lower bound is nonpositive for `n > 0`, and the case `n = 0` follows from
`value(G)^0 ≤ value(G^0)`. -/
theorem _root_.Games.UniqueGame.one_sub_nat_mul_le_parallelRepeat_value'
    (G : UniqueGame X Y S) [Nonempty S]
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

/-- Gap statement for repeated unique games: if `0 < ε ≤ 1`, `η ≤ 1`,
`1 - η ≤ val(G) ≤ 1 - ε` and `largeEnoughForRao ε n`, then
`1 - nη ≤ val(G^n) ≤ (1 - ε/2)^⌊εn / 500000⌋`. -/
theorem _root_.Games.UniqueGame.repeat_gap
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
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
  · exact UniqueGame.parallel_repetition_large_from_edge G hε0 hε1 hno hn

/-- Repetition with a fixed count `n` as a gap reduction: if `nη ≤ ρ`, `0 < ε ≤ 1`,
`largeEnoughForRao ε n` and `(1 - ε/2)^⌊εn / 500000⌋ ≤ δ`, then `val(G) ≥ 1 - η` implies
`val(G^n) ≥ 1 - ρ`, and `val(G) ≤ 1 - ε` implies `val(G^n) ≤ δ`. -/
theorem _root_.Games.UniqueGame.repeat_reduction_correct
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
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
    exact le_trans
      (UniqueGame.parallel_repetition_large_from_edge G hε0 hε1 hno hn_large)
      hn_sound

/-- For `0 < ε ≤ 1` and `0 < δ < 1` there is `n` with `largeEnoughForRao ε n` and
`(1 - ε/2)^⌊εn / 500000⌋ ≤ δ`.  The proof picks `m` with `(1 - ε/2)^m ≤ δ` and then `n` at least
`500000 m / ε` and the `largeEnoughForRao` threshold. -/
theorem _root_.Games.UniqueGame.exists_repetition_count_soundness
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ n : ℕ,
      largeEnoughForRao ε n ∧
      (1 - ε / 2) ^
        Nat.floor ((ε * (n : ℝ)) / 500000) ≤ δ := by
  let b : ℝ := 1 - ε / 2
  have hb0 : 0 ≤ b := by
    dsimp [b]
    nlinarith
  have hb1 : b < 1 := by
    dsimp [b]
    nlinarith
  have hpow_tendsto :
      Filter.Tendsto (fun m : ℕ => b ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
  have hevent : ∀ᶠ m : ℕ in Filter.atTop, b ^ m ≤ δ :=
    hpow_tendsto.eventually (eventually_le_nhds hδ0)
  rcases Filter.eventually_atTop.mp hevent with ⟨m, hm⟩
  let C : ℝ :=
    (1000000 : ℝ) * ε⁻¹ ^ 2 * log2 ((1000000 : ℝ) * ε⁻¹ ^ 2)
  let D : ℝ := (500000 : ℝ) * (m : ℝ) / ε
  rcases exists_nat_ge (max C D) with ⟨n, hn⟩
  refine ⟨n, ?_, ?_⟩
  · have hC_le : C ≤ (n : ℝ) := le_trans (le_max_left C D) hn
    simpa [largeEnoughForRao, C, mul_assoc] using hC_le
  · have hD_le : D ≤ (n : ℝ) := le_trans (le_max_right C D) hn
    have harg_nonneg : 0 ≤ ε * (n : ℝ) / 500000 := by
      positivity
    have hm_le_arg : (m : ℝ) ≤ ε * (n : ℝ) / 500000 := by
      dsimp [D] at hD_le
      field_simp [hε0.ne'] at hD_le ⊢
      nlinarith
    have hm_floor : m ≤ Nat.floor ((ε * (n : ℝ)) / 500000) := by
      rw [Nat.le_floor_iff harg_nonneg]
      exact hm_le_arg
    simpa [b] using hm (Nat.floor ((ε * (n : ℝ)) / 500000)) hm_floor

/-- For `0 < ε ≤ 1`, `ρ > 0` and `0 < δ < 1` there are `n` and `η > 0` with `nη ≤ ρ`,
`largeEnoughForRao ε n` and `(1 - ε/2)^⌊εn / 500000⌋ ≤ δ`. -/
theorem _root_.Games.UniqueGame.exists_repetition_params_for_gap_amplification
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ n : ℕ, ∃ η : ℝ,
      0 < η ∧
      (n : ℝ) * η ≤ ρ ∧
      largeEnoughForRao ε n ∧
      (1 - ε / 2) ^
        Nat.floor ((ε * (n : ℝ)) / 500000) ≤ δ := by
  rcases exists_repetition_count_soundness hε0 hε1 hδ0 hδ1 with
    ⟨n, hn_large, hn_sound⟩
  refine ⟨n, ρ / ((n : ℝ) + 1), ?_, ?_, hn_large, hn_sound⟩
  · positivity
  · have hn_nonneg : 0 ≤ (n : ℝ) := by positivity
    have hden_pos : 0 < (n : ℝ) + 1 := by positivity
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

/-- Unique-game gap amplification: for `0 < ε ≤ 1`, `ρ > 0` and `0 < δ < 1` there are a repetition
count `n` and `η > 0` such that every unique game `G` on the given types satisfies
`val(G) ≥ 1 - η → val(G^n) ≥ 1 - ρ` and `val(G) ≤ 1 - ε → val(G^n) ≤ δ`. -/
theorem _root_.Games.UniqueGame.exists_repeat_gap_amplification
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε ρ δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hρ0 : 0 < ρ)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ n : ℕ, ∃ η : ℝ,
      0 < η ∧
      ∀ G : UniqueGame X Y S,
        (1 - η ≤ G.value →
          1 - ρ ≤ (G.parallelRepeat n).value) ∧
        (G.value ≤ 1 - ε →
          (G.parallelRepeat n).value ≤ δ) := by
  rcases exists_repetition_params_for_gap_amplification hε0 hε1 hρ0 hδ0 hδ1 with
    ⟨n, η, hη0, hηsmall, hn_large, hn_sound⟩
  refine ⟨n, η, hη0, ?_⟩
  intro G
  exact G.repeat_reduction_correct (le_of_lt hη0) hηsmall hε0 hε1 hn_large hn_sound

end

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Large-`n` Rao bound for edge-sampled unique games: if `0 < ε ≤ 1`, `G` has value at most
`1 - ε` and `largeEnoughForRao ε n`, then `val(G^n) ≤ (1 - ε/2)^⌊εn / 500000⌋`. -/
theorem _root_.Games.EdgeUniqueGame.parallel_repetition_large
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε : ℝ} {n : ℕ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hval : G.value ≤ 1 - ε)
    (hn : largeEnoughForRao ε n) :
    (G.parallelRepeat n).value ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) := by
  simpa [EdgeUniqueGame.value] using
    EdgeProjectionGame.parallel_repetition_large_arMinus
      (G := G.toEdgeProjectionGame) (ε := ε) (n := n) hε0 hε1 hval hn

end

end

end Games.Rao
