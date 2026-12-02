import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Games.Unique.Basic
import Games.Rao.Edge.Paper.FixedEventProductLaw
import Games.Rao.Projection.FromEdge

/-!
# Soundness amplification from Rao's bound

This file derives soundness amplification from the large-`n` form of Rao's Theorem 4: for
`0 < ε ≤ 1` and any target `δ ∈ (0, 1)`, there is a repetition count `n` such that every game of
value at most `1 - ε` has `n`-fold repeated value at most `δ`.  It is stated for edge-sampled
projection games, projection games, unique games and edge-sampled unique games, both for one game
and uniformly over all games with the same question and answer types.
-/

namespace Games.Rao
open Probability

noncomputable section

open Filter

/-- For `0 < ε ≤ 1` and `0 < δ < 1` there is an `n` with `largeEnoughForRao ε n` and
`(1 - ε/2)^⌊εn / 500000⌋ ≤ δ`. -/
theorem exists_largeEnoughForRao_final_pow_le
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ n : ℕ,
      largeEnoughForRao ε n ∧
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ δ := by
  let b : ℝ := 1 - ε / 2
  have hb0 : 0 ≤ b := by
    dsimp [b]
    nlinarith
  have hb1 : b < 1 := by
    dsimp [b]
    nlinarith
  have hpow_tendsto :
      Tendsto (fun m : ℕ => b ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
  have hevent : ∀ᶠ m : ℕ in atTop, b ^ m ≤ δ :=
    hpow_tendsto.eventually (eventually_le_nhds hδ0)
  rcases eventually_atTop.mp hevent with ⟨m, hm⟩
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

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Soundness amplification for edge-sampled projection games: if `0 < ε ≤ 1`, `0 < δ < 1` and
`G` has value at most `1 - ε`, some `n` with `largeEnoughForRao ε n` has
`val(G^n) ≤ δ`. -/
theorem _root_.Games.EdgeProjectionGame.exists_parallelRepeat_value_le_of_value_le
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hval : G.value ≤ 1 - ε) :
    ∃ n : ℕ, largeEnoughForRao ε n ∧ (G.parallelRepeat n).value ≤ δ := by
  rcases exists_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  exact le_trans (G.parallel_repetition_large_arMinus hε0 hε1 hval hn) hpow

/-- Uniform soundness amplification for edge-sampled projection games: for `0 < ε ≤ 1` and
`0 < δ < 1` there is one `n` such that every edge-sampled projection game on the given types with
value at most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.EdgeProjectionGame.exists_uniform_parallelRepeat_value_le_of_value_le
    [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ n : ℕ,
      largeEnoughForRao ε n ∧
      ∀ G : EdgeProjectionGame X Y A B E,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  rcases exists_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  intro G hval
  exact le_trans (G.parallel_repetition_large_arMinus hε0 hε1 hval hn) hpow

end

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Soundness amplification for projection games: value at most `1 - ε` gives some `n` with
`largeEnoughForRao ε n` and `val(G^n) ≤ δ`. -/
theorem _root_.Games.ProjectionGame.exists_parallelRepeat_value_le_of_value_le
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hval : G.value ≤ 1 - ε) :
    ∃ n : ℕ, largeEnoughForRao ε n ∧ (G.parallelRepeat n).value ≤ δ := by
  rcases exists_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  exact le_trans (G.parallel_repetition_large_from_edge hε0 hε1 hval hn) hpow

/-- Uniform soundness amplification for projection games: one `n` works for every projection game
on the given types with value at most `1 - ε`. -/
theorem _root_.Games.ProjectionGame.exists_uniform_parallelRepeat_value_le_of_value_le
    [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ n : ℕ,
      largeEnoughForRao ε n ∧
      ∀ G : ProjectionGame X Y A B,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  rcases exists_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  intro G hval
  exact le_trans (G.parallel_repetition_large_from_edge hε0 hε1 hval hn) hpow

end

section

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Soundness amplification for unique games: value at most `1 - ε` gives some `n` with
`largeEnoughForRao ε n` and `val(G^n) ≤ δ`. -/
theorem _root_.Games.UniqueGame.exists_parallelRepeat_value_le_of_value_le
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hval : G.value ≤ 1 - ε) :
    ∃ n : ℕ, largeEnoughForRao ε n ∧ (G.parallelRepeat n).value ≤ δ := by
  rcases exists_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  have hlarge := ProjectionGame.parallel_repetition_large_from_edge
    (G := G.toProjectionGame) (ε := ε) (n := n) hε0 hε1
    (by simpa [UniqueGame.value] using hval) hn
  exact le_trans (by simpa [UniqueGame.value] using hlarge) hpow

/-- Uniform soundness amplification for unique games: one `n` works for every unique game on the
given types with value at most `1 - ε`. -/
theorem _root_.Games.UniqueGame.exists_uniform_parallelRepeat_value_le_of_value_le
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ n : ℕ,
      largeEnoughForRao ε n ∧
      ∀ G : UniqueGame X Y S,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  rcases exists_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  intro G hval
  have hlarge := ProjectionGame.parallel_repetition_large_from_edge
    (G := G.toProjectionGame) (ε := ε) (n := n) hε0 hε1
    (by simpa [UniqueGame.value] using hval) hn
  exact le_trans (by simpa [UniqueGame.value] using hlarge) hpow

end

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Soundness amplification for edge-sampled unique games: value at most `1 - ε` gives some `n`
with `largeEnoughForRao ε n` and `val(G^n) ≤ δ`. -/
theorem _root_.Games.EdgeUniqueGame.exists_parallelRepeat_value_le_of_value_le
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1)
    (hval : G.value ≤ 1 - ε) :
    ∃ n : ℕ, largeEnoughForRao ε n ∧ (G.parallelRepeat n).value ≤ δ := by
  rcases exists_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  have hlarge := EdgeProjectionGame.parallel_repetition_large_arMinus
    (G := G.toEdgeProjectionGame) (ε := ε) (n := n) hε0 hε1
    (by simpa [EdgeUniqueGame.value] using hval) hn
  exact le_trans (by simpa [EdgeUniqueGame.value] using hlarge) hpow

/-- Uniform soundness amplification for edge-sampled unique games: one `n` works for every
edge-sampled unique game on the given types with value at most `1 - ε`. -/
theorem _root_.Games.EdgeUniqueGame.exists_uniform_parallelRepeat_value_le_of_value_le
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ n : ℕ,
      largeEnoughForRao ε n ∧
      ∀ G : EdgeUniqueGame X Y S E,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  rcases exists_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨n, hn, hpow⟩
  refine ⟨n, hn, ?_⟩
  intro G hval
  have hlarge := EdgeProjectionGame.parallel_repetition_large_arMinus
    (G := G.toEdgeProjectionGame) (ε := ε) (n := n) hε0 hε1
    (by simpa [EdgeUniqueGame.value] using hval) hn
  exact le_trans (by simpa [EdgeUniqueGame.value] using hlarge) hpow

end

end

end Games.Rao
