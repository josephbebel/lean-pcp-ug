import Games.Rao.Soundness.Amplification

/-!
# Eventual soundness amplification from Rao's bound

This file strengthens the soundness amplification corollaries of
`Games.Rao.Soundness.Amplification` to eventual statements: for `0 < ε ≤ 1` and `0 < δ < 1`
there is a threshold `N` such that for every `n ≥ N`, every game of value at most `1 - ε` (on fixed
question and answer types) has `val(G^n) ≤ δ`.
-/

namespace Games.Rao

noncomputable section

/-- The explicit `largeEnoughForRao` threshold is monotone in the repetition count. -/
theorem largeEnoughForRao_mono {ε : ℝ} {N n : ℕ}
    (hN : largeEnoughForRao ε N)
    (hNn : N ≤ n) :
    largeEnoughForRao ε n := by
  exact le_trans hN (by exact_mod_cast hNn)

/-- The large-`n` bound `(1 - ε/2)^⌊εn / 500000⌋` is antitone in `n` for `0 ≤ ε ≤ 1`. -/
theorem raoFinalPow_antitone_nat {ε : ℝ} {N n : ℕ}
    (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hNn : N ≤ n) :
    (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤
      (1 - ε / 2) ^ Nat.floor ((ε * (N : ℝ)) / 500000) := by
  have hbase0 : 0 ≤ 1 - ε / 2 := by
    nlinarith
  have hbase1 : 1 - ε / 2 ≤ 1 := by
    nlinarith
  have harg : ε * (N : ℝ) / 500000 ≤ ε * (n : ℝ) / 500000 := by
    gcongr
  exact pow_le_pow_of_le_one hbase0 hbase1 (Nat.floor_mono harg)

/-- For `0 < ε ≤ 1` and `0 < δ < 1` there is `N` such that every `n ≥ N` satisfies
`largeEnoughForRao ε n` and `(1 - ε/2)^⌊εn / 500000⌋ ≤ δ`. -/
theorem exists_eventually_largeEnoughForRao_final_pow_le
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      largeEnoughForRao ε n ∧
      (1 - ε / 2) ^ Nat.floor ((ε * (n : ℝ)) / 500000) ≤ δ := by
  rcases exists_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨N, hNlarge, hNpow⟩
  refine ⟨N, ?_⟩
  intro n hNn
  constructor
  · exact largeEnoughForRao_mono hNlarge hNn
  · exact le_trans (raoFinalPow_antitone_nat (le_of_lt hε0) hε1 hNn) hNpow

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Eventual uniform soundness amplification for edge-sampled projection games: there is `N` such
that for all `n ≥ N`, every game of value at most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.EdgeProjectionGame.exists_eventually_uniform_parallelRepeat_value_le_of_value_le
    [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : EdgeProjectionGame X Y A B E,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  rcases exists_eventually_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hNn G hval
  rcases hN n hNn with ⟨hnlarge, hpow⟩
  exact le_trans (G.parallel_repetition_large_arMinus hε0 hε1 hval hnlarge) hpow

end

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Eventual uniform soundness amplification for projection games: there is `N` such that for all
`n ≥ N`, every game of value at most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.ProjectionGame.exists_eventually_uniform_parallelRepeat_value_le_of_value_le
    [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : ProjectionGame X Y A B,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  rcases exists_eventually_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hNn G hval
  rcases hN n hNn with ⟨hnlarge, hpow⟩
  exact le_trans (G.parallel_repetition_large_from_edge hε0 hε1 hval hnlarge) hpow

end

section

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Eventual uniform soundness amplification for unique games: there is `N` such that for all
`n ≥ N`, every game of value at most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.UniqueGame.exists_eventually_uniform_parallelRepeat_value_le_of_value_le
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : UniqueGame X Y S,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  rcases exists_eventually_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hNn G hval
  rcases hN n hNn with ⟨hnlarge, hpow⟩
  have hlarge := ProjectionGame.parallel_repetition_large_from_edge
    (G := G.toProjectionGame) (ε := ε) (n := n) hε0 hε1
    (by simpa [UniqueGame.value] using hval) hnlarge
  exact le_trans (by simpa [UniqueGame.value] using hlarge) hpow

end

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Eventual uniform soundness amplification for edge-sampled unique games: there is `N` such
that for all `n ≥ N`, every game of value at most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.EdgeUniqueGame.exists_eventually_uniform_parallelRepeat_value_le_of_value_le
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : EdgeUniqueGame X Y S E,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  rcases exists_eventually_largeEnoughForRao_final_pow_le hε0 hε1 hδ0 hδ1 with
    ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hNn G hval
  rcases hN n hNn with ⟨hnlarge, hpow⟩
  have hlarge := EdgeProjectionGame.parallel_repetition_large_arMinus
    (G := G.toEdgeProjectionGame) (ε := ε) (n := n) hε0 hε1
    (by simpa [EdgeUniqueGame.value] using hval) hnlarge
  exact le_trans (by simpa [EdgeUniqueGame.value] using hlarge) hpow

end

end

end Games.Rao
