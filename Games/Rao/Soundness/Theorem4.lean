import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Games.Rao.Theorem4

/-!
# Soundness amplification from Rao's Theorem 4

This file derives soundness amplification from the all-`n` form of Rao's Theorem 4
(`Games.Rao.Theorem4`): for `ε > 0` and `δ > 0` there is a repetition count `n` (and, in the
eventual forms, a threshold `N` with all `n ≥ N`) such that every game of value at most `1 - ε`
has `val(G^n) ≤ δ`.  It is stated for edge-sampled projection games, projection games, unique
games and edge-sampled unique games, for one game and uniformly over all games with the same
question and answer types.
-/

namespace Games.Rao

noncomputable section

open Filter

/-- For `0 < ε ≤ 1` and `δ > 0` there is `n` with
`(1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋ ≤ δ`. -/
theorem exists_raoTheorem4_pow_le
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤ δ := by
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
  let C : ℝ := (m : ℝ) / (raoTheorem4Alpha * ε)
  rcases exists_nat_ge C with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hcoef_pos : 0 < raoTheorem4Alpha * ε :=
    mul_pos raoTheorem4Alpha_pos hε0
  have hm_le_arg : (m : ℝ) ≤ raoTheorem4Alpha * ε * (n : ℝ) := by
    dsimp [C] at hn
    rw [div_le_iff₀ hcoef_pos] at hn
    nlinarith
  have harg_nonneg : 0 ≤ raoTheorem4Alpha * ε * (n : ℝ) := by
    positivity
  have hm_floor : m ≤ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) := by
    rw [Nat.le_floor_iff harg_nonneg]
    exact hm_le_arg
  simpa [b] using hm (Nat.floor (raoTheorem4Alpha * ε * (n : ℝ))) hm_floor

/-- For `0 < ε ≤ 1` and `δ > 0` there is `n` with
`(1 - ε/2)^(raoTheorem4RealAlpha · ε · n) ≤ δ` (real exponent). -/
theorem exists_raoTheorem4_real_pow_le
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      (1 - ε / 2) ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) ≤ δ := by
  let b : ℝ := 1 - ε / 2
  have hb0 : 0 ≤ b := by
    dsimp [b]
    nlinarith
  have hb1 : b < 1 := by
    dsimp [b]
    nlinarith
  have hb1le : b ≤ 1 := le_of_lt hb1
  have hpow_tendsto :
      Tendsto (fun m : ℕ => b ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1
  have hevent : ∀ᶠ m : ℕ in atTop, b ^ m ≤ δ :=
    hpow_tendsto.eventually (eventually_le_nhds hδ0)
  rcases eventually_atTop.mp hevent with ⟨m, hm⟩
  let C : ℝ := (m : ℝ) / (raoTheorem4RealAlpha * ε)
  rcases exists_nat_ge C with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hcoef_pos : 0 < raoTheorem4RealAlpha * ε :=
    mul_pos raoTheorem4RealAlpha_pos hε0
  have hm_le_arg : (m : ℝ) ≤ raoTheorem4RealAlpha * ε * (n : ℝ) := by
    dsimp [C] at hn
    rw [div_le_iff₀ hcoef_pos] at hn
    nlinarith
  have hpow :
      b ^ (raoTheorem4RealAlpha * ε * (n : ℝ)) ≤ b ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge' hb0 hb1le (by positivity) hm_le_arg
  have hmδ : b ^ (m : ℝ) ≤ δ := by
    rw [Real.rpow_natCast]
    exact hm m le_rfl
  exact hpow.trans hmδ

/-- The bound `(1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋` is antitone in `n` for `0 ≤ ε ≤ 1`. -/
theorem raoTheorem4_pow_antitone_nat {ε : ℝ} {N n : ℕ}
    (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1)
    (hNn : N ≤ n) :
    (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (N : ℝ)) := by
  have hbase0 : 0 ≤ 1 - ε / 2 := by
    nlinarith
  have hbase1 : 1 - ε / 2 ≤ 1 := by
    nlinarith
  have harg :
      raoTheorem4Alpha * ε * (N : ℝ) ≤ raoTheorem4Alpha * ε * (n : ℝ) := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNn : (N : ℝ) ≤ (n : ℝ))
      (mul_nonneg (le_of_lt raoTheorem4Alpha_pos) hε0)
  exact pow_le_pow_of_le_one hbase0 hbase1 (Nat.floor_mono harg)

/-- For `0 < ε ≤ 1` and `δ > 0` there is `N` such that
`(1 - ε/2)^⌊raoTheorem4Alpha · ε · n⌋ ≤ δ` for every `n ≥ N`. -/
theorem exists_eventually_raoTheorem4_pow_le
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 - ε / 2) ^ Nat.floor (raoTheorem4Alpha * ε * (n : ℝ)) ≤ δ := by
  rcases exists_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨N, hNpow⟩
  refine ⟨N, ?_⟩
  intro n hNn
  exact le_trans (raoTheorem4_pow_antitone_nat (le_of_lt hε0) hε1 hNn) hNpow

section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Soundness amplification for edge-sampled projection games: if `ε > 0`, `δ > 0` and `G` has
value at most `1 - ε`, then `val(G^n) ≤ δ` for some `n`. -/
theorem _root_.Games.EdgeProjectionGame.exists_parallelRepeat_value_le_of_value_le_theorem4
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ n : ℕ, (G.parallelRepeat n).value ≤ δ := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rcases exists_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨n, hpow⟩
  exact ⟨n, le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) hpow⟩

/-- Uniform soundness amplification for edge-sampled projection games: for `ε > 0` and `δ > 0`
there is one `n` such that every edge-sampled projection game on the given types with value at
most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.EdgeProjectionGame.exists_uniform_parallelRepeat_value_le_of_value_le_theorem4
    [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      ∀ G : EdgeProjectionGame X Y A B E,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  by_cases hε1 : ε ≤ 1
  · rcases exists_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨n, hpow⟩
    refine ⟨n, ?_⟩
    intro G hval
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) hpow
  · refine ⟨0, ?_⟩
    intro G hval
    have hv0 := G.value_nonneg
    have hεgt : 1 < ε := lt_of_not_ge hε1
    have : False := by linarith
    exact False.elim this

/-- Eventual uniform soundness amplification for edge-sampled projection games: there is `N` such
that for all `n ≥ N`, every game of value at most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.EdgeProjectionGame.exists_eventually_uniform_parallelRepeat_value_le_of_value_le_theorem4
    [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : EdgeProjectionGame X Y A B E,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  by_cases hε1 : ε ≤ 1
  · rcases exists_eventually_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hNn G hval
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) (hN n hNn)
  · refine ⟨0, ?_⟩
    intro n _hn G hval
    have hv0 := G.value_nonneg
    have hεgt : 1 < ε := lt_of_not_ge hε1
    have : False := by linarith
    exact False.elim this

end

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Soundness amplification for projection games: value at most `1 - ε` (with `ε, δ > 0`) gives
`val(G^n) ≤ δ` for some `n`. -/
theorem _root_.Games.ProjectionGame.exists_parallelRepeat_value_le_of_value_le_theorem4
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ n : ℕ, (G.parallelRepeat n).value ≤ δ := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rcases exists_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨n, hpow⟩
  exact ⟨n, le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) hpow⟩

/-- Uniform soundness amplification for projection games: one `n` works for every projection game
on the given types with value at most `1 - ε`. -/
theorem _root_.Games.ProjectionGame.exists_uniform_parallelRepeat_value_le_of_value_le_theorem4
    [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      ∀ G : ProjectionGame X Y A B,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  by_cases hε1 : ε ≤ 1
  · rcases exists_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨n, hpow⟩
    refine ⟨n, ?_⟩
    intro G hval
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) hpow
  · refine ⟨0, ?_⟩
    intro G hval
    have hv0 := G.value_nonneg
    have hεgt : 1 < ε := lt_of_not_ge hε1
    have : False := by linarith
    exact False.elim this

/-- Eventual uniform soundness amplification for projection games: there is `N` such that for all
`n ≥ N`, every game of value at most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.ProjectionGame.exists_eventually_uniform_parallelRepeat_value_le_of_value_le_theorem4
    [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : ProjectionGame X Y A B,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  by_cases hε1 : ε ≤ 1
  · rcases exists_eventually_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hNn G hval
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) (hN n hNn)
  · refine ⟨0, ?_⟩
    intro n _hn G hval
    have hv0 := G.value_nonneg
    have hεgt : 1 < ε := lt_of_not_ge hε1
    have : False := by linarith
    exact False.elim this

end

section

variable {X Y S : Type*}
variable [Fintype X] [Fintype Y] [Fintype S]

/-- Soundness amplification for unique games: value at most `1 - ε` (with `ε, δ > 0`) gives
`val(G^n) ≤ δ` for some `n`. -/
theorem _root_.Games.UniqueGame.exists_parallelRepeat_value_le_of_value_le_theorem4
    (G : UniqueGame X Y S) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ n : ℕ, (G.parallelRepeat n).value ≤ δ := by
  have hε1 : ε ≤ 1 := by
    have hv0 : 0 ≤ G.value := by
      simpa [UniqueGame.value] using ProjectionGame.value_nonneg (G := G.toProjectionGame)
    linarith
  rcases exists_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨n, hpow⟩
  exact ⟨n, le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) hpow⟩

/-- Uniform soundness amplification for unique games: one `n` works for every unique game on the
given types with value at most `1 - ε`. -/
theorem _root_.Games.UniqueGame.exists_uniform_parallelRepeat_value_le_of_value_le_theorem4
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      ∀ G : UniqueGame X Y S,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  by_cases hε1 : ε ≤ 1
  · rcases exists_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨n, hpow⟩
    refine ⟨n, ?_⟩
    intro G hval
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) hpow
  · refine ⟨0, ?_⟩
    intro G hval
    have hv0 : 0 ≤ G.value := by
      simpa [UniqueGame.value] using ProjectionGame.value_nonneg (G := G.toProjectionGame)
    have hεgt : 1 < ε := lt_of_not_ge hε1
    have : False := by linarith
    exact False.elim this

/-- Eventual uniform soundness amplification for unique games: there is `N` such that for all
`n ≥ N`, every game of value at most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.UniqueGame.exists_eventually_uniform_parallelRepeat_value_le_of_value_le_theorem4
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : UniqueGame X Y S,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  by_cases hε1 : ε ≤ 1
  · rcases exists_eventually_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hNn G hval
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) (hN n hNn)
  · refine ⟨0, ?_⟩
    intro n _hn G hval
    have hv0 : 0 ≤ G.value := by
      simpa [UniqueGame.value] using ProjectionGame.value_nonneg (G := G.toProjectionGame)
    have hεgt : 1 < ε := lt_of_not_ge hε1
    have : False := by linarith
    exact False.elim this

end

section

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- Soundness amplification for edge-sampled unique games: value at most `1 - ε` (with
`ε, δ > 0`) gives `val(G^n) ≤ δ` for some `n`. -/
theorem _root_.Games.EdgeUniqueGame.exists_parallelRepeat_value_le_of_value_le_theorem4
    (G : EdgeUniqueGame X Y S E) [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ n : ℕ, (G.parallelRepeat n).value ≤ δ := by
  have hε1 : ε ≤ 1 := by
    have hv0 : 0 ≤ G.value := by
      simpa [EdgeUniqueGame.value] using
        EdgeProjectionGame.value_nonneg (G := G.toEdgeProjectionGame)
    linarith
  rcases exists_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨n, hpow⟩
  exact ⟨n, le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) hpow⟩

/-- Uniform soundness amplification for edge-sampled unique games: one `n` works for every
edge-sampled unique game on the given types with value at most `1 - ε`. -/
theorem _root_.Games.EdgeUniqueGame.exists_uniform_parallelRepeat_value_le_of_value_le_theorem4
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ) :
    ∃ n : ℕ,
      ∀ G : EdgeUniqueGame X Y S E,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  by_cases hε1 : ε ≤ 1
  · rcases exists_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨n, hpow⟩
    refine ⟨n, ?_⟩
    intro G hval
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) hpow
  · refine ⟨0, ?_⟩
    intro G hval
    have hv0 : 0 ≤ G.value := by
      simpa [EdgeUniqueGame.value] using
        EdgeProjectionGame.value_nonneg (G := G.toEdgeProjectionGame)
    have hεgt : 1 < ε := lt_of_not_ge hε1
    have : False := by linarith
    exact False.elim this

/-- Eventual uniform soundness amplification for edge-sampled unique games: there is `N` such
that for all `n ≥ N`, every game of value at most `1 - ε` has `val(G^n) ≤ δ`. -/
theorem _root_.Games.EdgeUniqueGame.exists_eventually_uniform_parallelRepeat_value_le_of_value_le_theorem4
    [Nonempty S]
    [DecidableEq X] [DecidableEq Y] [DecidableEq S] [DecidableEq E]
    {ε δ : ℝ}
    (hε0 : 0 < ε)
    (hδ0 : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : EdgeUniqueGame X Y S E,
        G.value ≤ 1 - ε → (G.parallelRepeat n).value ≤ δ := by
  by_cases hε1 : ε ≤ 1
  · rcases exists_eventually_raoTheorem4_pow_le hε0 hε1 hδ0 with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro n hNn G hval
    exact le_trans (G.parallel_repetition_theorem4_explicit n hε0 hval) (hN n hNn)
  · refine ⟨0, ?_⟩
    intro n _hn G hval
    have hv0 : 0 ≤ G.value := by
      simpa [EdgeUniqueGame.value] using
        EdgeProjectionGame.value_nonneg (G := G.toEdgeProjectionGame)
    have hεgt : 1 < ε := lt_of_not_ge hε1
    have : False := by linarith
    exact False.elim this

end

end

end Games.Rao
