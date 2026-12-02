import Games.Projection.ToGeneral
import Games.Rao.Concentration.General.Theorem7
import Games.Rao.Concentration.Projection.Defs

/-!
# Theorem 7 of Rao for projection games, from the general-game theorem

This file derives the concentration bound of Theorem 7 of Anup Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*, for projection games from the theorem for arbitrary
finite games (`raoTheorem7_general`), via `ProjectionGame.toGame`. Unlike the bound of
`Games.Rao.Concentration.Projection.Theorem7`, these statements assume the answer alphabet `A` has
size at most `2^c` and hold for every `n`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

section

variable {X Y A B R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

@[simp]
theorem _root_.Games.ProjectionGame.toGame_rawCoordinateWins
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) (i : Fin n) :
    G.toGame.rawCoordinateWins n σ q i ↔ G.rawCoordinateWins n σ q i :=
  Iff.rfl

@[simp]
theorem _root_.Games.ProjectionGame.toGame_rawWonSet
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) :
    G.toGame.rawWonSet n σ q = G.rawWonSet n σ q :=
  rfl

@[simp]
theorem _root_.Games.ProjectionGame.toGame_rawWinsAtLeastProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) :
    G.toGame.rawWinsAtLeastProb n σ m = G.rawWinsAtLeastProb n σ m :=
  rfl

@[simp]
theorem _root_.Games.ProjectionGame.toGame_rawWinsAtLeastValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (n m : ℕ) :
    G.toGame.rawWinsAtLeastValue n m = G.rawWinsAtLeastValue n m :=
  rfl

/-- Theorem 7 for a fixed deterministic strategy in a projection game, for every `n`: if `1 ≤ c`,
`0 < δ`, the game has value at most `1 - ε` and `|A| ≤ 2^c`, then `σ` wins at least
`⌈(1 - ε + δ) n⌉` coordinates with probability at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ² / 320000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastProb_theorem7_of_answer_bound
    (G : ProjectionGame X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε)
    (hA : Game.AnswerAlphabetBound A c) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  simpa using
    G.toGame.rawWinsAtLeastProb_theorem7 n σ hc hδ (by simpa using hval) hA

/-- The bound of `rawWinsAtLeastProb_theorem7_of_answer_bound` for the best deterministic
strategy. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastValue_theorem7_of_answer_bound
    (G : ProjectionGame X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε)
    (hA : Game.AnswerAlphabetBound A c) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  simpa using
    G.toGame.rawWinsAtLeastValue_theorem7 n hc hδ (by simpa using hval) hA

/-- The bound of `rawWinsAtLeastProb_theorem7_of_answer_bound` for a strategy using finite shared
randomness `ρ`. -/
theorem _root_.Games.ProjectionGame.randomized_rawWinsAtLeastProb_theorem7_of_answer_bound
    (G : ProjectionGame X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {R : Type*} [Fintype R]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε)
    (hA : Game.AnswerAlphabetBound A c) :
    (∑ r, (ρ.p r : ℝ) *
      G.rawWinsAtLeastProb n (sa r, sb r)
        (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  simpa using
    G.toGame.randomized_rawWinsAtLeastProb_theorem7 ρ n sa sb hc hδ
      (by simpa using hval) hA

end

/-- Theorem 7 of Rao for projection games: there is a universal `α > 0` such that, whenever
`1 ≤ c`, `0 < δ`, `G` has value at most `1 - ε` and `|A| ≤ 2^c`, for every `n` the best probability
of winning at least `⌈(1 - ε + δ) n⌉` coordinates of `G^n` is at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^(α δ² n / (c - log₂(1 - ε + δ/4)))`. -/
theorem raoTheorem7_projection_answerBound :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A],
        ∀ (G : ProjectionGame X Y A B) {c ε δ : ℝ},
          1 ≤ c → 0 < δ → G.value ≤ 1 - ε → Game.AnswerAlphabetBound A c →
            ∀ n : ℕ,
              G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
                2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
                  (α * δ ^ 2 * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨generalRaoTheorem7Alpha, generalRaoTheorem7Alpha_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ _ G c ε δ hc hδ hval hA n
  rw [generalRaoTheorem7Exponent_eq]
  exact G.rawWinsAtLeastValue_theorem7_of_answer_bound n hc hδ hval hA

end

end Games.Rao
