import Games.General.CoordinateEmbedding
import Games.Rao.Averages

/-!
# The value step of Lemma 15 (general games)

This file proves the part of Lemma 15 of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, that uses the value of the base game. If, for each coordinate `i ∉ S`, the
probability of winning coordinate `i` given winning on `S` is within `errors i` of the winning
probability of a randomized one-shot strategy (or the coordinate's transcript or views embed into
the base game with error `errors i`), then, since shared randomness does not increase the value,
the average of these probabilities over `i ∉ S` is at most `G.value` plus the average error. With
`G.value ≤ 1 - ε` and average error at most `25γ` this is the bound `1 - ε + 25γ` of Lemma 15.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- If the probability of winning coordinate `i` given winning on `S` is at most the winning
probability of a randomized one-shot strategy plus `error`, it is at most `G.value + error`. -/
theorem _root_.Games.Game.conditionedCoordinateWinProb_le_value_add_error_of_randomized_simulation
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) {error : ℝ}
    {R : Type*} [Fintype R]
    (ρ : FDist R)
    (sa : R → X → A) (sb : R → Y → B)
    (hsim :
      G.conditionedCoordinateWinProb n σ S hS i ≤
        (∑ r, (ρ.p r : ℝ) * G.winProb (sa r, sb r)) + error) :
    G.conditionedCoordinateWinProb n σ S hS i ≤ G.value + error := by
  have hmix : (∑ r, (ρ.p r : ℝ) * G.winProb (sa r, sb r)) ≤ G.value :=
    G.randomized_strategies_do_not_help ρ sa sb
  linarith

/-- If every coordinate `i ∉ S` admits a randomized one-shot strategy whose winning probability
plus `errors i` bounds the probability of winning coordinate `i` given winning on `S`, then the
average of these probabilities over `i ∉ S` is at most `G.value` plus the average of `errors`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError_of_randomized_simulations
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (hsim :
      ∀ i : Fin n, i ∉ S →
        ∃ (R : Type*) (_ : Fintype R), ∃ (ρ : FDist R)
          (sa : R → X → A) (sb : R → Y → B),
          G.conditionedCoordinateWinProb n σ S hS i ≤
            (∑ r, (ρ.p r : ℝ) * G.winProb (sa r, sb r)) + errors i) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ G.value + avgOutside S errors := by
  refine avgOutside_le_const_add_avgOutside_of_forall_le S
    (fun i => G.conditionedCoordinateWinProb n σ S hS i)
    errors
    (G.value_nonneg)
    ?_
  intro i hi
  rcases hsim i hi with ⟨R, hR, ρ, sa, sb, hle⟩
  let : Fintype R := hR
  exact
    G.conditionedCoordinateWinProb_le_value_add_error_of_randomized_simulation
      n σ S hS i ρ sa sb hle

/-- If for every coordinate `i ∉ S` the conditioned coordinate transcript embeds over `G.q` with
error `errors i`, then the average over `i ∉ S` of the probability of winning coordinate `i` given
winning on `S` is at most `G.value` plus the average of `errors`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        Embedding G.q (G.conditionedCoordinateTranscript n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ G.value + avgOutside S errors := by
  exact avgOutside_le_const_add_avgOutside_of_forall_le S
    (fun i => G.conditionedCoordinateWinProb n σ S hS i)
    errors
    (G.value_nonneg)
    (by
      intro i hi
      exact G.conditionedCoordinateWinProb_le_value_add_error n σ S hS i (hemb i hi))

/-- Version of `avgOutside_conditionedCoordinateWinProb_le_value_add_avgError` for embeddings of
the conditioned coordinate views; the transcript embedding is obtained by applying the repeated
strategy to the views. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError_of_view_embeddings
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        Embedding G.q (G.conditionedCoordinateViews n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ G.value + avgOutside S errors := by
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError n σ S hS errors
      (fun i hi =>
        G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ S hS i (hemb i hi))

/-- The bound of Lemma 15 from randomized simulations: if `G.value ≤ 1 - ε` and the simulation
errors average to at most `25γ` over `i ∉ S`, the average over `i ∉ S` of the probability of
winning coordinate `i` given winning on `S` is at most `1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_randomized_simulations
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (havg : avgOutside S errors ≤ 25 * γ)
    (hsim :
      ∀ i : Fin n, i ∉ S →
        ∃ (R : Type*) (_ : Fintype R), ∃ (ρ : FDist R)
          (sa : R → X → A) (sb : R → Y → B),
          G.conditionedCoordinateWinProb n σ S hS i ≤
            (∑ r, (ρ.p r : ℝ) * G.winProb (sa r, sb r)) + errors i) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  have hbridge :=
    G.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError_of_randomized_simulations
      n σ S hS errors hsim
  linarith

/-- The bound `1 - ε + 25γ` of Lemma 15 from embeddings of the conditioned coordinate transcripts
with errors averaging to at most `25γ`, when `G.value ≤ 1 - ε`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (havg : avgOutside S errors ≤ 25 * γ)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        Embedding G.q (G.conditionedCoordinateTranscript n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  have hbridge :=
    G.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError n σ S hS errors hemb
  linarith

/-- The bound `1 - ε + 25γ` of Lemma 15 from embeddings of the conditioned coordinate views with
errors averaging to at most `25γ`, when `G.value ≤ 1 - ε`. This is the form used by
`Games.Rao.General.EmbeddingConstruction`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_view_embeddings
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (havg : avgOutside S errors ≤ 25 * γ)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        Embedding G.q (G.conditionedCoordinateViews n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  have hbridge :=
    G.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError_of_view_embeddings
      n σ S hS errors hemb
  linarith

end

end

end Games.Rao
