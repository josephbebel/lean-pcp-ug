import Games.General.Conditioned
import Games.General.EmbeddingValue

/-!
# Coordinate transcript embeddings for arbitrary games

Fix a strategy for the `n`-fold repetition of an arbitrary finite game and condition on winning
a set `I` of coordinates.  This file defines the resulting one-coordinate transcript distribution
(questions and answers in coordinate `j`) and the coordinate-view distribution (the coordinate-`j`
questions together with the full repeated questions each prover sees).  The main result, a step
in the proof of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*,
is `conditionedCoordinateWinProb_le_value_add_error`: if the transcript can be embedded (sampled by
the two provers from their own coordinate-`j` questions and shared randomness) within total
variation `ε` over the base question law, then `Pr[win j | win I] ≤ val(G) + ε`.
-/

namespace Games

noncomputable section

namespace Game
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

local instance coordinateTranscriptWinsDecidable (G : Game X Y A B) :
    DecidablePred G.transcriptWins := by
  classical
  exact Classical.decPred G.transcriptWins

/-- The `j`th single-game transcript induced by a repeated strategy under conditioning. -/
def conditionedCoordinateTranscript
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist ((X × A) × (Y × B)) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q =>
    ((qx q j, σ.1 (qx q) j), (qy q j, σ.2 (qy q) j))

/-- The `j`th coordinate question together with the full local views induced by conditioning on
already-won coordinates.  This is the richer distribution Rao embeds before postprocessing the
local views through the repeated strategy. -/
def conditionedCoordinateViews
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) : FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  (G.conditionedQuestionsOnWins n σ I hI).map fun q =>
    ((qx q j, qx q), (qy q j, qy q))

omit [DecidableEq X] [DecidableEq Y] in
/-- Postprocessing embedded local views by the repeated strategy gives the coordinate transcript. -/
theorem conditionedCoordinateViews_map_strategy_eq_transcript
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateViews n σ I hI j).map
        (fun z => ((z.1.1, σ.1 z.1.2 j), (z.2.1, σ.2 z.2.2 j))) =
      G.conditionedCoordinateTranscript n σ I hI j := by
  classical
  unfold conditionedCoordinateViews conditionedCoordinateTranscript
  rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] in
theorem conditionedCoordinateTranscript_prob_eq_conditionedCoordinateWinProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) :
    (G.conditionedCoordinateTranscript n σ I hI j).prob G.transcriptWins =
      G.conditionedCoordinateWinProb n σ I hI j := by
  classical
  unfold conditionedCoordinateTranscript conditionedCoordinateWinProb
  rw [FDist.prob_map_preimage]
  rfl

/-- If the conditioned coordinate-`j` transcript embeds over the base question law `G.q` with
error `ε`, then the conditional probability of winning coordinate `j` given winning `I` is at most
`val(G) + ε`. -/
theorem conditionedCoordinateWinProb_le_value_add_error
    (G : Game X Y A B) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : Embedding G.q (G.conditionedCoordinateTranscript n σ I hI j) ε) :
    G.conditionedCoordinateWinProb n σ I hI j ≤ G.value + ε := by
  rw [← G.conditionedCoordinateTranscript_prob_eq_conditionedCoordinateWinProb n σ I hI j]
  exact G.target_winProb_le_value_add_error h

/-- An embedding of the richer coordinate-view distribution postprocesses to an embedding of the
coordinate answer transcript. -/
def conditionedCoordinateTranscript_embedding_of_view_embedding
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : Embedding G.q (G.conditionedCoordinateViews n σ I hI j) ε) :
    Embedding G.q (G.conditionedCoordinateTranscript n σ I hI j) ε := by
  let hpost := h.postprocess (fun xs : Fin n → X => σ.1 xs j)
    (fun ys : Fin n → Y => σ.2 ys j)
  rw [G.conditionedCoordinateViews_map_strategy_eq_transcript n σ I hI j] at hpost
  exact hpost

/-- If the conditioned coordinate views embed over `G.q` with error `ε`, then the conditional
probability of winning coordinate `j` given winning `I` is at most `val(G) + ε`; the views are
postprocessed through the repeated strategy to give a transcript embedding. -/
theorem conditionedCoordinateWinProb_le_value_add_error_of_view_embedding
    (G : Game X Y A B) [Nonempty A] [Nonempty B] (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (I : Finset (Fin n)) (hI : G.rawWinsOnProbNNReal n σ I ≠ 0)
    (j : Fin n) {ε : ℝ}
    (h : Embedding G.q (G.conditionedCoordinateViews n σ I hI j) ε) :
    G.conditionedCoordinateWinProb n σ I hI j ≤ G.value + ε :=
  G.conditionedCoordinateWinProb_le_value_add_error n σ I hI j
    (G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ I hI j h)

end Game

end

end Games
