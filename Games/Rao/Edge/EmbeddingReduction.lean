import Games.Projection.Edge.EmbeddingInduction

/-!
# Value decay from coordinate embeddings, for edge-sampled games

This file states the embedding form of the parallel repetition induction for edge-sampled
projection games: if, for every repeated strategy and every list of already selected coordinates,
each coordinate's transcript (hidden edge, answers) conditioned on winning the selected
coordinates has an edge embedding with total variation error `δ / 2`, and `val(G) ≤ 1 - δ`, then
`val(G^n) ≤ (1 - δ/2)^n`. The same holds with embeddings of the full question views
(`PrefixViewEmbeddingHypothesis`), which map to transcript embeddings.
-/

namespace Games.Rao

noncomputable section

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- The hypothesis that, for every repeated strategy `σ` winning all coordinates with positive
probability, every list `ks` of coordinates and every coordinate `j`, the coordinate-`j`
transcript (hidden edge and answers) conditioned on winning the coordinates of `ks` has an
`EdgeEmbedding` with total variation error `δ / 2`. This is a strong universal assumption on `G`;
it quantifies over all `j`, including `j` in `ks`. -/
def _root_.Games.EdgeProjectionGame.PrefixEmbeddingHypothesis
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) (δ : ℝ) :=
  ∀ (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0)
    (ks : List (Fin n)) (j : Fin n),
    EdgeEmbedding G
      (G.conditionedCoordinateTranscript n σ (coordinateListSet ks)
        (G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull)
        j)
      (δ / 2)

/-- The hypothesis that, for every repeated strategy `σ` winning all coordinates with positive
probability, every list `ks` of coordinates and every coordinate `j`, the hidden edge of
coordinate `j` together with the full question tuples, conditioned on winning the coordinates of
`ks`, has an `EdgeViewEmbedding` with total variation error `δ / 2`. Like
`PrefixEmbeddingHypothesis`, it is a strong universal assumption that quantifies over all `j`. -/
def _root_.Games.EdgeProjectionGame.PrefixViewEmbeddingHypothesis
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) (δ : ℝ) :=
  ∀ (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0)
    (ks : List (Fin n)) (j : Fin n),
    EdgeViewEmbedding G n
      (G.conditionedCoordinateViews n σ (coordinateListSet ks)
        (G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull)
        j)
      (δ / 2)

omit [DecidableEq A] in
/-- `PrefixEmbeddingHypothesis n δ` implies `PrefixEmbeddingHypothesis n δ'` when
`δ / 2 ≤ δ' / 2`. -/
def _root_.Games.EdgeProjectionGame.PrefixEmbeddingHypothesis.weaken
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) {δ δ' : ℝ}
    (h : G.PrefixEmbeddingHypothesis n δ) (hδ : δ / 2 ≤ δ' / 2) :
    G.PrefixEmbeddingHypothesis n δ' :=
  fun σ hfull ks j => EdgeEmbedding.weaken (h σ hfull ks j) hδ

omit [DecidableEq A] in
/-- `PrefixEmbeddingHypothesis n δ` implies `PrefixEmbeddingHypothesis n δ'` when `δ ≤ δ'`. -/
def _root_.Games.EdgeProjectionGame.PrefixEmbeddingHypothesis.weaken_of_le
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) {δ δ' : ℝ}
    (h : G.PrefixEmbeddingHypothesis n δ) (hδ : δ ≤ δ') :
    G.PrefixEmbeddingHypothesis n δ' :=
  h.weaken G n (by linarith)

omit [DecidableEq A] in
/-- `PrefixViewEmbeddingHypothesis n δ` implies `PrefixEmbeddingHypothesis n δ`: answering with
the repeated strategy maps a view embedding to a transcript embedding with the same error. -/
def _root_.Games.EdgeProjectionGame.PrefixViewEmbeddingHypothesis.toPrefixEmbeddingHypothesis
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) {δ : ℝ}
    (h : G.PrefixViewEmbeddingHypothesis n δ) :
    G.PrefixEmbeddingHypothesis n δ :=
  fun σ hfull ks j =>
    G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ (coordinateListSet ks)
      (G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull) j
      (h σ hfull ks j)

omit [DecidableEq A] in
/-- `PrefixViewEmbeddingHypothesis n δ` implies `PrefixViewEmbeddingHypothesis n δ'` when
`δ / 2 ≤ δ' / 2`. -/
def _root_.Games.EdgeProjectionGame.PrefixViewEmbeddingHypothesis.weaken
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) {δ δ' : ℝ}
    (h : G.PrefixViewEmbeddingHypothesis n δ) (hδ : δ / 2 ≤ δ' / 2) :
    G.PrefixViewEmbeddingHypothesis n δ' :=
  fun σ hfull ks j => EdgeViewEmbedding.weaken (h σ hfull ks j) hδ

omit [DecidableEq A] in
/-- `PrefixViewEmbeddingHypothesis n δ` implies `PrefixViewEmbeddingHypothesis n δ'` when
`δ ≤ δ'`. -/
def _root_.Games.EdgeProjectionGame.PrefixViewEmbeddingHypothesis.weaken_of_le
    (G : EdgeProjectionGame X Y A B E) (n : ℕ) {δ δ' : ℝ}
    (h : G.PrefixViewEmbeddingHypothesis n δ) (hδ : δ ≤ δ') :
    G.PrefixViewEmbeddingHypothesis n δ' :=
  h.weaken G n (by linarith)

omit [DecidableEq A] in
/-- If `0 ≤ δ`, `val(G) ≤ 1 - δ` and `PrefixEmbeddingHypothesis n δ` holds, then
`val(G^n) ≤ (1 - δ/2)^n`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_gap_pow_of_prefixEmbeddingHypothesis
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hval : G.value ≤ 1 - δ)
    (hemb : G.PrefixEmbeddingHypothesis n δ) :
    (G.parallelRepeat n).value ≤ (1 - δ / 2) ^ n :=
  G.parallelRepeat_value_le_gap_pow_of_prefix_embeddings n hδ0 hval hemb

omit [DecidableEq A] in
/-- If `0 ≤ δ`, `val(G) ≤ 1 - δ` and `PrefixViewEmbeddingHypothesis n δ` holds, then
`val(G^n) ≤ (1 - δ/2)^n`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_gap_pow_of_prefixViewEmbeddingHypothesis
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (n : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hval : G.value ≤ 1 - δ)
    (hemb : G.PrefixViewEmbeddingHypothesis n δ) :
    (G.parallelRepeat n).value ≤ (1 - δ / 2) ^ n :=
  G.parallelRepeat_value_le_gap_pow_of_prefixEmbeddingHypothesis n hδ0 hval
    (hemb.toPrefixEmbeddingHypothesis G n)

end

end

end Games.Rao
