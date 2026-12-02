import Games.Projection.EmbeddingInduction

/-!
# Value decay from coordinate embeddings

This file states the embedding form of the parallel repetition induction: if, for every repeated
strategy winning all coordinates with positive probability and every list of already selected
coordinates, each coordinate's transcript conditioned on winning the selected coordinates can be
simulated by two non-communicating players from one shared-randomness sample of `G`'s questions
up to total variation error `δ / 2`, and `val(G) ≤ 1 - δ`, then `val(G^n) ≤ (1 - δ/2)^n`. As
stated, the hypothesis `PrefixEmbeddingHypothesis` also covers coordinates that are already
selected; see its docstring.
-/

namespace Games.Rao

noncomputable section

section
open Games.ProjectionGame

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- The hypothesis that, for every repeated strategy `σ` winning all coordinates with positive
probability, every list `ks` of coordinates and every coordinate `j`, the coordinate-`j` transcript
(questions and answers) conditioned on winning the coordinates of `ks` has an `Embedding` over the
one-shot question law `G.q` with total variation error `δ / 2`. This is a strong universal
assumption on `G`; it quantifies over all `j`, including `j` in `ks`. For such `j` the
conditioned transcript always wins, while an embedding's output wins with probability at most
`val(G)`; so if `0 < δ` and `val(G) ≤ 1 - δ`, the hypothesis fails as soon as some strategy wins
all coordinates with positive probability. -/
def _root_.Games.ProjectionGame.PrefixEmbeddingHypothesis
    (G : ProjectionGame X Y A B) (n : ℕ) (δ : ℝ) :=
  ∀ (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (hfull : G.rawWinsOnProbNNReal n σ Finset.univ ≠ 0)
    (ks : List (Fin n)) (j : Fin n),
    Embedding G.q
      (G.conditionedCoordinateTranscript n σ (coordinateListSet ks)
        (G.rawWinsOnProbNNReal_prefix_ne_zero_of_univ n σ (coordinateListSet ks) hfull)
        j)
      (δ / 2)

omit [DecidableEq A] in
/-- `PrefixEmbeddingHypothesis n δ` implies `PrefixEmbeddingHypothesis n δ'` when
`δ / 2 ≤ δ' / 2`. -/
def _root_.Games.ProjectionGame.PrefixEmbeddingHypothesis.weaken
    (G : ProjectionGame X Y A B) (n : ℕ) {δ δ' : ℝ}
    (h : G.PrefixEmbeddingHypothesis n δ) (hδ : δ / 2 ≤ δ' / 2) :
    G.PrefixEmbeddingHypothesis n δ' :=
  fun σ hfull ks j => Embedding.weaken (h σ hfull ks j) hδ

omit [DecidableEq A] in
/-- `PrefixEmbeddingHypothesis n δ` implies `PrefixEmbeddingHypothesis n δ'` when `δ ≤ δ'`. -/
def _root_.Games.ProjectionGame.PrefixEmbeddingHypothesis.weaken_of_le
    (G : ProjectionGame X Y A B) (n : ℕ) {δ δ' : ℝ}
    (h : G.PrefixEmbeddingHypothesis n δ) (hδ : δ ≤ δ') :
    G.PrefixEmbeddingHypothesis n δ' :=
  h.weaken G n (by linarith)

omit [DecidableEq A] in
/-- If `0 ≤ δ`, `val(G) ≤ 1 - δ` and `G.PrefixEmbeddingHypothesis n δ` holds, then
`val(G^n) ≤ (1 - δ/2)^n`. -/
theorem _root_.Games.ProjectionGame.parallelRepeat_value_le_gap_pow_of_prefixEmbeddingHypothesis
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B] (n : ℕ)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hval : G.value ≤ 1 - δ)
    (hemb : G.PrefixEmbeddingHypothesis n δ) :
    (G.parallelRepeat n).value ≤ (1 - δ / 2) ^ n :=
  G.parallelRepeat_value_le_gap_pow_of_prefix_embeddings n hδ0 hval hemb

end

end

end Games.Rao
