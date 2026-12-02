import Games.Rao.Edge.FinalInduction
import Games.Rao.Edge.MainLemma
import Games.Rao.Edge.Paper.FixedEventProductLaw

/-!
# Choosing the next coordinate in Rao's induction

The induction in the proof of Lemma 18 of Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, needs a coordinate `j ∉ S` with `Pr[W_j | W_S] ≤ 1 - ε + 100β`. This file
obtains one from a bound on the average of `Pr[W_j | W_S]` over `j ∉ S`, supplied in three ways:

* `exists_coordinate_le_of_mainLemma_arMinus`: from the main lemma `mainLemma_edge_arMinus`
  (Lemma 17), whose class `RaoPaperFixedEventSmallSupportTv` has an instance in
  `Games.Rao.Edge.Paper.FixedEventProductLaw`, so this form is unconditional;
* `exists_coordinate_le_of_mainLemma`: from `mainLemma_edge`, which assumes the class
  `RaoFixedEventSampleCompletionTv` (the library has no instance of it);
* `exists_coordinate_le_of_linearViewEmbeddings`: from local view embeddings
  (`EdgeViewEmbedding`) with error linear in `β`, taken as a hypothesis.

The `coordinateSelectionHypothesisUpTo_*` theorems restate these for all `S` with `|S| < k`, in
the form `CoordinateSelectionHypothesisUpTo` used by `Games.Rao.Edge.FinalInduction`.
-/

namespace Games.Rao

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If the average of `Pr[W_i | W_S]` over the (nonempty) set of coordinates `i ∉ S` is at most
`c`, then some `i ∉ S` has `Pr[W_i | W_S] ≤ c`. -/
theorem _root_.Games.EdgeProjectionGame.exists_coordinate_le_of_avgBound
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {c : ℝ}
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (havg :
      avgOutside S
        (fun i => G.conditionedCoordinateWinProb n σ S hS i)
        ≤ c) :
    ∃ i : Fin n,
      i ∉ S ∧ G.conditionedCoordinateWinProb n σ S hS i ≤ c := by
  let f : Fin n → ℝ := fun i => G.conditionedCoordinateWinProb n σ S hS i
  rcases exists_outside_le_of_avgOutside_le (S := S) f hout havg with ⟨i, hi, hle⟩
  exact ⟨i, hi, hle⟩

/-- Assume the class `RaoFixedEventSampleCompletionTv`. If `G.value ≤ 1 - ε`, `β > 0`, some
coordinate lies outside `S`, and the hypotheses of Lemma 17 hold, then some `j ∉ S` has
`Pr[W_j | W_S] ≤ 1 - ε + 100β`. -/
theorem _root_.Games.EdgeProjectionGame.exists_coordinate_le_of_mainLemma
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    ∃ j : Fin n,
      j ∉ S ∧
        G.conditionedCoordinateWinProb n σ S hS j ≤ 1 - ε + 100 * β := by
  exact G.exists_coordinate_le_of_avgBound n σ S hS hout
    (G.mainLemma_edge n σ S hval hβ hS hsize hdense)

/-- `exists_coordinate_le_of_mainLemma` with the hypothesis `|S| < n` in place of nonemptiness of
`[n] \ S`. -/
theorem _root_.Games.EdgeProjectionGame.exists_coordinate_le_of_mainLemma_card_lt
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hcard : S.card < n)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    ∃ j : Fin n,
      j ∉ S ∧
        G.conditionedCoordinateWinProb n σ S hS j ≤ 1 - ε + 100 * β := by
  exact G.exists_coordinate_le_of_mainLemma n σ S hval hβ hS
    (outside_nonempty_of_card_lt hcard) hsize hdense

/-- If `G.value ≤ 1 - ε`, `β > 0`, some coordinate lies outside `S`, and the hypotheses of
Lemma 17 hold, then some `j ∉ S` has `Pr[W_j | W_S] ≤ 1 - ε + 100β`. This uses the main lemma
`mainLemma_edge_arMinus`, which samples the paper's variable `(A, R_{-i})`. -/
theorem _root_.Games.EdgeProjectionGame.exists_coordinate_le_of_mainLemma_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    ∃ j : Fin n,
      j ∉ S ∧
        G.conditionedCoordinateWinProb n σ S hS j ≤ 1 - ε + 100 * β := by
  exact G.exists_coordinate_le_of_avgBound n σ S hS hout
    (G.mainLemma_edge_arMinus
      n σ S hval hβ hS hsize hdense)

/-- `exists_coordinate_le_of_mainLemma_arMinus` with the hypothesis `|S| < n` in place of
nonemptiness of `[n] \ S`. -/
theorem _root_.Games.EdgeProjectionGame.exists_coordinate_le_of_mainLemma_arMinus_card_lt
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hcard : S.card < n)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    ∃ j : Fin n,
      j ∉ S ∧
        G.conditionedCoordinateWinProb n σ S hS j ≤ 1 - ε + 100 * β := by
  exact G.exists_coordinate_le_of_mainLemma_arMinus n σ S hval hβ hS
    (outside_nonempty_of_card_lt hcard) hsize hdense

omit [DecidableEq A] in
/-- If `G.value ≤ 1 - ε`, `β ≥ 0`, `Pr[W_S] ≥ 2^{-β²|[n] \ S|}`, some coordinate lies outside `S`,
and every `i ∉ S` admits an edge view embedding of the conditioned views with error
`20 · tv(E_i | W_S, q) + 80β`, then some `i ∉ S` has `Pr[W_i | W_S] ≤ 1 - ε + 100β`. -/
theorem _root_.Games.EdgeProjectionGame.exists_coordinate_le_of_linearViewEmbeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ S hS i)
          (20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
            80 * β)) :
    ∃ i : Fin n,
      i ∉ S ∧
        G.conditionedCoordinateWinProb n σ S hS i ≤ 1 - ε + 100 * β := by
  have havg :=
    G.avgOutside_conditionedCoordinateWinProb_le_of_linearViewEmbeddings_of_density
      n σ S hval hβ hS hdense hemb
  exact G.exists_coordinate_le_of_avgBound n σ S hS hout havg

omit [DecidableEq A] in
/-- `exists_coordinate_le_of_linearViewEmbeddings` with the hypothesis `|S| < n` in place of
nonemptiness of `[n] \ S`. -/
theorem _root_.Games.EdgeProjectionGame.exists_coordinate_le_of_linearViewEmbeddings_card_lt
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hcard : S.card < n)
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ S hS i)
          (20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
            80 * β)) :
    ∃ i : Fin n,
      i ∉ S ∧
        G.conditionedCoordinateWinProb n σ S hS i ≤ 1 - ε + 100 * β :=
  G.exists_coordinate_le_of_linearViewEmbeddings n σ S hval hβ hS
    (outside_nonempty_of_card_lt hcard) hdense hemb

/-- The assertion that for every `S` with `|S| < k`, `Pr[W_S] ≠ 0` and
`Pr[W_S] ≥ 2^{-β²|[n] \ S|}`, every `i ∉ S` admits an edge view embedding of the views
conditioned on `W_S` with error `20 · tv(E_i | W_S, q) + 80β`. It is a hypothesis of
`coordinateSelectionHypothesisUpTo_of_linearViewEmbeddings`. -/
def _root_.Games.EdgeProjectionGame.LinearViewEmbeddingHypothesisUpTo
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (β : ℝ) (k : ℕ) :=
  ∀ S : Finset (Fin n),
    S.card < k →
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) →
    pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S →
    ∀ i : Fin n, i ∉ S →
      EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ S hS i)
        (20 * FDist.tv (G.conditionedCoordinateEdgeMarginal n σ S hS i) G.q +
          80 * β)

omit [DecidableEq A] in
/-- If `G.value ≤ 1 - ε`, `β ≥ 0`, `LinearViewEmbeddingHypothesisUpTo` holds up to `k`, and
`2^{-β²|[n] \ S|} ≤ τ` for every `S` with `|S| < k`, then
`CoordinateSelectionHypothesisUpTo` holds with threshold `τ` and bound `1 - ε + 100β`. -/
theorem _root_.Games.EdgeProjectionGame.coordinateSelectionHypothesisUpTo_of_linearViewEmbeddings
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β τ : ℝ} (k : ℕ)
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 ≤ β)
    (hview : G.LinearViewEmbeddingHypothesisUpTo n σ β k)
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < k →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ) :
    G.CoordinateSelectionHypothesisUpTo n σ τ (1 - ε + 100 * β) k := by
  intro S hcardk hcardn hS hτprob
  exact G.exists_coordinate_le_of_linearViewEmbeddings_card_lt n σ S hval hβ hS hcardn
    (le_trans (hthreshold S hcardk) hτprob)
    (hview S hcardk hS (le_trans (hthreshold S hcardk) hτprob))

/-- Assume the class `RaoFixedEventSampleCompletionTv`. If `G.value ≤ 1 - ε`, `β > 0`, and for
every `S` with `|S| < k` both `|[n] \ S| ≥ log₂(1/(5β²))/(2β²)` and `2^{-β²|[n] \ S|} ≤ τ`, then
`CoordinateSelectionHypothesisUpTo` holds with threshold `τ` and bound `1 - ε + 100β`. -/
theorem _root_.Games.EdgeProjectionGame.coordinateSelectionHypothesisUpTo_of_mainLemma
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    [RaoFixedEventSampleCompletionTv X Y A B E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β τ : ℝ} (k : ℕ)
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < k →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < k →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ) :
    G.CoordinateSelectionHypothesisUpTo n σ τ (1 - ε + 100 * β) k := by
  intro S hcardk hcardn hS hτprob
  exact G.exists_coordinate_le_of_mainLemma_card_lt n σ S hval hβ hS hcardn
    (hsize S hcardk)
    (le_trans (hthreshold S hcardk) hτprob)

/-- If `G.value ≤ 1 - ε`, `β > 0`, and for every `S` with `|S| < k` both
`|[n] \ S| ≥ log₂(1/(5β²))/(2β²)` and `2^{-β²|[n] \ S|} ≤ τ`, then
`CoordinateSelectionHypothesisUpTo` holds with threshold `τ` and bound `1 - ε + 100β`. This uses
`mainLemma_edge_arMinus` and needs no class hypothesis. -/
theorem _root_.Games.EdgeProjectionGame.coordinateSelectionHypothesisUpTo_of_mainLemma_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β τ : ℝ} (k : ℕ)
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hsize :
      ∀ S : Finset (Fin n), S.card < k →
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hthreshold :
      ∀ S : Finset (Fin n), S.card < k →
        pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ τ) :
    G.CoordinateSelectionHypothesisUpTo n σ τ (1 - ε + 100 * β) k := by
  intro S hcardk hcardn hS hτprob
  exact
    G.exists_coordinate_le_of_mainLemma_arMinus_card_lt
      n σ S hval hβ hS hcardn
      (hsize S hcardk)
      (le_trans (hthreshold S hcardk) hτprob)

end

end

end Games.Rao
