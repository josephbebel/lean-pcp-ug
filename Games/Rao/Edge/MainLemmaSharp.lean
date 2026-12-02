import Games.Rao.Edge.CoordinateSelection
import Games.Rao.Edge.Claim30.Embedding
import Games.Rao.Edge.Paper.FixedEventProductLaw

/-!
# Main Lemma for edge-sampled projection games, with the paper's constant

Lemma 17 of Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, bounds the
average conditional winning probability `E_{i ∉ S} Pr[W_i | W_S]` by `1 - ε + 75β`. The module
`Games.Rao.Edge.MainLemma` proves this for edge-sampled projection games with the weaker error
`100β`. This file proves the error `75β + 2η`, where `η` is the tolerance of the correlated-sampling
protocol of Lemma 19 (which the paper uses with `η = 0`), and derives the coordinate-selection form:
some `j ∉ S` has `Pr[W_j | W_S] ≤ 1 - ε + 75β + 2η`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

omit [DecidableEq A] [DecidableEq B] [DecidableEq E] in
/-- If the conditioned coordinate views at every `i ∉ S` admit a local embedding with error
`errors i`, and the average of `errors` over `i ∉ S` is at most `δ` (`errorBudget`), then the
average over `i ∉ S` of `Pr[W_i | W_S]` is at most `1 - ε + δ` for a game of value at most
`1 - ε`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError_bound
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε errorBudget : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (errors : Fin n → ℝ)
    (havg : avgOutside S errors ≤ errorBudget)
    (hemb :
      ∀ i : Fin n, i ∉ S →
        EdgeViewEmbedding G n (G.conditionedCoordinateViews n σ S hS i) (errors i)) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + errorBudget := by
  have hbridge :=
    G.avgOutside_conditionedCoordinateWinProb_le_value_add_avgError n σ S hS errors
      (fun i hi =>
        G.conditionedCoordinateTranscript_embedding_of_view_embedding n σ S hS i
          (hemb i hi))
  linarith

/-- Lemma 17 of Rao with an explicit correlated-sampling tolerance: given, for each coordinate
`j`, a correlated-sampling protocol of tolerance `η ≥ 0` for the reference distributions of
`(A, R_{-j})`, the average over `i ∉ S` of `Pr[W_i | W_S]` is at most `1 - ε + 75β + 2η`, provided
`n - |S| ≥ log₂(1/(5β²)) / (2β²)` and `Pr[W_S] ≥ 2^(-β²(n - |S|))`. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge_arMinus_tripleProtocol_with_eta
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β η : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hη : 0 ≤ η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + (75 * β + 2 * η) := by
  let errors : Fin n → ℝ := fun j =>
    FDist.tv
      (G.edgeRaoARMinusTriplePairCompletionOutputBase n σ S hS j (P j))
      (G.conditionedCoordinateViews n σ S hS j)
  have havg :
      avgOutside S errors ≤ 75 * β + 2 * η := by
    simpa [errors, outsideCard] using
      G.avgOutside_edgeRaoARMinusTriplePairCompletionOutputBase_views_tv_le
        n σ S hβ hη hS
        (by simpa [outsideCard] using hsize)
        (by simpa [outsideCard] using hdense)
        P
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError_bound
      n σ S hval hS errors havg (by
        intro j hj
        exact G.edgeRaoARMinusTripleViewEmbedding n σ S hS j (P j))

/-- Lemma 17 of Rao for edge-sampled projection games: for every `η > 0`, the average over
`i ∉ S` of `Pr[W_i | W_S]` is at most `1 - ε + 75β + 2η`, provided
`n - |S| ≥ log₂(1/(5β²)) / (2β²)` and `Pr[W_S] ≥ 2^(-β²(n - |S|))`. The correlated-sampling
protocols are supplied by `FDist.CorrProtocolApprox.exists_corrProtocolApprox`. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge_arMinus_tripleProtocol_eta
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β η : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hη : 0 < η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + (75 * β + 2 * η) := by
  let P : ∀ j : Fin n,
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η :=
    fun j =>
      Classical.choice
        (FDist.CorrProtocolApprox.exists_corrProtocolApprox
          ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j)
          hη)
  exact
    G.mainLemma_edge_arMinus_tripleProtocol_with_eta n σ S hval hβ (le_of_lt hη)
      hS hsize hdense P

/-- Under the hypotheses of Lemma 17 and if some coordinate lies outside `S`, there is `j ∉ S`
with `Pr[W_j | W_S] ≤ 1 - ε + 75β + 2η`. -/
theorem _root_.Games.EdgeProjectionGame.exists_coordinate_le_of_mainLemma_arMinus_eta
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β η : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hη : 0 < η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    ∃ j : Fin n,
      j ∉ S ∧
        G.conditionedCoordinateWinProb n σ S hS j ≤ 1 - ε + (75 * β + 2 * η) := by
  exact G.exists_coordinate_le_of_avgBound n σ S hS hout
    (G.mainLemma_edge_arMinus_tripleProtocol_eta n σ S hval hβ hη hS hsize hdense)

end

end

end Games.Rao
