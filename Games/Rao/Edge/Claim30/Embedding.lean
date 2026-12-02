import Games.Rao.Edge.Claim30.CompletionExact

/-!
# View embeddings from Rao's post-Claim-30 three-player protocol

The other Claim 30 files show that the two real players' completed output distribution is close,
on average over the coordinates outside `S`, to the conditioned coordinate-view law.  This file
turns that distributional statement into `EdgeViewEmbedding` data, and from it derives Rao's
average conditional-win estimate (`mainLemma_edge_arMinus_tripleProtocol`): conditioned on winning
the coordinates in `S`, the average win probability outside `S` is at most `1 - ε + 100β`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- The local kernel of the three-player correlated sampler that follows Claim 30: the players run
the correlated-sampling protocol `P` on the three reference distributions and then sample their
views with the left and right view kernels. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleLocalKernel
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    LocalKernel X Y (Fin n → X) (Fin n → Y) :=
  LocalKernel.ofCorrProtocolKernels P
    (G.edgeRaoARMinusTripleReferenceDA n σ S hS j)
    (G.edgeRaoARMinusTripleReferenceDB n σ S hS j)
    (G.edgeRaoARMinusLeftViewKernel n σ S hS j)
    (G.edgeRaoARMinusRightViewKernel n σ S hS j)

/-- The output of the three-player local kernel on an edge sample is exactly the completed
Alice/Bob output distribution of the construction following Claim 30. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleLocalKernel_output_eq_completionBase
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    G.edgeLocalKernelOutputGeneric
        (G.edgeRaoARMinusTripleLocalKernel n σ S hS j P) =
      G.edgeRaoARMinusTriplePairCompletionOutputBase n σ S hS j P := by
  classical
  unfold edgeRaoARMinusTripleLocalKernel edgeRaoARMinusTriplePairCompletionOutputBase
    edgeRaoARMinusTriplePairOutputBase edgeLocalKernelOutputGeneric
  rw [G.edgeLocalKernelOutputFrom_ofCorrProtocolKernels G.q
    P
    (G.edgeRaoARMinusTripleReferenceDA n σ S hS j)
    (G.edgeRaoARMinusTripleReferenceDB n σ S hS j)
    (G.edgeRaoARMinusLeftViewKernel n σ S hS j)
    (G.edgeRaoARMinusRightViewKernel n σ S hS j)]
  rw [FDist.bind_bind]
  apply congrArg
  funext e
  dsimp [edgeCorrProtocolOutputKernelWithKernels, edgeRaoARMinusTriplePairCompletionKernel]
  rw [FDist.bind_map_eq_bind_comp]
  rfl

/-- The edge-view embedding at coordinate `j` given by the completed three-player protocol, with
error the total-variation distance between its output and the conditioned coordinate views. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleViewEmbedding
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    EdgeViewEmbedding G n
      (G.conditionedCoordinateViews n σ S hS j)
      (FDist.tv
        (G.edgeRaoARMinusTriplePairCompletionOutputBase n σ S hS j P)
        (G.conditionedCoordinateViews n σ S hS j)) := by
  refine EdgeViewEmbedding.of_kernel
    (G.edgeRaoARMinusTripleLocalKernel n σ S hS j P) ?_
  rw [G.edgeRaoARMinusTripleLocalKernel_output_eq_completionBase n σ S hS j P]

/-- Average edge-view embedding data from the three-player protocols: under the size and density
hypotheses on `S` and `75β + 2η ≤ 100β`, the per-coordinate embedding errors average at most
`100β` over the coordinates outside `S`. -/
def _root_.Games.EdgeProjectionGame.edgeViewEmbeddings_of_raoClaim30TripleProtocols_avg
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β η : ℝ}
    (hβ : 0 < β)
    (hη : 0 ≤ η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hbudget : 75 * β + 2 * η ≤ 100 * β)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    AvgEdgeViewEmbeddingData G n σ S hS β := by
  let errors : Fin n → ℝ := fun j =>
    FDist.tv
      (G.edgeRaoARMinusTriplePairCompletionOutputBase n σ S hS j (P j))
      (G.conditionedCoordinateViews n σ S hS j)
  have havg :
      avgOutside S errors ≤ 100 * β := by
    have h :=
      G.avgOutside_edgeRaoARMinusTriplePairCompletionOutputBase_views_tv_le
        n σ S hβ hη hS
        (by simpa [outsideCard] using hsize)
        (by simpa [outsideCard] using hdense)
        P
    exact le_trans (by simpa [errors] using h) hbudget
  refine ⟨errors, havg, ?_⟩
  intro j _hj
  exact G.edgeRaoARMinusTripleViewEmbedding n σ S hS j (P j)

/-- A choice, for each coordinate `j`, of a finite correlated-sampling protocol with error `β` for
the three reference distributions of Claim 30. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleProtocols_of_pos_beta
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β : ℝ}
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0) :
    ∀ j : Fin n,
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) β := by
  intro j
  exact Classical.choice
    (FDist.CorrProtocolApprox.exists_corrProtocolApprox
      ((Fin n → Option A) × EdgeRaoR G n)
      (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j)
      hβ)

/-- Rao's average conditional-win estimate, proved with the three-player protocol following
Claim 30: if `G` has value at most `1 - ε`, `β > 0`, and `S` satisfies the size and density
hypotheses, then conditioned on winning the coordinates in `S`, the average win probability over
the coordinates outside `S` is at most `1 - ε + 100β`. -/
theorem _root_.Games.EdgeProjectionGame.mainLemma_edge_arMinus_tripleProtocol
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 100 * β := by
  let P := G.edgeRaoARMinusTripleProtocols_of_pos_beta n σ S hβ hS
  let D :=
    G.edgeViewEmbeddings_of_raoClaim30TripleProtocols_avg
      n σ S hβ (le_of_lt hβ) hS hsize hdense
      (η := β)
      (by nlinarith [hβ])
      P
  exact G.avgOutside_conditionedCoordinateWinProb_le_of_avgViewEmbeddingError
    n σ S hval hS D.errors D.avg_le D.embedding

end

end

end Games.Rao
