import Games.Rao.Edge.Claim30.BaseSource

/-!
# Completing the questions after Rao's Claim 30

After the three-player sampling step that follows Claim 30 (proof of Lemma 28 in Rao, *Parallel
Repetition in Projection Games and a Concentration Bound*), each player samples the rest of her
questions from its law given the questions and answers she knows. This file applies these completion
kernels to both laws of `Games.Rao.Edge.Claim30.BaseSource`; applying the same kernel to two laws
does not increase their total variation (TV) distance, so the average bound `75β + 2η` carries over
to the completed question tuples.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- The completion kernel: from an edge `e` and a pair `(ζ_A, ζ_B)` of `(A, R_{-i})` samples,
Alice draws her full question tuple from its law given `X_j = left e` and `ζ_A`, and Bob,
independently, draws his from its law given `Y_j = right e` and `ζ_B`; the edge `e` is kept. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairCompletionKernel
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    E × EdgeRaoARMinusSamplePair G n → FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  fun z =>
    ((G.edgeRaoARMinusLeftViewKernel n σ S hS j (G.left z.1) z.2.1).prod
      (G.edgeRaoARMinusRightViewKernel n σ S hS j (G.right z.1) z.2.2)).map fun st =>
        (z.1, st)

/-- The law of the edge and the completed question tuples when Alice and Bob receive a fresh edge
from `q`, sample `(A, R_{-i})` with the protocol `P` and then complete their questions. -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairCompletionOutputBase
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j P).bind
    (G.edgeRaoARMinusTriplePairCompletionKernel n σ S hS j)

/-- The law of the edge and the completed question tuples obtained by applying the completion
kernel to the third player's diagonal law (hidden edge conditioned on winning `S`). -/
def _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleTrueDiagonalCompletionOutput
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist (E × ((Fin n → X) × (Fin n → Y))) :=
  (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j P).bind
    (G.edgeRaoARMinusTriplePairCompletionKernel n σ S hS j)

/-- Completing both sampled laws with the same kernel does not increase their TV distance. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTriplePairCompletionOutputBase_trueDiagonalCompletion_tv_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist.tv
        (G.edgeRaoARMinusTriplePairCompletionOutputBase n σ S hS j P)
        (G.edgeRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j P)
      ≤
    FDist.tv
        (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j P)
        (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j P) := by
  exact FDist.tv_bind_le
    (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j P)
    (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j P)
    (G.edgeRaoARMinusTriplePairCompletionKernel n σ S hS j)

/-- Under the hypotheses of Lemma 17, the completed output of Alice and Bob from fresh questions is
within TV distance `75β + 2η` of the completed third-player diagonal output, on average over
`j ∉ S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTriplePairCompletionOutputBase_trueDiagonalCompletion_tv_le
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {β η : ℝ}
    (hβ : 0 < β)
    (hη : 0 ≤ η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ))
    (hdense :
      pow2 (-(β ^ 2) * ((((Finset.univ : Finset (Fin n)) \ S).card : ℕ) : ℝ)) ≤
        G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
          (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    avgOutside S
        (fun j =>
          FDist.tv
            (G.edgeRaoARMinusTriplePairCompletionOutputBase n σ S hS j (P j))
            (G.edgeRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j (P j)))
      ≤ 75 * β + 2 * η := by
  have hdom :
      avgOutside S
          (fun j =>
            FDist.tv
              (G.edgeRaoARMinusTriplePairCompletionOutputBase n σ S hS j (P j))
              (G.edgeRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j (P j)))
        ≤ avgOutside S
            (fun j =>
              FDist.tv
                (G.edgeRaoARMinusTriplePairOutputBase n σ S hS j (P j))
                (G.edgeRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j))) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro j _hj
      exact G.edgeRaoARMinusTriplePairCompletionOutputBase_trueDiagonalCompletion_tv_le
        n σ S hS j (P j))
  exact le_trans hdom
    (G.avgOutside_edgeRaoARMinusTriplePairOutputBase_trueDiagonal_tv_le_of_paperClaim30
      n σ S hβ hη hS hsize hdense P)

end

end

end Games.Rao
