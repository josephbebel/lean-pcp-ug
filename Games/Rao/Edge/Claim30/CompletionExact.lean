import Probability.FDist.BindAssoc
import Games.Rao.Edge.Claim30.Completion

/-!
# The completed third-player output is the conditioned question law

The third player's diagonal output, completed with the players' completion kernels, is exactly the
law of the coordinate-`j` edge and the full question tuples conditioned on winning `S`
(`conditionedCoordinateViews`): the protocol's sample has the prescribed marginal, and completing
a sample of the true `(A, R_{-i})` law gives back the conditioned question law
(`edgeRaoARMinusTrueCompletionSameSampleOutput_eq_views`). Together with
`Games.Rao.Edge.Claim30.Completion`, this shows that the question tuples Alice and Bob generate in
Rao's protocol are within total variation (TV) distance `75β + 2η`, on average over `j ∉ S`, of the
questions conditioned on `W_S`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]

/-- The completed third-player diagonal output equals the completion of the true
`(A, R_{-i})` law given the full edge (`edgeRaoARMinusTrueCompletionSameSampleOutput`), since the
protocol's samples have exactly the prescribed marginals. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleTrueDiagonalCompletionOutput_eq_trueCompletion
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    G.edgeRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j P =
      G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS j := by
  classical
  let Pe := G.conditionedCoordinateEdgeMarginal n σ S hS j
  let DT : E → {D : FDist ((Fin n → Option A) × EdgeRaoR G n) //
      D ∈ G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun e => G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e
  let H : E × EdgeRaoARMinusSamplePair G n →
      FDist (E × ((Fin n → X) × (Fin n → Y))) :=
    G.edgeRaoARMinusTriplePairCompletionKernel n σ S hS j
  let Ksample : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    (P.ρ.map fun r => P.sample (DT e) r).bind fun ζ =>
      ((G.edgeRaoARMinusLeftViewKernel n σ S hS j (G.left e) ζ).prod
        (G.edgeRaoARMinusRightViewKernel n σ S hS j (G.right e) ζ)).map fun st =>
          (e, st)
  let Ktrue : E → FDist (E × ((Fin n → X) × (Fin n → Y))) := fun e =>
    (G.edgeRaoARMinusTrueReferenceLaw n σ S hS j e).bind fun ζ =>
      ((G.edgeRaoARMinusLeftViewKernel n σ S hS j (G.left e) ζ).prod
        (G.edgeRaoARMinusRightViewKernel n σ S hS j (G.right e) ζ)).map fun st =>
          (e, st)
  have hdiag :
      G.edgeRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j P =
        Pe.bind Ksample := by
    unfold edgeRaoARMinusTripleTrueDiagonalCompletionOutput
      edgeRaoARMinusTripleTrueDiagonalOutput
    change
      (Pe.bind fun e =>
        P.ρ.map fun r =>
          let ζ := P.sample (DT e) r
          (e, (ζ, ζ))).bind H = Pe.bind Ksample
    rw [FDist.bind_bind]
    apply congrArg
    funext e
    dsimp [Ksample, H, edgeRaoARMinusTriplePairCompletionKernel]
    rw [FDist.bind_map_eq_bind_comp, FDist.bind_map_eq_bind_comp]
    rfl
  have hkernels : Ksample = Ktrue := by
    funext e
    dsimp [Ksample, Ktrue, DT]
    rw [P.marginal (G.edgeRaoARMinusTripleReferenceDTrue n σ S hS j e)]
    rfl
  calc
    G.edgeRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j P =
        Pe.bind Ksample := hdiag
    _ = Pe.bind Ktrue := by
          rw [hkernels]
    _ = G.edgeRaoARMinusTrueCompletionSameSampleOutput n σ S hS j := by
          rfl

/-- The completed third-player diagonal output equals the law of the coordinate-`j` edge and the
question tuples conditioned on winning `S`. -/
theorem _root_.Games.EdgeProjectionGame.edgeRaoARMinusTripleTrueDiagonalCompletionOutput_eq_views
    (G : EdgeProjectionGame X Y A B E)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox ((Fin n → Option A) × EdgeRaoR G n)
        (G.edgeRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    G.edgeRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j P =
      G.conditionedCoordinateViews n σ S hS j := by
  rw [G.edgeRaoARMinusTripleTrueDiagonalCompletionOutput_eq_trueCompletion n σ S hS j P]
  exact G.edgeRaoARMinusTrueCompletionSameSampleOutput_eq_views n σ S hS j

/-- Under the hypotheses of Lemma 17, the completed output of Alice and Bob from fresh questions is
within TV distance `75β + 2η`, on average over `j ∉ S`, of the law of the coordinate-`j` edge and
the question tuples conditioned on winning `S`. -/
theorem _root_.Games.EdgeProjectionGame.avgOutside_edgeRaoARMinusTriplePairCompletionOutputBase_views_tv_le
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
            (G.conditionedCoordinateViews n σ S hS j))
      ≤ 75 * β + 2 * η := by
  have h :=
    G.avgOutside_edgeRaoARMinusTriplePairCompletionOutputBase_trueDiagonalCompletion_tv_le
      n σ S hβ hη hS hsize hdense P
  simpa [G.edgeRaoARMinusTripleTrueDiagonalCompletionOutput_eq_views n σ S hS] using h

end

end

end Games.Rao
