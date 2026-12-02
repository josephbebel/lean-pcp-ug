import Games.Rao.General.Claim30.Completion

/-!
# Local embeddings from the general-game three-player Claim 30 sampler

In the general-game form of Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, Alice and Bob run a correlated-sampling protocol on the three families of
`A R_{-i}` laws and then complete their repeated-question views locally. This file shows that this
is a local kernel whose output, on the conditioned target questions, is the completed pair output
`generalRaoARMinusTriplePairCompletionOutput`. A TV bound `ε` between that output and the
conditioned coordinate-view law therefore gives an `Embedding` with error `ε`, and, after
changing the source to `G.q`, one with the source-change TV added.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- The local kernel of Alice and Bob in the three-player Claim 30 sampler: from the shared
randomness `r` of the protocol, Alice samples `A R_{-i}` from her endpoint law for her question
`x`, Bob from his endpoint law for his question `y`, and each completes their own repeated view
from that sample. -/
def _root_.Games.Game.generalRaoARMinusTripleLocalKernel
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    LocalKernel X Y (Fin n → X) (Fin n → Y) :=
  P.ρ.bind fun r =>
    (FDist.pi fun x : X =>
        G.generalRaoARMinusLeftViewKernel n σ S hS j x
          (P.sample (G.generalRaoARMinusTripleReferenceDA n σ S hS j x) r)).prod
      (FDist.pi fun y : Y =>
        G.generalRaoARMinusRightViewKernel n σ S hS j y
          (P.sample (G.generalRaoARMinusTripleReferenceDB n σ S hS j y) r))

/-- The local kernel's conditioned-source output is exactly the completed Alice/Bob pair output
of the three-player Claim 30 sampler. -/
theorem _root_.Games.Game.generalRaoARMinusTripleLocalKernel_output_eq_completionOutput
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    LocalKernel.output
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j)
        (G.generalRaoARMinusTripleLocalKernel n σ S hS j P) =
      G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j P := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ S hS).map fun q => q j
  let DA : X → {D : FDist (SelectedAnswers A S × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun x => G.generalRaoARMinusTripleReferenceDA n σ S hS j x
  let DB : Y → {D : FDist (SelectedAnswers A S × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun y => G.generalRaoARMinusTripleReferenceDB n σ S hS j y
  unfold LocalKernel.output generalRaoARMinusTripleLocalKernel
    generalRaoARMinusTriplePairCompletionOutput generalRaoARMinusTriplePairOutput
  change
    Pxy.bind (fun xy =>
      (P.ρ.bind fun r =>
        (FDist.pi fun x : X =>
            G.generalRaoARMinusLeftViewKernel n σ S hS j x (P.sample (DA x) r)).prod
          (FDist.pi fun y : Y =>
            G.generalRaoARMinusRightViewKernel n σ S hS j y (P.sample (DB y) r))).map
        fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2))) =
    (Pxy.bind fun xy =>
      P.ρ.map fun r => (xy, (P.sample (DA xy.1) r, P.sample (DB xy.2) r))).bind
        (G.generalRaoARMinusTriplePairCompletionKernel n σ S hS j)
  rw [FDist.bind_bind]
  congr
  funext xy
  rw [FDist.map_bind]
  change
    P.ρ.bind (fun r =>
      (((FDist.pi fun x : X =>
            G.generalRaoARMinusLeftViewKernel n σ S hS j x (P.sample (DA x) r)).prod
          (FDist.pi fun y : Y =>
            G.generalRaoARMinusRightViewKernel n σ S hS j y (P.sample (DB y) r))).map
        fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2)))) =
    (P.ρ.map fun r => (xy, (P.sample (DA xy.1) r, P.sample (DB xy.2) r))).bind
      (G.generalRaoARMinusTriplePairCompletionKernel n σ S hS j)
  rw [FDist.bind_map_eq_bind_comp]
  congr
  funext r
  let KA : X → FDist (Fin n → X) := fun x =>
    G.generalRaoARMinusLeftViewKernel n σ S hS j x (P.sample (DA x) r)
  let KB : Y → FDist (Fin n → Y) := fun y =>
    G.generalRaoARMinusRightViewKernel n σ S hS j y (P.sample (DB y) r)
  change ((FDist.pi KA).prod (FDist.pi KB)).map
      (fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2))) =
    ((KA xy.1).prod (KB xy.2)).map fun views =>
      ((xy.1, views.1), (xy.2, views.2))
  calc
    ((FDist.pi KA).prod (FDist.pi KB)).map
        (fun fg => ((xy.1, fg.1 xy.1), (xy.2, fg.2 xy.2))) =
        (((FDist.pi KA).prod (FDist.pi KB)).map fun fg => (fg.1 xy.1, fg.2 xy.2)).map
          (fun views => ((xy.1, views.1), (xy.2, views.2))) := by
          rw [FDist.map_map]
    _ = (((FDist.pi KA).map fun f => f xy.1).prod
          ((FDist.pi KB).map fun g => g xy.2)).map
          (fun views => ((xy.1, views.1), (xy.2, views.2))) := by
          rw [show
            ((FDist.pi KA).prod (FDist.pi KB)).map (fun fg => (fg.1 xy.1, fg.2 xy.2)) =
              ((FDist.pi KA).map (fun f => f xy.1)).prod
                ((FDist.pi KB).map fun g => g xy.2) by
            exact FDist.prod_map_pair (FDist.pi KA) (FDist.pi KB)
              (fun f => f xy.1) (fun g => g xy.2)]
    _ = ((KA xy.1).prod (KB xy.2)).map fun views =>
          ((xy.1, views.1), (xy.2, views.2)) := by
          rw [FDist.pi_map_coord, FDist.pi_map_coord]

/-- If the completed pair output of the three-player Claim 30 sampler is within TV distance `ε`
of the conditioned coordinate views, these views have an `Embedding` with error `ε` from the
conditioned target-question law. -/
def _root_.Games.Game.embedding_of_generalRaoARMinusTripleCompletion
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η ε : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hclose :
      FDist.tv
        (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j P)
        (G.conditionedCoordinateViews n σ S hS j) ≤ ε) :
    Embedding
      ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j)
      (G.conditionedCoordinateViews n σ S hS j)
      ε := by
  refine Embedding.of_kernel (G.generalRaoARMinusTripleLocalKernel n σ S hS j P) ?_
  rw [G.generalRaoARMinusTripleLocalKernel_output_eq_completionOutput n σ S hS j P]
  exact hclose

/-- The embedding of `embedding_of_generalRaoARMinusTripleCompletion` with source changed to
`G.q`: the error becomes `ε` plus the TV distance between the conditioned target-question law and
`G.q`. -/
def _root_.Games.Game.viewEmbedding_of_generalRaoARMinusTripleCompletion
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η ε : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hclose :
      FDist.tv
        (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j P)
        (G.conditionedCoordinateViews n σ S hS j) ≤ ε) :
    Embedding G.q (G.conditionedCoordinateViews n σ S hS j)
      (FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j) G.q + ε) :=
  G.conditionedCoordinateViews_embedding_changeSource n σ S hS j
    (G.embedding_of_generalRaoARMinusTripleCompletion n σ S hS j P hclose)

end

end

end Games.Rao
