import Probability.FDist.TotalVariation.DataProcessing
import Games.Rao.General.Claim30.Sampling

/-!
# Raw-fiber control of the general-game `A R_{-i}` errors

The fixed-event estimates of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, are stated for the raw repeated-question fibers. This file proves the
data-processing step from those fibers to the general-game `A R_{-i}` laws used in Claim 30:
adding the independent Rao mask, sampling the selected answers, and projecting to `A R_{-i}`
cannot increase total variation. Consequently the averaged endpoint-to-true `A R_{-i}` errors are
bounded by the averaged raw question-fiber TVs.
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

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Adding the independent Rao mask and forming the auxiliary sample cannot increase the TV
between Alice's target-coordinate question fiber and the full question-pair fiber. -/
theorem _root_.Games.Game.generalRaoSampleGivenAliceCoord_trueReferenceLaw_tv_le_rawFiber
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist.tv
        (G.generalRaoSampleGivenAliceCoord n σ S hS j xy.1)
        (G.generalRaoSampleGivenCoordPair n σ S hS j xy)
      ≤
    FDist.tv
        (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
        (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy) := by
  unfold generalRaoSampleGivenAliceCoord generalRaoSampleGivenCoordPair
  exact le_trans
    (FDist.tv_map_le
      ((G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1).prod
        (FDist.iid generalRaoFairBool n))
      ((G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy).prod
        (FDist.iid generalRaoFairBool n))
      (fun qv => G.generalRaoSample n σ S j qv.1 qv.2))
    (FDist.tv_prod_right_le
      (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
      (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
      (FDist.iid generalRaoFairBool n))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Adding the independent Rao mask and forming the auxiliary sample cannot increase the TV
between Bob's target-coordinate question fiber and the full question-pair fiber. -/
theorem _root_.Games.Game.generalRaoSampleGivenBobCoord_trueReferenceLaw_tv_le_rawFiber
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist.tv
        (G.generalRaoSampleGivenBobCoord n σ S hS j xy.2)
        (G.generalRaoSampleGivenCoordPair n σ S hS j xy)
      ≤
    FDist.tv
        (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2)
        (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy) := by
  unfold generalRaoSampleGivenBobCoord generalRaoSampleGivenCoordPair
  exact le_trans
    (FDist.tv_map_le
      ((G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2).prod
        (FDist.iid generalRaoFairBool n))
      ((G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy).prod
        (FDist.iid generalRaoFairBool n))
      (fun qv => G.generalRaoSample n σ S j qv.1 qv.2))
    (FDist.tv_prod_right_le
      (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2)
      (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
      (FDist.iid generalRaoFairBool n))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Projecting the auxiliary sample to Rao's variable `A R_{-i}` cannot increase the Alice
endpoint-to-true-fiber TV. -/
theorem _root_.Games.Game.generalRaoARMinusGivenAliceCoord_trueReferenceLaw_tv_le_rawFiber
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist.tv
        (G.generalRaoARMinusGivenAliceCoord n σ S hS j xy.1)
        (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy)
      ≤
    FDist.tv
        (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
        (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy) := by
  unfold generalRaoARMinusGivenAliceCoord generalRaoARMinusTrueReferenceLaw
  exact le_trans
    (FDist.tv_map_le
      (G.generalRaoSampleGivenAliceCoord n σ S hS j xy.1)
      (G.generalRaoSampleGivenCoordPair n σ S hS j xy)
      generalRaoARMinusOfSample)
    (G.generalRaoSampleGivenAliceCoord_trueReferenceLaw_tv_le_rawFiber n σ S hS j xy)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Projecting the auxiliary sample to Rao's variable `A R_{-i}` cannot increase the Bob
endpoint-to-true-fiber TV. -/
theorem _root_.Games.Game.generalRaoARMinusGivenBobCoord_trueReferenceLaw_tv_le_rawFiber
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (xy : X × Y) :
    FDist.tv
        (G.generalRaoARMinusGivenBobCoord n σ S hS j xy.2)
        (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy)
      ≤
    FDist.tv
        (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2)
        (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy) := by
  unfold generalRaoARMinusGivenBobCoord generalRaoARMinusTrueReferenceLaw
  exact le_trans
    (FDist.tv_map_le
      (G.generalRaoSampleGivenBobCoord n σ S hS j xy.2)
      (G.generalRaoSampleGivenCoordPair n σ S hS j xy)
      generalRaoARMinusOfSample)
    (G.generalRaoSampleGivenBobCoord_trueReferenceLaw_tv_le_rawFiber n σ S hS j xy)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The weighted Alice endpoint-to-true `A R_{-i}` error of Claim 30 is at most the weighted
raw question-fiber TV between the fibers given Alice's target question and given the target pair. -/
theorem _root_.Games.Game.generalRaoARMinusLeftTrueReferenceTvError_le_rawFiber
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j
      ≤
    ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
      FDist.tv
        (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
        (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy) := by
  classical
  unfold generalRaoARMinusLeftTrueReferenceTvError
  refine Finset.sum_le_sum ?_
  intro xy _hxy
  exact mul_le_mul_of_nonneg_left
    (by
      simpa [generalRaoARMinusTripleReferenceDA, generalRaoARMinusTripleReferenceDTrue] using
        G.generalRaoARMinusGivenAliceCoord_trueReferenceLaw_tv_le_rawFiber n σ S hS j xy)
    (NNReal.coe_nonneg _)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The weighted Bob endpoint-to-true `A R_{-i}` error of Claim 30 is at most the weighted raw
question-fiber TV between the fibers given the target pair and given Bob's target question. -/
theorem _root_.Games.Game.generalRaoARMinusRightTrueReferenceTvError_le_rawFiber
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j
      ≤
    ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
      FDist.tv
        (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
        (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2) := by
  classical
  unfold generalRaoARMinusRightTrueReferenceTvError
  refine Finset.sum_le_sum ?_
  intro xy _hxy
  have hraw := G.generalRaoARMinusGivenBobCoord_trueReferenceLaw_tv_le_rawFiber n σ S hS j xy
  have hsymm :
      FDist.tv
          (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy).val
          (G.generalRaoARMinusTripleReferenceDB n σ S hS j xy.2).val
        ≤
      FDist.tv
          (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
          (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2) := by
    simpa [generalRaoARMinusTripleReferenceDB, generalRaoARMinusTripleReferenceDTrue,
      FDist.tv_comm] using hraw
  exact mul_le_mul_of_nonneg_left hsymm (NNReal.coe_nonneg _)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If the averaged raw Alice question-fiber TV is at most `γ`, so is the averaged Alice
endpoint-to-true `A R_{-i}` error `generalRaoARMinusLeftTrueReferenceTvError`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusLeftTrueReferenceTvError_le_of_rawFiber
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {γ : ℝ}
    (hraw :
      avgOutside S
        (fun j =>
          ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
            FDist.tv
              (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
              (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy))
        ≤ γ) :
    avgOutside S
      (fun j => G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ := by
  exact le_trans
    (avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro j _hj
      exact G.generalRaoARMinusLeftTrueReferenceTvError_le_rawFiber n σ S hS j))
    hraw

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If the averaged raw Bob question-fiber TV is at most `γ`, so is the averaged Bob
endpoint-to-true `A R_{-i}` error `generalRaoARMinusRightTrueReferenceTvError`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusRightTrueReferenceTvError_le_of_rawFiber
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {γ : ℝ}
    (hraw :
      avgOutside S
        (fun j =>
          ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
            FDist.tv
              (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
              (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2))
        ≤ γ) :
    avgOutside S
      (fun j => G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ := by
  exact le_trans
    (avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro j _hj
      exact G.generalRaoARMinusRightTrueReferenceTvError_le_rawFiber n σ S hS j))
    hraw

end

end

end Games.Rao
