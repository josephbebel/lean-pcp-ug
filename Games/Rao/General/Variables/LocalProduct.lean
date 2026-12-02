import Probability.FDist.ConditionalPair
import Games.Rao.General.Variables.EndpointPublic
import Games.Rao.General.Variables.TrueCompletion

/-!
# Exact product completion for the general Rao construction

In the proof of Claim 30 of Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*, after `(X_i, Y_i)` and `(A, R_{-i})` are fixed each player completes his own question
vector independently, Alice with `generalRaoARMinusLeftViewKernel` (her questions given `X_i` and
`(A, R_{-i})`) and Bob with `generalRaoARMinusRightViewKernel`. This file proves that for Rao's
source the completion is exact: on every fiber of `((X_i, Y_i), A, R_{-i})` with positive mass
under the source conditioned on winning `S`, the product of the two kernels is the conditional law
of the pair of question vectors. By
`generalRaoARMinusTrueIdealError_eq_zero_of_localProduct`, the total variation distance
`generalRaoARMinusTrueIdealError` between this completion procedure, started from the law of
`(A, R_{-i})` given `(X_i, Y_i)`, and the conditioned question law is therefore zero.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [Nonempty X] [Nonempty Y]
variable [Nonempty A]

local instance _root_.Games.Game.localGeneralRaoSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.localSelectedAliceViewEventDecidable
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) :
    DecidablePred fun xs : Fin n → X =>
      generalRaoSelectedAliceFromLeftViews n σ S xs = a :=
  selectedAliceViewEventDecidable n σ S a

local instance _root_.Games.Game.localBobWinsViewEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) (r : GeneralRaoR X Y n) :
    DecidablePred fun ys : Fin n → Y =>
      G.generalRaoBobWinsGivenAliceSelected σ S a r ys :=
  bobWinsViewEventDecidable G n σ S a r

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
  [Nonempty X] [Nonempty Y] in
local instance _root_.Games.Game.localSelectedAnswersNonempty
    {n : ℕ} (S : Finset (Fin n)) : Nonempty (SelectedAnswers A S) :=
  ⟨fun _ => Classical.choice inferInstance⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y]
  [Nonempty X] [Nonempty Y] [Nonempty A] in
local instance _root_.Games.Game.localGeneralRaoRNonempty
    (n : ℕ) : Nonempty (GeneralRaoR X Y n) :=
  ⟨{ mask := fun _ => false
     question := fun _ => none
     side := fun _ => none }⟩

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [DecidableEq X] [DecidableEq Y] in
local instance _root_.Games.Game.localGeneralRaoSampleNonempty
    (n : ℕ) (S : Finset (Fin n)) :
    Nonempty (GeneralRaoSample X Y A n S) :=
  ⟨{ r := Classical.choice (localGeneralRaoRNonempty (X := X) (Y := Y) n)
     a := fun _ => Classical.choice inferInstance
     views := (fun _ => Classical.choice inferInstance,
       fun _ => Classical.choice inferInstance) }⟩

omit [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] [Nonempty A] in
/-- Under the Rao source conditioned on winning `S`, the target coordinate `(X_i, Y_i)` has the
same law as under the question vector conditioned on winning `S`. -/
theorem _root_.Games.Game.generalRaoSource_cond_winEvent_map_coord_eq_conditionedQuestions_coord
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 i) =
      (G.conditionedQuestionsOnWins n σ S hS).map fun q => q i := by
  classical
  rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
  exact
    FDist.prod_map_fst_fn
      (G.conditionedQuestionsOnWins n σ S hS)
      (FDist.iid generalRaoFairBool n)
      (fun q => q i)

omit [DecidableEq X] [DecidableEq Y] in
/-- Under the Rao source conditioned on winning `S`, the conditional law of `(A, R_{-i})` given
`(X_i, Y_i) = xy` is `generalRaoARMinusTrueReferenceLaw`. -/
theorem _root_.Games.Game.generalRaoSource_cond_winEvent_condLawGiven_coord_arMinus_eq_trueReferenceLaw
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 i)
        (fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
        xy =
      G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy := by
  classical
  let : Nonempty (SelectedAnswers A S × GeneralRaoR X Y n) :=
    FDist.nonempty_of_fdist (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy)
  let Q : FDist (Fin n → X × Y) := G.conditionedQuestionsOnWins n σ S hS
  let M : FDist (Fin n → Bool) := FDist.iid generalRaoFairBool n
  calc
    FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 i)
        (fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
        xy =
      FDist.condLawGiven
        (Q.prod M)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 i)
        (fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
        xy := by
          rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask
            n σ S hS hW]
    _ =
      (((Q.map fun q => (q i, q)).condFst xy).prod M).map
        (fun qv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i qv.1 qv.2)) := by
          exact
            FDist.condLawGiven_prod_fst_event_map
              Q M
              (fun q => q i)
              (fun qv =>
                generalRaoARMinusOfSample (G.generalRaoSample n σ S i qv.1 qv.2))
              xy hxy
    _ = G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy := by
          unfold generalRaoARMinusTrueReferenceLaw generalRaoSampleGivenCoordPair
            conditionedRawQuestionsGivenCoordPair conditionedRawQuestionsWithCoordPair
          dsimp [Q, M]
          rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] in
/-- If `X_i = x` has positive mass after conditioning on winning `S`, the Rao sample law given
Alice's target question, `generalRaoSampleGivenAliceCoord`, is the conditional law of the sample
given `X_i = x` under the Rao source conditioned on winning `S`. -/
theorem _root_.Games.Game.generalRaoSampleGivenAliceCoord_eq_condLawGiven_left_of_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X)
    (hx : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qx q i).p x ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    G.generalRaoSampleGivenAliceCoord n σ S hS i x =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qx rv.1 i)
        (fun rv => G.generalRaoSample n σ S i rv.1 rv.2)
        x := by
  classical
  let Q : FDist (Fin n → X × Y) := G.conditionedQuestionsOnWins n σ S hS
  let M : FDist (Fin n → Bool) := FDist.iid generalRaoFairBool n
  rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
  unfold generalRaoSampleGivenAliceCoord conditionedRawQuestionsGivenAliceCoord
    conditionedRawQuestionsWithAliceCoord
  change
    (((Q.map fun q => (qx q i, q)).condFst x).prod M).map
        (fun qv => G.generalRaoSample n σ S i qv.1 qv.2) =
      FDist.condLawGiven (Q.prod M)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qx rv.1 i)
        (fun rv => G.generalRaoSample n σ S i rv.1 rv.2) x
  rw [← FDist.condLawGiven_prod_fst_event_map
    Q M
    (fun q => qx q i)
    (fun rv => G.generalRaoSample n σ S i rv.1 rv.2)
    x hx]

omit [DecidableEq X] [DecidableEq Y] in
/-- If `Y_i = y` has positive mass after conditioning on winning `S`, the Rao sample law given
Bob's target question, `generalRaoSampleGivenBobCoord`, is the conditional law of the sample given
`Y_i = y` under the Rao source conditioned on winning `S`. -/
theorem _root_.Games.Game.generalRaoSampleGivenBobCoord_eq_condLawGiven_right_of_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y)
    (hy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qy q i).p y ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    G.generalRaoSampleGivenBobCoord n σ S hS i y =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qy rv.1 i)
        (fun rv => G.generalRaoSample n σ S i rv.1 rv.2)
        y := by
  classical
  let Q : FDist (Fin n → X × Y) := G.conditionedQuestionsOnWins n σ S hS
  let M : FDist (Fin n → Bool) := FDist.iid generalRaoFairBool n
  rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
  unfold generalRaoSampleGivenBobCoord conditionedRawQuestionsGivenBobCoord
    conditionedRawQuestionsWithBobCoord
  change
    (((Q.map fun q => (qy q i, q)).condFst y).prod M).map
        (fun qv => G.generalRaoSample n σ S i qv.1 qv.2) =
      FDist.condLawGiven (Q.prod M)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qy rv.1 i)
        (fun rv => G.generalRaoSample n σ S i rv.1 rv.2) y
  rw [← FDist.condLawGiven_prod_fst_event_map
    Q M
    (fun q => qy q i)
    (fun rv => G.generalRaoSample n σ S i rv.1 rv.2)
    y hy]

omit [DecidableEq X] [DecidableEq Y] in
/-- If `X_i = x` has positive mass after conditioning on winning `S`, the law of `(A, R_{-i})`
given Alice's target question is its conditional law given `X_i = x` under the Rao source
conditioned on winning `S`. -/
theorem _root_.Games.Game.generalRaoARMinusGivenAliceCoord_eq_condLawGiven_left_of_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X)
    (hx : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qx q i).p x ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    G.generalRaoARMinusGivenAliceCoord n σ S hS i x =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qx rv.1 i)
        (fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
        x := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Left : ((Fin n → X × Y) × (Fin n → Bool)) → X := fun rv => qx rv.1 i
  let Sample : ((Fin n → X × Y) × (Fin n → Bool)) → GeneralRaoSample X Y A n S :=
    fun rv => G.generalRaoSample n σ S i rv.1 rv.2
  have hxFine : (μ.map Left).p x ≠ 0 := by
    dsimp [μ, Left]
    rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
    rw [FDist.prod_map_fst_fn
      (G.conditionedQuestionsOnWins n σ S hS)
      (FDist.iid generalRaoFairBool n)
      (fun q => qx q i)]
    exact hx
  unfold generalRaoARMinusGivenAliceCoord
  rw [G.generalRaoSampleGivenAliceCoord_eq_condLawGiven_left_of_pos n σ S hS i x hx hW]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := μ)
    (Fine := Left)
    (Zvar := Sample)
    (g := generalRaoARMinusOfSample)
    (f := x)
    hxFine]

omit [DecidableEq X] [DecidableEq Y] in
/-- If `Y_i = y` has positive mass after conditioning on winning `S`, the law of `(A, R_{-i})`
given Bob's target question is its conditional law given `Y_i = y` under the Rao source conditioned
on winning `S`. -/
theorem _root_.Games.Game.generalRaoARMinusGivenBobCoord_eq_condLawGiven_right_of_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y)
    (hy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qy q i).p y ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    G.generalRaoARMinusGivenBobCoord n σ S hS i y =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => qy rv.1 i)
        (fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
        y := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Right : ((Fin n → X × Y) × (Fin n → Bool)) → Y := fun rv => qy rv.1 i
  let Sample : ((Fin n → X × Y) × (Fin n → Bool)) → GeneralRaoSample X Y A n S :=
    fun rv => G.generalRaoSample n σ S i rv.1 rv.2
  have hyFine : (μ.map Right).p y ≠ 0 := by
    dsimp [μ, Right]
    rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
    rw [FDist.prod_map_fst_fn
      (G.conditionedQuestionsOnWins n σ S hS)
      (FDist.iid generalRaoFairBool n)
      (fun q => qy q i)]
    exact hy
  unfold generalRaoARMinusGivenBobCoord
  rw [G.generalRaoSampleGivenBobCoord_eq_condLawGiven_right_of_pos n σ S hS i y hy hW]
  rw [FDist.condLawGiven_map_of_fine_pos
    (μ := μ)
    (Fine := Right)
    (Zvar := Sample)
    (g := generalRaoARMinusOfSample)
    (f := y)
    hyFine]

omit [DecidableEq X] [DecidableEq Y] in
/-- An atom `ζ` with positive mass in the law of `(A, R_{-i})` given `(X_i, Y_i) = xy` gives
positive mass to `((X_i, Y_i), (A, R_{-i})) = (xy, ζ)` under the Rao source conditioned on winning
`S`. -/
theorem _root_.Games.Game.generalRaoARMinusTrueReferenceLaw_pos_to_source_coordPairARMinus_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hζ : (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy).p ζ ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
      (G.generalRaoCoordPairARMinusVar σ S i)).p (xy, ζ) ≠ 0 := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y := fun rv => rv.1 i
  let Base : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)
  let : Nonempty (SelectedAnswers A S × GeneralRaoR X Y n) :=
    FDist.nonempty_of_fdist (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy)
  have hf : (μ.map Fine).p xy ≠ 0 := by
    dsimp [μ, Fine]
    rw [G.generalRaoSource_cond_winEvent_map_coord_eq_conditionedQuestions_coord
      n σ S hS i hW]
    exact hxy
  have hcond :
      FDist.condLawGiven μ Fine Base xy =
        G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy := by
    dsimp [μ, Fine, Base]
    exact
      G.generalRaoSource_cond_winEvent_condLawGiven_coord_arMinus_eq_trueReferenceLaw
        n σ S hS i xy hxy hW
  have hb : (FDist.condLawGiven μ Fine Base xy).p ζ ≠ 0 := by
    rw [hcond]
    exact hζ
  have hpair :
      (μ.map fun rv => (Fine rv, Base rv)).p (xy, ζ) ≠ 0 :=
    FDist.pair_map_ne_zero_of_condLawGiven_ne_zero_event μ Fine Base xy ζ hf hb
  simpa [μ, Fine, Base, generalRaoCoordPairARMinusVar] using hpair

omit [DecidableEq X] [DecidableEq Y] in
/-- An atom with positive mass in the law of `(A, R_{-i})` given `(X_i, Y_i) = xy` has positive
mass in the law of `(A, R_{-i})` given `X_i = xy.1`. -/
theorem _root_.Games.Game.generalRaoARMinusTrueReferenceLaw_pos_to_left_arMinus_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hζ : (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy).p ζ ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    (G.generalRaoARMinusGivenAliceCoord n σ S hS i xy.1).p ζ ≠ 0 := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Left : ((Fin n → X × Y) × (Fin n → Bool)) → X := fun rv => qx rv.1 i
  let Base : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)
  have hx : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qx q i).p xy.1 ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        Prod.fst hxy
    simpa [FDist.map_map, qx] using hmap
  have hxFine : (μ.map Left).p xy.1 ≠ 0 := by
    dsimp [μ, Left]
    rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
    rw [FDist.prod_map_fst_fn
      (G.conditionedQuestionsOnWins n σ S hS)
      (FDist.iid generalRaoFairBool n)
      (fun q => qx q i)]
    exact hx
  have hpairFull :
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (G.generalRaoCoordPairARMinusVar σ S i)).p (xy, ζ) ≠ 0 :=
    G.generalRaoARMinusTrueReferenceLaw_pos_to_source_coordPairARMinus_pos
      n σ S hS i xy ζ hxy hζ hW
  have hpairLeft :
      (μ.map fun rv => (Left rv, Base rv)).p (xy.1, ζ) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
          (G.generalRaoCoordPairARMinusVar σ S i))
        (fun d : (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) => (d.1.1, d.2))
        hpairFull
    simpa [μ, Left, Base, FDist.map_map, generalRaoCoordPairARMinusVar, qx] using hmap
  have hcond :
      (FDist.condLawGiven μ Left Base xy.1).p ζ ≠ 0 :=
    FDist.condLawGiven_ne_zero_of_pair_map_ne_zero_event
      μ Left Base xy.1 ζ hxFine hpairLeft
  have heq :=
    G.generalRaoARMinusGivenAliceCoord_eq_condLawGiven_left_of_pos
      n σ S hS i xy.1 hx hW
  rw [heq]
  exact hcond

omit [DecidableEq X] [DecidableEq Y] in
/-- An atom with positive mass in the law of `(A, R_{-i})` given `(X_i, Y_i) = xy` has positive
mass in the law of `(A, R_{-i})` given `Y_i = xy.2`. -/
theorem _root_.Games.Game.generalRaoARMinusTrueReferenceLaw_pos_to_right_arMinus_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hζ : (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy).p ζ ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    (G.generalRaoARMinusGivenBobCoord n σ S hS i xy.2).p ζ ≠ 0 := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Right : ((Fin n → X × Y) × (Fin n → Bool)) → Y := fun rv => qy rv.1 i
  let Base : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)
  have hy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qy q i).p xy.2 ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        Prod.snd hxy
    simpa [FDist.map_map, qy] using hmap
  have hyFine : (μ.map Right).p xy.2 ≠ 0 := by
    dsimp [μ, Right]
    rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
    rw [FDist.prod_map_fst_fn
      (G.conditionedQuestionsOnWins n σ S hS)
      (FDist.iid generalRaoFairBool n)
      (fun q => qy q i)]
    exact hy
  have hpairFull :
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (G.generalRaoCoordPairARMinusVar σ S i)).p (xy, ζ) ≠ 0 :=
    G.generalRaoARMinusTrueReferenceLaw_pos_to_source_coordPairARMinus_pos
      n σ S hS i xy ζ hxy hζ hW
  have hpairRight :
      (μ.map fun rv => (Right rv, Base rv)).p (xy.2, ζ) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
          (G.generalRaoCoordPairARMinusVar σ S i))
        (fun d : (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) => (d.1.2, d.2))
        hpairFull
    simpa [μ, Right, Base, FDist.map_map, generalRaoCoordPairARMinusVar, qy] using hmap
  have hcond :
      (FDist.condLawGiven μ Right Base xy.2).p ζ ≠ 0 :=
    FDist.condLawGiven_ne_zero_of_pair_map_ne_zero_event
      μ Right Base xy.2 ζ hyFine hpairRight
  have heq :=
    G.generalRaoARMinusGivenBobCoord_eq_condLawGiven_right_of_pos
      n σ S hS i xy.2 hy hW
  rw [heq]
  exact hcond

omit [DecidableEq X] [DecidableEq Y] in
/-- On a positive fiber `(X_i, (A, R_{-i})) = (x, ζ)`, Alice's completion kernel is the conditional
law of her question vector given `(X_i, (A, R_{-i})) = (x, ζ)` under the Rao source conditioned on
winning `S`. -/
theorem _root_.Games.Game.generalRaoARMinusLeftViewKernel_eq_condLawGiven_left_arMinus_of_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (x : X) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hx : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qx q i).p x ≠ 0)
    (hζ : (G.generalRaoARMinusGivenAliceCoord n σ S hS i x).p ζ ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    G.generalRaoARMinusLeftViewKernel n σ S hS i x ζ =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          (qx rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => qx rv.1)
        (x, ζ) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Left : ((Fin n → X × Y) × (Fin n → Bool)) → X := fun rv => qx rv.1 i
  let Sample : ((Fin n → X × Y) × (Fin n → Bool)) → GeneralRaoSample X Y A n S :=
    fun rv => G.generalRaoSample n σ S i rv.1 rv.2
  let Base : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoARMinusOfSample (Sample rv)
  let PhiView : ((Fin n → X × Y) × (Fin n → Bool)) → Fin n → X :=
    fun rv => G.generalRaoPhi n i x (Sample rv)
  let RawView : ((Fin n → X × Y) × (Fin n → Bool)) → Fin n → X := fun rv => qx rv.1
  have hxFine : (μ.map Left).p x ≠ 0 := by
    dsimp [μ, Left]
    rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
    rw [FDist.prod_map_fst_fn
      (G.conditionedQuestionsOnWins n σ S hS)
      (FDist.iid generalRaoFairBool n)
      (fun q => qx q i)]
    exact hx
  have hbaseEq :
      G.generalRaoARMinusGivenAliceCoord n σ S hS i x =
        FDist.condLawGiven μ Left Base x := by
    dsimp [μ, Left, Base, Sample]
    exact G.generalRaoARMinusGivenAliceCoord_eq_condLawGiven_left_of_pos
      n σ S hS i x hx hW
  have hζBase : (FDist.condLawGiven μ Left Base x).p ζ ≠ 0 := by
    rw [← hbaseEq]
    exact hζ
  have hkernel :
      G.generalRaoARMinusLeftViewKernel n σ S hS i x ζ =
        (FDist.condLawGiven μ Left (fun rv => (Base rv, PhiView rv)) x).condFst ζ := by
    unfold generalRaoARMinusLeftViewKernel
    change
      (((G.generalRaoSampleGivenAliceCoord n σ S hS i x).map
        (fun ω => (generalRaoARMinusOfSample ω, G.generalRaoPhi n i x ω))).condFst ζ) =
        (FDist.condLawGiven μ Left (fun rv => (Base rv, PhiView rv)) x).condFst ζ
    rw [G.generalRaoSampleGivenAliceCoord_eq_condLawGiven_left_of_pos
      n σ S hS i x hx hW]
    rw [FDist.condLawGiven_map_of_fine_pos
      (μ := μ)
      (Fine := Left)
      (Zvar := Sample)
      (g := fun ω => (generalRaoARMinusOfSample ω, G.generalRaoPhi n i x ω))
      (f := x)
      hxFine]
  have hraw :
      FDist.condLawGiven μ Left (fun rv => (Base rv, PhiView rv)) x =
        FDist.condLawGiven μ Left (fun rv => (Base rv, RawView rv)) x := by
    exact
      FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        μ Left
        (fun rv => (Base rv, PhiView rv))
        (fun rv => (Base rv, RawView rv))
        x hxFine
        (by
          intro rv hleft
          dsimp [PhiView, RawView, Sample]
          have hphi :
              G.generalRaoPhi n i x (G.generalRaoSample n σ S i rv.1 rv.2) =
                qx rv.1 := by
            rw [← hleft]
            exact G.generalRaoPhi_sample_left n σ S i rv.1 rv.2
          simp [hphi])
  calc
    G.generalRaoARMinusLeftViewKernel n σ S hS i x ζ =
        (FDist.condLawGiven μ Left (fun rv => (Base rv, PhiView rv)) x).condFst ζ :=
          hkernel
    _ = (FDist.condLawGiven μ Left (fun rv => (Base rv, RawView rv)) x).condFst ζ := by
          rw [hraw]
    _ = FDist.condLawGiven μ (fun rv => (Left rv, Base rv)) RawView (x, ζ) := by
          exact FDist.condLawGiven_pair_condFst_eq_of_pos μ Left Base RawView x ζ
            hxFine hζBase
    _ =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          (qx rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => qx rv.1)
        (x, ζ) := by
          rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- On a positive fiber `(Y_i, (A, R_{-i})) = (y, ζ)`, Bob's completion kernel is the conditional
law of his question vector given `(Y_i, (A, R_{-i})) = (y, ζ)` under the Rao source conditioned on
winning `S`. -/
theorem _root_.Games.Game.generalRaoARMinusRightViewKernel_eq_condLawGiven_right_arMinus_of_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (y : Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qy q i).p y ≠ 0)
    (hζ : (G.generalRaoARMinusGivenBobCoord n σ S hS i y).p ζ ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    G.generalRaoARMinusRightViewKernel n σ S hS i y ζ =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          (qy rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => qy rv.1)
        (y, ζ) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Right : ((Fin n → X × Y) × (Fin n → Bool)) → Y := fun rv => qy rv.1 i
  let Sample : ((Fin n → X × Y) × (Fin n → Bool)) → GeneralRaoSample X Y A n S :=
    fun rv => G.generalRaoSample n σ S i rv.1 rv.2
  let Base : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoARMinusOfSample (Sample rv)
  let PsiView : ((Fin n → X × Y) × (Fin n → Bool)) → Fin n → Y :=
    fun rv => G.generalRaoPsi n i y (Sample rv)
  let RawView : ((Fin n → X × Y) × (Fin n → Bool)) → Fin n → Y := fun rv => qy rv.1
  have hyFine : (μ.map Right).p y ≠ 0 := by
    dsimp [μ, Right]
    rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask n σ S hS hW]
    rw [FDist.prod_map_fst_fn
      (G.conditionedQuestionsOnWins n σ S hS)
      (FDist.iid generalRaoFairBool n)
      (fun q => qy q i)]
    exact hy
  have hbaseEq :
      G.generalRaoARMinusGivenBobCoord n σ S hS i y =
        FDist.condLawGiven μ Right Base y := by
    dsimp [μ, Right, Base, Sample]
    exact G.generalRaoARMinusGivenBobCoord_eq_condLawGiven_right_of_pos
      n σ S hS i y hy hW
  have hζBase : (FDist.condLawGiven μ Right Base y).p ζ ≠ 0 := by
    rw [← hbaseEq]
    exact hζ
  have hkernel :
      G.generalRaoARMinusRightViewKernel n σ S hS i y ζ =
        (FDist.condLawGiven μ Right (fun rv => (Base rv, PsiView rv)) y).condFst ζ := by
    unfold generalRaoARMinusRightViewKernel
    change
      (((G.generalRaoSampleGivenBobCoord n σ S hS i y).map
        (fun ω => (generalRaoARMinusOfSample ω, G.generalRaoPsi n i y ω))).condFst ζ) =
        (FDist.condLawGiven μ Right (fun rv => (Base rv, PsiView rv)) y).condFst ζ
    rw [G.generalRaoSampleGivenBobCoord_eq_condLawGiven_right_of_pos
      n σ S hS i y hy hW]
    rw [FDist.condLawGiven_map_of_fine_pos
      (μ := μ)
      (Fine := Right)
      (Zvar := Sample)
      (g := fun ω => (generalRaoARMinusOfSample ω, G.generalRaoPsi n i y ω))
      (f := y)
      hyFine]
  have hraw :
      FDist.condLawGiven μ Right (fun rv => (Base rv, PsiView rv)) y =
        FDist.condLawGiven μ Right (fun rv => (Base rv, RawView rv)) y := by
    exact
      FDist.condFst_congr_on_fiber_of_marginal_ne_zero
        μ Right
        (fun rv => (Base rv, PsiView rv))
        (fun rv => (Base rv, RawView rv))
        y hyFine
        (by
          intro rv hright
          dsimp [PsiView, RawView, Sample]
          have hpsi :
              G.generalRaoPsi n i y (G.generalRaoSample n σ S i rv.1 rv.2) =
                qy rv.1 := by
            rw [← hright]
            exact G.generalRaoPsi_sample_right n σ S i rv.1 rv.2
          simp [hpsi])
  calc
    G.generalRaoARMinusRightViewKernel n σ S hS i y ζ =
        (FDist.condLawGiven μ Right (fun rv => (Base rv, PsiView rv)) y).condFst ζ :=
          hkernel
    _ = (FDist.condLawGiven μ Right (fun rv => (Base rv, RawView rv)) y).condFst ζ := by
          rw [hraw]
    _ = FDist.condLawGiven μ (fun rv => (Right rv, Base rv)) RawView (y, ζ) := by
          exact FDist.condLawGiven_pair_condFst_eq_of_pos μ Right Base RawView y ζ
            hyFine hζBase
    _ =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
          (qy rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => qy rv.1)
        (y, ζ) := by
          rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- Under the Rao source conditioned on winning `S`, the conditional law of
`((A, R_{-i}), question vectors)` given `(X_i, Y_i) = xy` is the Rao sample law given
`(X_i, Y_i) = xy` with the target coordinate of both views overwritten by `xy`. -/
theorem _root_.Games.Game.generalRaoSource_cond_winEvent_condLawGiven_coord_arMinus_views_eq_trueReferenceViews
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 i)
        (fun rv =>
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2),
            generalRaoSourceViews rv))
        xy =
      (G.generalRaoSampleGivenCoordPair n σ S hS i xy).map
        (fun ω =>
          (generalRaoARMinusOfSample ω,
            (G.generalRaoPhi n i xy.1 ω, G.generalRaoPsi n i xy.2 ω))) := by
  classical
  let : Nonempty (SelectedAnswers A S × GeneralRaoR X Y n) :=
    FDist.nonempty_of_fdist (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy)
  let : Nonempty
      ((SelectedAnswers A S × GeneralRaoR X Y n) × ((Fin n → X) × (Fin n → Y))) :=
    ⟨(Classical.choice inferInstance,
      (fun _ => G.generalRaoDefaultQuestion.1, fun _ => G.generalRaoDefaultQuestion.2))⟩
  let Q : FDist (Fin n → X × Y) := G.conditionedQuestionsOnWins n σ S hS
  let M : FDist (Fin n → Bool) := FDist.iid generalRaoFairBool n
  let Qxy : FDist (Fin n → X × Y) :=
    G.conditionedRawQuestionsGivenCoordPair n σ S hS i xy
  let leftMap : (Fin n → X × Y) × (Fin n → Bool) →
      (SelectedAnswers A S × GeneralRaoR X Y n) × ((Fin n → X) × (Fin n → Y)) :=
    fun qv =>
      (generalRaoARMinusOfSample (G.generalRaoSample n σ S i qv.1 qv.2),
        (qx qv.1, qy qv.1))
  let rightMap : (Fin n → X × Y) × (Fin n → Bool) →
      (SelectedAnswers A S × GeneralRaoR X Y n) × ((Fin n → X) × (Fin n → Y)) :=
    fun qv =>
      let ω := G.generalRaoSample n σ S i qv.1 qv.2
      (generalRaoARMinusOfSample ω,
        (G.generalRaoPhi n i xy.1 ω, G.generalRaoPsi n i xy.2 ω))
  have hmaps : (Qxy.prod M).map leftMap = (Qxy.prod M).map rightMap := by
    refine FDist.map_congr_of_pos (Qxy.prod M) leftMap rightMap ?_
    intro qv hqv
    have hq : Qxy.p qv.1 ≠ 0 := by
      intro hzero
      rw [FDist.prod_apply, hzero, zero_mul] at hqv
      exact hqv rfl
    have hcoord : qv.1 i = xy :=
      G.conditionedRawQuestionsGivenCoordPair_pos_coord_eq n σ S hS i xy hxy hq
    have hx : qx qv.1 i = xy.1 := congrArg Prod.fst hcoord
    have hy : qy qv.1 i = xy.2 := congrArg Prod.snd hcoord
    have hphi :
        G.generalRaoPhi n i xy.1 (G.generalRaoSample n σ S i qv.1 qv.2) =
          qx qv.1 := by
      rw [← hx]
      exact G.generalRaoPhi_sample_left n σ S i qv.1 qv.2
    have hpsi :
        G.generalRaoPsi n i xy.2 (G.generalRaoSample n σ S i qv.1 qv.2) =
          qy qv.1 := by
      rw [← hy]
      exact G.generalRaoPsi_sample_right n σ S i qv.1 qv.2
    simp [leftMap, rightMap, hphi, hpsi]
  calc
    FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 i)
        (fun rv =>
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2),
            generalRaoSourceViews rv))
        xy =
      FDist.condLawGiven
        (Q.prod M)
        (fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1 i)
        (fun rv =>
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2),
            generalRaoSourceViews rv))
        xy := by
          rw [G.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask
            n σ S hS hW]
    _ =
      (((Q.map fun q => (q i, q)).condFst xy).prod M).map
        (fun qv =>
          (generalRaoARMinusOfSample (G.generalRaoSample n σ S i qv.1 qv.2),
            generalRaoSourceViews (qv.1, qv.2))) := by
          exact
            FDist.condLawGiven_prod_fst_event_map
              Q M
              (fun q => q i)
              (fun qv =>
                (generalRaoARMinusOfSample (G.generalRaoSample n σ S i qv.1 qv.2),
                  generalRaoSourceViews (qv.1, qv.2)))
              xy hxy
    _ = (Qxy.prod M).map leftMap := by
          dsimp [Qxy, Q, M, leftMap, generalRaoSourceViews,
            conditionedRawQuestionsGivenCoordPair, conditionedRawQuestionsWithCoordPair]
    _ = (Qxy.prod M).map rightMap := hmaps
    _ =
      (G.generalRaoSampleGivenCoordPair n σ S hS i xy).map
        (fun ω =>
          (generalRaoARMinusOfSample ω,
            (G.generalRaoPhi n i xy.1 ω, G.generalRaoPsi n i xy.2 ω))) := by
          unfold generalRaoSampleGivenCoordPair
          dsimp [Qxy, M, rightMap]
          rw [FDist.map_map]

omit [DecidableEq X] [DecidableEq Y] in
/-- Conditioning the law of `((A, R_{-i}), overwritten views)` given `(X_i, Y_i) = xy` on a
positive atom `ζ` of `(A, R_{-i})` agrees with conditioning the Rao source conditioned on winning
`S` directly on `((X_i, Y_i), (A, R_{-i})) = (xy, ζ)`. -/
theorem _root_.Games.Game.generalRaoTrueReferenceLaw_views_condFst_eq_condLawGiven_coordPairARMinus_of_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hζ : (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy).p ζ ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    ((G.generalRaoSampleGivenCoordPair n σ S hS i xy).map
        (fun ω =>
          (generalRaoARMinusOfSample ω,
            (G.generalRaoPhi n i xy.1 ω, G.generalRaoPsi n i xy.2 ω)))).condFst ζ =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (G.generalRaoCoordPairARMinusVar σ S i)
        generalRaoSourceViews
        (xy, ζ) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) → X × Y := fun rv => rv.1 i
  let Base : ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)
  let Zvar : ((Fin n → X × Y) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    generalRaoSourceViews
  have hf : (μ.map Fine).p xy ≠ 0 := by
    dsimp [μ, Fine]
    rw [G.generalRaoSource_cond_winEvent_map_coord_eq_conditionedQuestions_coord
      n σ S hS i hW]
    exact hxy
  have hbase :
      FDist.condLawGiven μ Fine Base xy =
        G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy := by
    dsimp [μ, Fine, Base]
    exact
      G.generalRaoSource_cond_winEvent_condLawGiven_coord_arMinus_eq_trueReferenceLaw
        n σ S hS i xy hxy hW
  have hb : (FDist.condLawGiven μ Fine Base xy).p ζ ≠ 0 := by
    rw [hbase]
    exact hζ
  have hviews :
      FDist.condLawGiven μ Fine (fun rv => (Base rv, Zvar rv)) xy =
        (G.generalRaoSampleGivenCoordPair n σ S hS i xy).map
          (fun ω =>
            (generalRaoARMinusOfSample ω,
              (G.generalRaoPhi n i xy.1 ω, G.generalRaoPsi n i xy.2 ω))) := by
    dsimp [μ, Fine, Base, Zvar]
    exact
      G.generalRaoSource_cond_winEvent_condLawGiven_coord_arMinus_views_eq_trueReferenceViews
        n σ S hS i xy hxy hW
  calc
    ((G.generalRaoSampleGivenCoordPair n σ S hS i xy).map
        (fun ω =>
          (generalRaoARMinusOfSample ω,
            (G.generalRaoPhi n i xy.1 ω, G.generalRaoPsi n i xy.2 ω)))).condFst ζ =
      (FDist.condLawGiven μ Fine (fun rv => (Base rv, Zvar rv)) xy).condFst ζ := by
          rw [hviews]
    _ = FDist.condLawGiven μ (fun rv => (Fine rv, Base rv)) Zvar (xy, ζ) := by
          exact FDist.condLawGiven_pair_condFst_eq_of_pos μ Fine Base Zvar xy ζ hf hb
    _ =
      FDist.condLawGiven
        ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
        (G.generalRaoCoordPairARMinusVar σ S i)
        generalRaoSourceViews
        (xy, ζ) := by
          rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- An atom `ζ` with positive mass in the law of `(A, R_{-i})` given `(X_i, Y_i) = xy` gives
positive mass to `((X_i, Y_i), R_{-i}) = (xy, ζ.2)` under Rao's unconditioned source. -/
theorem _root_.Games.Game.generalRaoARMinusTrueReferenceLaw_pos_to_pairPublic_pos
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y)
    (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hζ : (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy).p ζ ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    ((G.generalRaoSource n).map fun rv => generalRaoPairPublicVar S i rv).p
      (xy, ζ.2) ≠ 0 := by
  classical
  have hpairPos :
      (((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW).map
        (G.generalRaoCoordPairARMinusVar σ S i)).p (xy, ζ) ≠ 0 :=
    G.generalRaoARMinusTrueReferenceLaw_pos_to_source_coordPairARMinus_pos
      n σ S hS i xy ζ hxy hζ hW
  have hwfine :
      (G.generalRaoSource n).probNNReal
        (fun rv => G.generalRaoSourceWinEvent σ S rv ∧
          G.generalRaoCoordPairARMinusVar σ S i rv = (xy, ζ)) ≠ 0 := by
    intro hzero
    apply hpairPos
    rw [FDist.cond_map_apply_event
      (G.generalRaoSource n) (G.generalRaoSourceWinEvent σ S) hW
      (G.generalRaoCoordPairARMinusVar σ S i) (xy, ζ)]
    simp [hzero]
  rw [FDist.map_apply]
  exact
    FDist.probNNReal_ne_zero_of_mono_event
      (G.generalRaoSource n)
      (fun rv => G.generalRaoSourceWinEvent σ S rv ∧
        G.generalRaoCoordPairARMinusVar σ S i rv = (xy, ζ))
      (fun rv => generalRaoPairPublicVar S i rv = (xy, ζ.2))
      (by
        intro rv hrv
        rcases hrv with ⟨_hWrv, hfine⟩
        dsimp [generalRaoCoordPairARMinusVar, generalRaoPairPublicVar] at hfine ⊢
        apply Prod.ext
        · exact (Prod.ext_iff.mp hfine).1
        · have hζrv :
              generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ :=
            (Prod.ext_iff.mp hfine).2
          simpa [generalRaoARMinusOfSample, generalRaoSample] using congrArg Prod.snd hζrv)
      hwfine

omit [DecidableEq X] [DecidableEq Y] in
/-- On a positive fiber `((X_i, Y_i), (A, R_{-i})) = (xy, ζ)`, Alice's completion kernel is the
law of her question vector in the fixed fiber `((X_i, Y_i), R_{-i}) = (xy, ζ.2)` of the
unconditioned source, conditioned on her selected answers being `ζ.1`. -/
theorem _root_.Games.Game.generalRaoARMinusLeftViewKernel_eq_pairLeftViewFiber_cond_of_pos
    [Nonempty B]
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y)
    (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hζ : (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy).p ζ ≠ 0)
    (haPair :
      (G.generalRaoPairLeftViewFiber S i (xy, ζ.2)).probNNReal
        (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0) :
    G.generalRaoARMinusLeftViewKernel n σ S hS i xy.1 ζ =
      (G.generalRaoPairLeftViewFiber S i (xy, ζ.2)).cond
        (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) haPair := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
      (by
        rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
        exact hS)
  let PairFine : ((Fin n → X × Y) × (Fin n → Bool)) →
      (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    G.generalRaoCoordPairARMinusVar σ S i
  let LeftFine : ((Fin n → X × Y) × (Fin n → Bool)) →
      X × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun rv =>
      (qx rv.1 i,
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let Aevent : (Fin n → X) → Prop :=
    fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys
  let PairL : FDist (Fin n → X) :=
    G.generalRaoPairLeftViewFiber S i (xy, ζ.2)
  let LeftL : FDist (Fin n → X) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoLeftPublicVar S i rv, qx rv.1)).condFst (xy.1, ζ.2)
  let LeftR : FDist (Fin n → Y) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoLeftPublicVar S i rv, qy rv.1)).condFst (xy.1, ζ.2)
  let LeftJ : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoLeftPublicVar S i rv, (qx rv.1, qy rv.1))).condFst (xy.1, ζ.2)
  have hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  have hx : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qx q i).p xy.1 ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        Prod.fst hxy
    simpa [FDist.map_map, qx] using hmap
  have hζLeft :
      (G.generalRaoARMinusGivenAliceCoord n σ S hS i xy.1).p ζ ≠ 0 :=
    G.generalRaoARMinusTrueReferenceLaw_pos_to_left_arMinus_pos
      n σ S hS i xy ζ hxy hζ hW
  have hleftKernel :=
    G.generalRaoARMinusLeftViewKernel_eq_condLawGiven_left_arMinus_of_pos
      n σ S hS i xy.1 ζ hx hζLeft hW
  have hpairPos :
      (μ.map PairFine).p (xy, ζ) ≠ 0 := by
    dsimp [μ, PairFine]
    exact
      G.generalRaoARMinusTrueReferenceLaw_pos_to_source_coordPairARMinus_pos
        n σ S hS i xy ζ hxy hζ hW
  have hcPair :
      ((G.generalRaoSource n).map fun rv => generalRaoPairPublicVar S i rv).p
        (xy, ζ.2) ≠ 0 :=
    G.generalRaoARMinusTrueReferenceLaw_pos_to_pairPublic_pos
      n σ S hS i xy ζ hxy hζ hW
  have hcLeft :
      ((G.generalRaoSource n).map (generalRaoLeftPublicVar S i)).p (xy.1, ζ.2) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.generalRaoSource n).map fun rv => generalRaoPairPublicVar S i rv)
        (fun c : (X × Y) × GeneralRaoR X Y n => (c.1.1, c.2))
        (a := (xy, ζ.2))
        hcPair
    simpa [FDist.map_map, generalRaoPairPublicVar, generalRaoLeftPublicVar, qx] using hmap
  have hleftBase :
      PairL = LeftL := by
    dsimp [PairL, LeftL, generalRaoPairLeftViewFiber]
    exact G.generalRaoPairPublic_leftViews_condFst_eq_leftPublic_leftViews_condFst
      n S i xy ζ.2 hcPair
  have haLeft : LeftL.probNNReal Aevent ≠ 0 := by
    intro hzero
    apply haPair
    change PairL.probNNReal Aevent = 0
    have hbaseProb : PairL.probNNReal Aevent = LeftL.probNNReal Aevent := by
      rw [hleftBase]
    exact hbaseProb.trans hzero
  have hdLeft : (μ.map LeftFine).p (xy.1, ζ) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (μ.map PairFine)
        (fun d : (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) => (d.1.1, d.2))
        (a := (xy, ζ))
        hpairPos
    simpa [μ, PairFine, LeftFine, FDist.map_map, generalRaoCoordPairARMinusVar, qx] using hmap
  have hJLeft : LeftJ.probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    dsimp [LeftJ, Aevent, Bevent]
    exact
      FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_fixedEvent_iff
        (G.generalRaoSource n)
        (G.generalRaoSourceWinEvent σ S)
        (generalRaoLeftPublicVar S i)
        (fun rv =>
          (qx rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => (qx rv.1, qy rv.1))
        (xy.1, ζ.2) (xy.1, ζ)
        (fun views =>
          generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2)
        hW
        (by simpa [μ, LeftFine] using hdLeft)
        (by
          intro rv
          have hbase :=
            G.generalRaoLeftPublic_aliceAnswer_bobWins_iff_left_arMinus_wins
              n σ S i xy.1 ζ rv
          constructor
          · intro h
            rcases hbase.mp h with ⟨hxrv, hζrv, hWrv⟩
            refine ⟨?_, ?_⟩
            · simpa [generalRaoSourceWinEvent] using hWrv
            · exact Prod.ext hxrv hζrv
          · intro h
            rcases h with ⟨hWrv, hfine⟩
            have hxrv : qx rv.1 i = xy.1 := by
              exact (Prod.ext_iff.mp hfine).1
            have hζrv :
                generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ := by
              exact (Prod.ext_iff.mp hfine).2
            exact hbase.mpr ⟨hxrv, hζrv, by simpa [generalRaoSourceWinEvent] using hWrv⟩)
  have hbLeft : LeftR.probNNReal Bevent ≠ 0 := by
    have hprod : LeftJ = LeftL.prod LeftR := by
      dsimp [LeftJ, LeftL, LeftR]
      exact G.generalRaoLeft_views_condIndep_givenPublic n S i (xy.1, ζ.2) hcLeft
    have hprodEvent : (LeftL.prod LeftR).probNNReal
        (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
      rw [← hprod]
      exact hJLeft
    have hmul : LeftL.probNNReal Aevent * LeftR.probNNReal Bevent ≠ 0 := by
      rw [← FDist.probNNReal_prod_event LeftL LeftR Aevent Bevent]
      exact hprodEvent
    intro hzero
    exact hmul (by simp [hzero])
  have hleftPublic :=
    G.generalRaoLeft_arMinus_leftViews_eq_leftPublicAnswer
      n σ S hS i xy.1 ζ hcLeft haLeft hbLeft hJLeft (by simpa [μ, LeftFine] using hdLeft)
  have hleftCond : PairL.cond Aevent haPair = LeftL.cond Aevent haLeft := by
    apply FDist.ext
    intro xs
    by_cases hxs : Aevent xs
    · rw [FDist.cond_apply_of_mem PairL Aevent haPair hxs]
      rw [FDist.cond_apply_of_mem LeftL Aevent haLeft hxs]
      rw [hleftBase]
    · rw [FDist.cond_apply_of_not_mem PairL Aevent haPair hxs]
      rw [FDist.cond_apply_of_not_mem LeftL Aevent haLeft hxs]
  calc
    G.generalRaoARMinusLeftViewKernel n σ S hS i xy.1 ζ =
        FDist.condLawGiven μ LeftFine (fun rv => qx rv.1) (xy.1, ζ) := hleftKernel
    _ = LeftL.cond Aevent haLeft := by
          simpa [μ, LeftFine, LeftL, Aevent] using hleftPublic
    _ = PairL.cond Aevent haPair := hleftCond.symm

omit [DecidableEq X] [DecidableEq Y] in
/-- On a positive fiber `((X_i, Y_i), (A, R_{-i})) = (xy, ζ)`, Bob's completion kernel is the law
of his question vector in the fixed fiber `((X_i, Y_i), R_{-i}) = (xy, ζ.2)` of the unconditioned
source, conditioned on the Bob-side win predicate. -/
theorem _root_.Games.Game.generalRaoARMinusRightViewKernel_eq_pairRightViewFiber_cond_of_pos
    [Nonempty B]
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y)
    (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hζ : (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy).p ζ ≠ 0)
    (hbPair :
      (G.generalRaoPairRightViewFiber S i (xy, ζ.2)).probNNReal
        (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys) ≠ 0) :
    G.generalRaoARMinusRightViewKernel n σ S hS i xy.2 ζ =
      (G.generalRaoPairRightViewFiber S i (xy, ζ.2)).cond
        (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys) hbPair := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
      (by
        rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
        exact hS)
  let PairFine : ((Fin n → X × Y) × (Fin n → Bool)) →
      (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    G.generalRaoCoordPairARMinusVar σ S i
  let RightFine : ((Fin n → X × Y) × (Fin n → Bool)) →
      Y × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    fun rv =>
      (qy rv.1 i,
        generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let Aevent : (Fin n → X) → Prop :=
    fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys
  let PairR : FDist (Fin n → Y) :=
    G.generalRaoPairRightViewFiber S i (xy, ζ.2)
  let RightL : FDist (Fin n → X) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoRightPublicVar S i rv, qx rv.1)).condFst (xy.2, ζ.2)
  let RightR : FDist (Fin n → Y) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoRightPublicVar S i rv, qy rv.1)).condFst (xy.2, ζ.2)
  let RightJ : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoRightPublicVar S i rv, (qx rv.1, qy rv.1))).condFst (xy.2, ζ.2)
  have hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  have hy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => qy q i).p xy.2 ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i)
        Prod.snd hxy
    simpa [FDist.map_map, qy] using hmap
  have hζRight :
      (G.generalRaoARMinusGivenBobCoord n σ S hS i xy.2).p ζ ≠ 0 :=
    G.generalRaoARMinusTrueReferenceLaw_pos_to_right_arMinus_pos
      n σ S hS i xy ζ hxy hζ hW
  have hrightKernel :=
    G.generalRaoARMinusRightViewKernel_eq_condLawGiven_right_arMinus_of_pos
      n σ S hS i xy.2 ζ hy hζRight hW
  have hpairPos :
      (μ.map PairFine).p (xy, ζ) ≠ 0 := by
    dsimp [μ, PairFine]
    exact
      G.generalRaoARMinusTrueReferenceLaw_pos_to_source_coordPairARMinus_pos
        n σ S hS i xy ζ hxy hζ hW
  have hcPair :
      ((G.generalRaoSource n).map fun rv => generalRaoPairPublicVar S i rv).p
        (xy, ζ.2) ≠ 0 :=
    G.generalRaoARMinusTrueReferenceLaw_pos_to_pairPublic_pos
      n σ S hS i xy ζ hxy hζ hW
  have hcRight :
      ((G.generalRaoSource n).map (generalRaoRightPublicVar S i)).p (xy.2, ζ.2) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        ((G.generalRaoSource n).map fun rv => generalRaoPairPublicVar S i rv)
        (fun c : (X × Y) × GeneralRaoR X Y n => (c.1.2, c.2))
        (a := (xy, ζ.2))
        hcPair
    simpa [FDist.map_map, generalRaoPairPublicVar, generalRaoRightPublicVar, qy] using hmap
  have hrightBase :
      PairR = RightR := by
    dsimp [PairR, RightR, generalRaoPairRightViewFiber]
    exact G.generalRaoPairPublic_rightViews_condFst_eq_rightPublic_rightViews_condFst
      n S i xy ζ.2 hcPair
  have hbRight : RightR.probNNReal Bevent ≠ 0 := by
    intro hzero
    apply hbPair
    change PairR.probNNReal Bevent = 0
    have hbaseProb : PairR.probNNReal Bevent = RightR.probNNReal Bevent := by
      rw [hrightBase]
    exact hbaseProb.trans hzero
  have hdRight : (μ.map RightFine).p (xy.2, ζ) ≠ 0 := by
    have hmap :=
      FDist.map_point_ne_zero_of_point_ne_zero
        (μ.map PairFine)
        (fun d : (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) => (d.1.2, d.2))
        (a := (xy, ζ))
        hpairPos
    simpa [μ, PairFine, RightFine, FDist.map_map, generalRaoCoordPairARMinusVar, qy] using hmap
  have hJRight : RightJ.probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    dsimp [RightJ, Aevent, Bevent]
    exact
      FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_fixedEvent_iff
        (G.generalRaoSource n)
        (G.generalRaoSourceWinEvent σ S)
        (generalRaoRightPublicVar S i)
        (fun rv =>
          (qy rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
        (fun rv => (qx rv.1, qy rv.1))
        (xy.2, ζ.2) (xy.2, ζ)
        (fun views =>
          generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
            G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2)
        hW
        (by simpa [μ, RightFine] using hdRight)
        (by
          intro rv
          have hbase :=
            G.generalRaoRightPublic_aliceAnswer_bobWins_iff_right_arMinus_wins
              n σ S i xy.2 ζ rv
          constructor
          · intro h
            rcases hbase.mp h with ⟨hyrv, hζrv, hWrv⟩
            refine ⟨?_, ?_⟩
            · simpa [generalRaoSourceWinEvent] using hWrv
            · exact Prod.ext hyrv hζrv
          · intro h
            rcases h with ⟨hWrv, hfine⟩
            have hyrv : qy rv.1 i = xy.2 := by
              exact (Prod.ext_iff.mp hfine).1
            have hζrv :
                generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) = ζ := by
              exact (Prod.ext_iff.mp hfine).2
            exact hbase.mpr ⟨hyrv, hζrv, by simpa [generalRaoSourceWinEvent] using hWrv⟩)
  have haRight : RightL.probNNReal Aevent ≠ 0 := by
    have hprod : RightJ = RightL.prod RightR := by
      dsimp [RightJ, RightL, RightR]
      exact G.generalRaoRight_views_condIndep_givenPublic n S i (xy.2, ζ.2) hcRight
    have hprodEvent : (RightL.prod RightR).probNNReal
        (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
      rw [← hprod]
      exact hJRight
    have hmul : RightL.probNNReal Aevent * RightR.probNNReal Bevent ≠ 0 := by
      rw [← FDist.probNNReal_prod_event RightL RightR Aevent Bevent]
      exact hprodEvent
    intro hzero
    exact hmul (by simp [hzero])
  have hrightPublic :=
    G.generalRaoRight_arMinus_rightViews_eq_rightPublicBobWins
      n σ S hS i xy.2 ζ hcRight haRight hbRight hJRight (by simpa [μ, RightFine] using hdRight)
  have hrightCond : PairR.cond Bevent hbPair = RightR.cond Bevent hbRight := by
    apply FDist.ext
    intro ys
    by_cases hys : Bevent ys
    · rw [FDist.cond_apply_of_mem PairR Bevent hbPair hys]
      rw [FDist.cond_apply_of_mem RightR Bevent hbRight hys]
      rw [hrightBase]
    · rw [FDist.cond_apply_of_not_mem PairR Bevent hbPair hys]
      rw [FDist.cond_apply_of_not_mem RightR Bevent hbRight hys]
  calc
    G.generalRaoARMinusRightViewKernel n σ S hS i xy.2 ζ =
        FDist.condLawGiven μ RightFine (fun rv => qy rv.1) (xy.2, ζ) := hrightKernel
    _ = RightR.cond Bevent hbRight := by
          simpa [μ, RightFine, RightR, Bevent] using hrightPublic
    _ = PairR.cond Bevent hbPair := hrightCond.symm

omit [DecidableEq X] [DecidableEq Y] in
/-- Exact product completion: on every fiber `((X_i, Y_i), (A, R_{-i})) = (xy, ζ)` with positive
mass, the product of Alice's and Bob's completion kernels is the conditional law, given `ζ`, of the
overwritten question-vector pair under the Rao sample law given `(X_i, Y_i) = xy`. -/
theorem _root_.Games.Game.generalRaoARMinus_productCompletion_eq_trueReferenceViews_of_pos
    [Nonempty B]
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (i : Fin n) (xy : X × Y)
    (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hxy : ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy ≠ 0)
    (hζ : (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy).p ζ ≠ 0) :
    (G.generalRaoARMinusLeftViewKernel n σ S hS i xy.1 ζ).prod
        (G.generalRaoARMinusRightViewKernel n σ S hS i xy.2 ζ) =
      ((G.generalRaoSampleGivenCoordPair n σ S hS i xy).map fun ω =>
        (generalRaoARMinusOfSample ω,
          (G.generalRaoPhi n i xy.1 ω, G.generalRaoPsi n i xy.2 ω))).condFst ζ := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S)
      (by
        rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
        exact hS)
  let PairFine : ((Fin n → X × Y) × (Fin n → Bool)) →
      (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    G.generalRaoCoordPairARMinusVar σ S i
  let Full : ((Fin n → X × Y) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    generalRaoSourceViews
  have hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  have hpairPos :
      (μ.map PairFine).p (xy, ζ) ≠ 0 := by
    dsimp [μ, PairFine]
    exact
      G.generalRaoARMinusTrueReferenceLaw_pos_to_source_coordPairARMinus_pos
        n σ S hS i xy ζ hxy hζ hW
  obtain ⟨haPair, hbPair, hpairProduct⟩ :=
    G.generalRaoPair_condLawGiven_coordPairARMinus_views_eq_product
      n σ S i xy ζ hW (by simpa [μ, PairFine] using hpairPos)
  have hleft :=
    G.generalRaoARMinusLeftViewKernel_eq_pairLeftViewFiber_cond_of_pos
      n σ S hS i xy ζ hxy hζ haPair
  have hright :=
    G.generalRaoARMinusRightViewKernel_eq_pairRightViewFiber_cond_of_pos
      n σ S hS i xy ζ hxy hζ hbPair
  have htrue :=
    G.generalRaoTrueReferenceLaw_views_condFst_eq_condLawGiven_coordPairARMinus_of_pos
      n σ S hS i xy ζ hxy hζ hW
  calc
    (G.generalRaoARMinusLeftViewKernel n σ S hS i xy.1 ζ).prod
        (G.generalRaoARMinusRightViewKernel n σ S hS i xy.2 ζ)
        =
      ((G.generalRaoPairLeftViewFiber S i (xy, ζ.2)).cond
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) haPair).prod
        ((G.generalRaoPairRightViewFiber S i (xy, ζ.2)).cond
          (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys) hbPair) := by
          rw [hleft, hright]
    _ = FDist.condLawGiven μ PairFine Full (xy, ζ) := by
          dsimp [μ, PairFine, Full]
          exact hpairProduct.symm
    _ =
      ((G.generalRaoSampleGivenCoordPair n σ S hS i xy).map fun ω =>
        (generalRaoARMinusOfSample ω,
          (G.generalRaoPhi n i xy.1 ω, G.generalRaoPsi n i xy.2 ω))).condFst ζ := by
          simpa [μ, PairFine, Full] using htrue.symm

omit [DecidableEq X] [DecidableEq Y] in
/-- The completion error `generalRaoARMinusTrueIdealError` of the general Rao construction is
zero. -/
theorem _root_.Games.Game.generalRaoARMinusTrueIdealError_eq_zero
    [Nonempty B]
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusTrueIdealError n σ S hS j = 0 := by
  refine G.generalRaoARMinusTrueIdealError_eq_zero_of_localProduct n σ S hS j ?_
  intro xy hxy ζ hζ
  exact
    G.generalRaoARMinus_productCompletion_eq_trueReferenceViews_of_pos
      n σ S hS j xy ζ hxy hζ

end

end

end Games.Rao
