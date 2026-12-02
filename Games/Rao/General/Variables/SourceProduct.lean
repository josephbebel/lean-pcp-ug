import Probability.FDist.Information.FixedEventBridge
import Games.Rao.General.Variables.EventBridge

/-!
# Product law for the won-set conditioned Rao source

This file combines the product law given `((X_i, Y_i), R_{-i})`, the description of the won-set
event as a Bob-side predicate once Alice's answers are fixed, and the conditioning lemma for
product laws. The result: under Rao's source conditioned on winning the selected coordinates `S`,
the question vectors given `((X_i, Y_i), (A, R_{-i}))` are distributed as the product of Alice's
and Bob's fibers given `((X_i, Y_i), R_{-i})`, conditioned respectively on Alice's answers and on
the Bob-side win predicate. The file also shows that conditioning the source on `W_S` conditions
only the question vector and leaves the mask independent.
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

local instance _root_.Games.Game.rawWinsOnSourceDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred fun rv : (Fin n → X × Y) × (Fin n → Bool) =>
      G.rawWinsOn n σ S rv.1 := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.selectedAliceViewEventDecidable
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) :
    DecidablePred fun xs : Fin n → X =>
      generalRaoSelectedAliceFromLeftViews n σ S xs = a := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.bobWinsViewEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) (r : GeneralRaoR X Y n) :
    DecidablePred fun ys : Fin n → Y =>
      G.generalRaoBobWinsGivenAliceSelected σ S a r ys := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] in
/-- The won-set event as a predicate on Rao's unconditioned question/mask source. -/
def _root_.Games.Game.generalRaoSourceWinEvent
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (rv : (Fin n → X × Y) × (Fin n → Bool)) : Prop :=
  G.rawWinsOn n σ S rv.1

local instance _root_.Games.Game.generalRaoSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] in
/-- The variable `((X_i, Y_i), (A, R_{-i}))` on Rao's unconditioned source. -/
def _root_.Games.Game.generalRaoCoordPairARMinusVar
    (G : Game X Y A B)
    {n : ℕ}
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) :=
  (rv.1 i, generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))

omit [DecidableEq X] [DecidableEq Y] in
/-- The pair of repeated question vectors `(Alice's, Bob's)` of a source point. -/
def _root_.Games.Game.generalRaoSourceViews
    {n : ℕ}
    (rv : (Fin n → X × Y) × (Fin n → Bool)) : (Fin n → X) × (Fin n → Y) :=
  (qx rv.1, qy rv.1)

omit [DecidableEq X] [DecidableEq Y] in
/-- The law of Alice's question vector given `((X_i, Y_i), R_{-i}) = c` under Rao's unconditioned
source. -/
def _root_.Games.Game.generalRaoPairLeftViewFiber
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (c : (X × Y) × GeneralRaoR X Y n) : FDist (Fin n → X) :=
  ((G.generalRaoSource n).map fun rv => (generalRaoPairPublicVar S i rv, qx rv.1)).condFst c

omit [DecidableEq X] [DecidableEq Y] in
/-- The law of Bob's question vector given `((X_i, Y_i), R_{-i}) = c` under Rao's unconditioned
source. -/
def _root_.Games.Game.generalRaoPairRightViewFiber
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (c : (X × Y) × GeneralRaoR X Y n) : FDist (Fin n → Y) :=
  ((G.generalRaoSource n).map fun rv => (generalRaoPairPublicVar S i rv, qy rv.1)).condFst c

omit [DecidableEq X] [DecidableEq Y] in
/-- The joint law of both question vectors given `((X_i, Y_i), R_{-i}) = c` under Rao's
unconditioned source. -/
def _root_.Games.Game.generalRaoPairJointViewFiber
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (c : (X × Y) × GeneralRaoR X Y n) : FDist ((Fin n → X) × (Fin n → Y)) :=
  ((G.generalRaoSource n).map fun rv =>
    (generalRaoPairPublicVar S i rv, generalRaoSourceViews rv)).condFst c

omit [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] in
/-- The probability of the won-set event under Rao's question/mask source is the probability
`rawWinsOnProbNNReal` of winning `S` under the repeated question law; the mask plays no role. -/
theorem _root_.Games.Game.generalRaoSourceWinEvent_probNNReal
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) =
      G.rawWinsOnProbNNReal n σ S := by
  classical
  unfold generalRaoSource generalRaoSourceWinEvent rawWinsOnProbNNReal
  exact FDist.probNNReal_prod_fst_event
    (FDist.iid G.q n) (FDist.iid generalRaoFairBool n)
    (fun q => G.rawWinsOn n σ S q)

omit [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] in
/-- Conditioning Rao's question/mask source on winning `S` only conditions the raw question
vector; the mask remains independent. -/
theorem _root_.Games.Game.generalRaoSource_cond_winEvent_eq_conditionedQuestions_prod_mask
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hW : (G.generalRaoSource n).probNNReal (G.generalRaoSourceWinEvent σ S) ≠ 0) :
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW =
      (G.conditionedQuestionsOnWins n σ S hS).prod (FDist.iid generalRaoFairBool n) := by
  classical
  have hQ : (FDist.iid G.q n).probNNReal (fun q => G.rawWinsOn n σ S q) ≠ 0 := by
    simpa [rawWinsOnProbNNReal] using hS
  unfold generalRaoSource generalRaoSourceWinEvent conditionedQuestionsOnWins
  convert (FDist.cond_prod_fst_event
      (FDist.iid G.q n) (FDist.iid generalRaoFairBool n)
      (fun q => G.rawWinsOn n σ S q) hQ) using 1
  · rfl

/-- Fix a value `(xy, ζ)` of `((X_i, Y_i), (A, R_{-i}))` with positive mass under the source
conditioned on `W_S`, and let `c = (xy, ζ.2)`. Then the event "Alice's selected answers are `ζ.1`"
has positive mass in Alice's fiber given `c`, the Bob-side win predicate has positive mass in Bob's
fiber given `c`, and the conditional law of the question vectors given `(xy, ζ)` is the product of
these two conditioned fibers. -/
theorem _root_.Games.Game.generalRaoPair_condLawGiven_coordPairARMinus_views_eq_product
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (xy : X × Y) (ζ : SelectedAnswers A S × GeneralRaoR X Y n)
    (hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0)
    (hd :
      (((G.generalRaoSource n).cond
          (G.generalRaoSourceWinEvent σ S) hW).map
        (G.generalRaoCoordPairARMinusVar σ S i)).p
        (xy, ζ) ≠ 0) :
    let c : (X × Y) × GeneralRaoR X Y n := (xy, ζ.2)
    ∃ (ha :
        (G.generalRaoPairLeftViewFiber S i c).probNNReal
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ≠ 0)
      (hb :
        (G.generalRaoPairRightViewFiber S i c).probNNReal
          (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys) ≠ 0),
      FDist.condLawGiven
          ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
          (G.generalRaoCoordPairARMinusVar σ S i)
          generalRaoSourceViews
          (xy, ζ) =
        ((G.generalRaoPairLeftViewFiber S i c).cond
            (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1) ha).prod
          ((G.generalRaoPairRightViewFiber S i c).cond
            (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys) hb) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) := G.generalRaoSource n
  let W : ((Fin n → X × Y) × (Fin n → Bool)) → Prop :=
    G.generalRaoSourceWinEvent σ S
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) →
      (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) :=
    G.generalRaoCoordPairARMinusVar σ S i
  let Zvar : ((Fin n → X × Y) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    generalRaoSourceViews
  let Cvar : ((Fin n → X × Y) × (Fin n → Bool)) → (X × Y) × GeneralRaoR X Y n :=
    generalRaoPairPublicVar S i
  let c : (X × Y) × GeneralRaoR X Y n := (xy, ζ.2)
  let d : (X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n) := (xy, ζ)
  let E : (Fin n → X) × (Fin n → Y) → Prop :=
    fun views =>
      generalRaoSelectedAliceFromLeftViews n σ S views.1 = ζ.1 ∧
        G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 views.2
  let L : FDist (Fin n → X) :=
    G.generalRaoPairLeftViewFiber S i c
  let R : FDist (Fin n → Y) :=
    G.generalRaoPairRightViewFiber S i c
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    G.generalRaoPairJointViewFiber S i c
  let Aevent : (Fin n → X) → Prop :=
    fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = ζ.1
  let Bevent : (Fin n → Y) → Prop :=
    fun ys => G.generalRaoBobWinsGivenAliceSelected σ S ζ.1 ζ.2 ys
  have hiff : ∀ rv, Cvar rv = c ∧ E (Zvar rv) ↔ W rv ∧ Fine rv = d := by
    intro rv
    dsimp [Cvar, c, E, Zvar, W, Fine, d, generalRaoSourceWinEvent,
      generalRaoCoordPairARMinusVar, generalRaoSourceViews]
    exact G.generalRaoPairPublic_aliceAnswer_bobWins_iff_rawWinsOn_coordPair_arMinus
      σ S i xy ζ rv
  have hwfine : μ.probNNReal (fun rv => W rv ∧ Fine rv = d) ≠ 0 := by
    intro hzero
    apply hd
    change (((μ.cond W hW).map Fine).p d) = 0
    rw [FDist.cond_map_apply_event μ W hW Fine d]
    simp [hzero]
  have hpublic :
      μ.probNNReal (fun rv => Cvar rv = c ∧ E (Zvar rv)) ≠ 0 := by
    rw [μ.probNNReal_congr hiff]
    exact hwfine
  have hc : (μ.map Cvar).p c ≠ 0 := by
    rw [FDist.map_apply]
    exact FDist.probNNReal_ne_zero_of_mono_event μ
      (fun rv => Cvar rv = c ∧ E (Zvar rv))
      (fun rv => Cvar rv = c)
      (fun rv hrv => hrv.1)
      hpublic
  have hE : J.probNNReal E ≠ 0 := by
    dsimp [J, generalRaoPairJointViewFiber, Cvar, Zvar, c, generalRaoSourceViews]
    exact
      FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_fixedEvent_iff
        μ W Cvar Fine Zvar c d E hW hd hiff
  have hprod : J = L.prod R := by
    dsimp [J, L, R, generalRaoPairJointViewFiber, generalRaoPairLeftViewFiber,
      generalRaoPairRightViewFiber, generalRaoSourceViews, Cvar, c]
    exact G.generalRaoPair_views_condIndep_givenPublic n S i c hc
  have hprodEvent : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [← hprod]
    exact hE
  have hmul :
      L.probNNReal Aevent * R.probNNReal Bevent ≠ 0 := by
    rw [← FDist.probNNReal_prod_event L R Aevent Bevent]
    exact hprodEvent
  have ha : L.probNNReal Aevent ≠ 0 := by
    intro hzero
    exact hmul (by simp [hzero])
  have hb : R.probNNReal Bevent ≠ 0 := by
    intro hzero
    exact hmul (by simp [hzero])
  refine ⟨ha, hb, ?_⟩
  have hpublicCond :
      J.cond E hE = (L.cond Aevent ha).prod (R.cond Bevent hb) := by
    dsimp [J, L, R, E, Aevent, Bevent, c, generalRaoPairJointViewFiber,
      generalRaoPairLeftViewFiber, generalRaoPairRightViewFiber, generalRaoSourceViews]
    exact G.generalRaoPair_views_condIndep_givenPublicAliceAnswerBobWins
      n σ S i c ζ.1 hc ha hb hE
  have hbridge :
      J.cond E hE = FDist.condLawGiven (μ.cond W hW) Fine Zvar d := by
    dsimp [J, generalRaoPairJointViewFiber, Cvar, Zvar, c, generalRaoSourceViews]
    exact
      FDist.condFst_cond_event_eq_condLawGiven_cond_of_fixedEvent_iff
        μ W Cvar Fine Zvar c d E hW hc hE hd hiff
  exact hbridge.symm.trans hpublicCond

end

end

end Games.Rao
