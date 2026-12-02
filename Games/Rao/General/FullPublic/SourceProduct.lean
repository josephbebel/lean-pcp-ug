import Games.Rao.General.Variables.SourceProduct
import Games.Rao.General.FullPublic.Conditioning
import Games.Rao.General.FullPublic.EventBridge

/-!
# Product law of the views given `W_S`, `R` and Alice's answers

This file combines the product law of Alice's and Bob's question vectors given the full public
variable `R` (`Games.Rao.General.FullPublic.Conditioning`) with the description of `W_S` on a fiber
of `R` from `Games.Rao.General.FullPublic.EventBridge`. The result: under the source conditioned on
`W_S`, the law of the two question vectors given `(R, A_S) = (r, a)` is the product of Alice's law
given `R = r` and her answers `a` with Bob's law given `R = r` and his win predicate.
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

local instance _root_.Games.Game.fullPublicSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.fullPublicSelectedAliceViewEventDecidable
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) :
    DecidablePred fun xs : Fin n → X =>
      generalRaoSelectedAliceFromLeftViews n σ S xs = a := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.fullPublicBobWinsViewEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) (r : GeneralRaoR X Y n) :
    DecidablePred fun ys : Fin n → Y =>
      G.generalRaoBobWinsGivenAliceSelected σ S a r ys := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] in
/-- The law of Alice's question vector given `R = r`. -/
def _root_.Games.Game.generalRaoFullLeftViewFiber
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n))
    (r : GeneralRaoFullR X Y n) : FDist (Fin n → X) :=
  ((G.generalRaoSource n).map fun rv =>
    (generalRaoFullPublicVar (X := X) (Y := Y) S rv, qx rv.1)).condFst r

omit [DecidableEq X] [DecidableEq Y] in
/-- The law of Bob's question vector given `R = r`. -/
def _root_.Games.Game.generalRaoFullRightViewFiber
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n))
    (r : GeneralRaoFullR X Y n) : FDist (Fin n → Y) :=
  ((G.generalRaoSource n).map fun rv =>
    (generalRaoFullPublicVar (X := X) (Y := Y) S rv, qy rv.1)).condFst r

omit [DecidableEq X] [DecidableEq Y] in
/-- The joint law of Alice's and Bob's question vectors given `R = r`. -/
def _root_.Games.Game.generalRaoFullJointViewFiber
    (G : Game X Y A B)
    {n : ℕ} (S : Finset (Fin n))
    (r : GeneralRaoFullR X Y n) : FDist ((Fin n → X) × (Fin n → Y)) :=
  ((G.generalRaoSource n).map fun rv =>
    (generalRaoFullPublicVar (X := X) (Y := Y) S rv, generalRaoSourceViews rv)).condFst r

/-- If `(r, a)` has positive probability under the source conditioned on `W_S`, then Alice's answers
being `a` and Bob's win predicate (for `a` and `r.erase i`) have positive probability on their
respective fibers of `R = r`, and the law of the two question vectors given `W_S` and
`(R, A_S) = (r, a)` is the product of Alice's fiber law conditioned on her answers being `a` and
Bob's fiber law conditioned on his win predicate. -/
theorem _root_.Games.Game.generalRaoFull_condLawGiven_publicSelected_views_eq_product
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (r : GeneralRaoFullR X Y n) (a : SelectedAnswers A S)
    (hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0)
    (hd :
      (((G.generalRaoSource n).cond
          (G.generalRaoSourceWinEvent σ S) hW).map
        (fun rv =>
          (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
            generalRaoSelectedAliceVar σ S rv))).p
        (r, a) ≠ 0) :
    ∃ (ha :
        (G.generalRaoFullLeftViewFiber S r).probNNReal
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a) ≠ 0)
      (hb :
        (G.generalRaoFullRightViewFiber S r).probNNReal
          (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a (r.erase i) ys) ≠ 0),
      FDist.condLawGiven
          ((G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW)
          (fun rv =>
            (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
              generalRaoSelectedAliceVar σ S rv))
          generalRaoSourceViews
          (r, a) =
        ((G.generalRaoFullLeftViewFiber S r).cond
            (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a) ha).prod
          ((G.generalRaoFullRightViewFiber S r).cond
            (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a (r.erase i) ys) hb) := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) := G.generalRaoSource n
  let W : ((Fin n → X × Y) × (Fin n → Bool)) → Prop :=
    G.generalRaoSourceWinEvent σ S
  let Fine : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
      generalRaoSelectedAliceVar σ S rv)
  let Zvar : ((Fin n → X × Y) × (Fin n → Bool)) → (Fin n → X) × (Fin n → Y) :=
    generalRaoSourceViews
  let Cvar : ((Fin n → X × Y) × (Fin n → Bool)) → GeneralRaoFullR X Y n :=
    generalRaoFullPublicVar (X := X) (Y := Y) S
  let d : GeneralRaoFullR X Y n × SelectedAnswers A S := (r, a)
  let E : (Fin n → X) × (Fin n → Y) → Prop :=
    fun views =>
      generalRaoSelectedAliceFromLeftViews n σ S views.1 = a ∧
        G.generalRaoBobWinsGivenAliceSelected σ S a (r.erase i) views.2
  let L : FDist (Fin n → X) :=
    G.generalRaoFullLeftViewFiber S r
  let R : FDist (Fin n → Y) :=
    G.generalRaoFullRightViewFiber S r
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    G.generalRaoFullJointViewFiber S r
  let Aevent : (Fin n → X) → Prop :=
    fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a
  let Bevent : (Fin n → Y) → Prop :=
    fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a (r.erase i) ys
  have hiff : ∀ rv, Cvar rv = r ∧ E (Zvar rv) ↔ W rv ∧ Fine rv = d := by
    intro rv
    dsimp [Cvar, E, Zvar, W, Fine, d, generalRaoSourceWinEvent, generalRaoSourceViews]
    constructor
    · rintro ⟨hr, hanswer, hbob⟩
      have ha : generalRaoSelectedAliceVar σ S rv = a := by
        simpa [generalRaoSelectedAliceVar] using hanswer
      have hbridge :=
        (G.generalRaoFullPublic_aliceAnswer_bobWins_iff_rawWinsOn
          σ S i r a rv).mp ⟨hr, ha, hbob⟩
      rcases hbridge with ⟨hr', ha', hWrv⟩
      exact ⟨by simpa [generalRaoSourceWinEvent] using hWrv, Prod.ext hr' ha'⟩
    · rintro ⟨hWrv, hfine⟩
      have hr : generalRaoFullPublicVar (X := X) (Y := Y) S rv = r :=
        (Prod.ext_iff.mp hfine).1
      have ha : generalRaoSelectedAliceVar σ S rv = a :=
        (Prod.ext_iff.mp hfine).2
      have hbridge :=
        (G.generalRaoFullPublic_aliceAnswer_bobWins_iff_rawWinsOn
          σ S i r a rv).mpr
          ⟨hr, ha, by simpa [generalRaoSourceWinEvent] using hWrv⟩
      rcases hbridge with ⟨hr', ha', hbob⟩
      have hanswer : generalRaoSelectedAliceFromLeftViews n σ S (qx rv.1) = a := by
        simpa [generalRaoSelectedAliceVar] using ha'
      exact ⟨hr', hanswer, hbob⟩
  have hwfine : μ.probNNReal (fun rv => W rv ∧ Fine rv = d) ≠ 0 := by
    intro hzero
    apply hd
    change (((μ.cond W hW).map Fine).p d) = 0
    rw [FDist.cond_map_apply_event μ W hW Fine d]
    simp [hzero]
  have hpublic :
      μ.probNNReal (fun rv => Cvar rv = r ∧ E (Zvar rv)) ≠ 0 := by
    rw [μ.probNNReal_congr hiff]
    exact hwfine
  have hc : (μ.map Cvar).p r ≠ 0 := by
    rw [FDist.map_apply]
    exact FDist.probNNReal_ne_zero_of_mono_event μ
      (fun rv => Cvar rv = r ∧ E (Zvar rv))
      (fun rv => Cvar rv = r)
      (fun rv hrv => hrv.1)
      hpublic
  have hE : J.probNNReal E ≠ 0 := by
    dsimp [J, generalRaoFullJointViewFiber, Cvar, Zvar, generalRaoSourceViews]
    exact
      FDist.condFst_event_ne_zero_of_cond_map_ne_zero_of_fixedEvent_iff
        μ W Cvar Fine Zvar r d E hW hd hiff
  have hprod : J = L.prod R := by
    dsimp [J, L, R, generalRaoFullJointViewFiber, generalRaoFullLeftViewFiber,
      generalRaoFullRightViewFiber, generalRaoSourceViews, Cvar]
    exact G.generalRaoFull_views_condIndep_givenPublic n S r hc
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
    dsimp [J, L, R, E, Aevent, Bevent, generalRaoFullJointViewFiber,
      generalRaoFullLeftViewFiber, generalRaoFullRightViewFiber, generalRaoSourceViews]
    exact G.generalRaoFull_views_condIndep_givenPublicAliceAnswerBobWins
      n σ S i r a hc ha hb hE
  have hbridge :
      J.cond E hE = FDist.condLawGiven (μ.cond W hW) Fine Zvar d := by
    dsimp [J, generalRaoFullJointViewFiber, Cvar, Zvar, generalRaoSourceViews]
    exact
      FDist.condFst_cond_event_eq_condLawGiven_cond_of_fixedEvent_iff
        μ W Cvar Fine Zvar r d E hW hc hE hd hiff
  exact hbridge.symm.trans hpublicCond

end

end

end Games.Rao
