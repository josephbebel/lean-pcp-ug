import Games.Rao.General.FullPublic.Product
import Games.Rao.General.Variables.WinEvent

/-!
# Conditioning on `R`, Alice's answers and Bob's win event

Given the full public variable `R`, Alice's and Bob's question vectors are independent. Once Alice's
answers `a` on `S` are also fixed, winning on `S` is a predicate on Bob's questions alone
(`generalRaoBobWinsGivenAliceSelected`, with the erased value `R_{-i}`). This file proves that the
joint law of the two question vectors given `R = c`, Alice's answers `a` and Bob's win predicate is
the product of Alice's law given `R = c` and her answers `a` with Bob's law given `R = c` and his
win predicate (Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*,
Section 6.2).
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

local instance _root_.Games.Game.generalRaoFullSelectedAliceFromLeftViewsDecidable
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) :
    DecidablePred fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.generalRaoFullBobWinsGivenAliceSelectedDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) (r : GeneralRaoR X Y n) :
    DecidablePred fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a r ys := by
  classical
  exact Classical.decPred _

/-- Given `R = c` (of positive probability), the joint law of Alice's and Bob's question vectors
conditioned on "Alice answers `a` on `S` and Bob's questions satisfy the win predicate for `a` and
`R_{-i} = c.erase i`" is the product of Alice's law given `R = c` conditioned on her answers being
`a` and Bob's law given `R = c` conditioned on the win predicate. All three conditioning events are
assumed to have positive probability. -/
theorem _root_.Games.Game.generalRaoFull_views_condIndep_givenPublicAliceAnswerBobWins
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : GeneralRaoFullR X Y n)
    (a : SelectedAnswers A S)
    (hc :
      ((G.generalRaoSource n).map
        (generalRaoFullPublicVar (X := X) (Y := Y) S)).p c ≠ 0)
    (ha :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoFullPublicVar (X := X) (Y := Y) S rv, qx rv.1)).condFst c).probNNReal
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a) ≠ 0)
    (hb :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoFullPublicVar (X := X) (Y := Y) S rv, qy rv.1)).condFst c).probNNReal
          (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a (c.erase i) ys) ≠ 0) :
    (hJ :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
          (qx rv.1, qy rv.1))).condFst c).probNNReal
          (fun views =>
            generalRaoSelectedAliceFromLeftViews n σ S views.1 = a ∧
              G.generalRaoBobWinsGivenAliceSelected σ S a (c.erase i) views.2) ≠ 0) →
    (((G.generalRaoSource n).map fun rv =>
      (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
        (qx rv.1, qy rv.1))).condFst c).cond
        (fun views =>
          generalRaoSelectedAliceFromLeftViews n σ S views.1 = a ∧
            G.generalRaoBobWinsGivenAliceSelected σ S a (c.erase i) views.2)
        hJ =
      ((((G.generalRaoSource n).map fun rv =>
        (generalRaoFullPublicVar (X := X) (Y := Y) S rv, qx rv.1)).condFst c).cond
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a) ha).prod
        ((((G.generalRaoSource n).map fun rv =>
          (generalRaoFullPublicVar (X := X) (Y := Y) S rv, qy rv.1)).condFst c).cond
            (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a (c.erase i) ys) hb) := by
  classical
  intro hJ
  let L : FDist (Fin n → X) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoFullPublicVar (X := X) (Y := Y) S rv, qx rv.1)).condFst c
  let R : FDist (Fin n → Y) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoFullPublicVar (X := X) (Y := Y) S rv, qy rv.1)).condFst c
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoFullPublicVar (X := X) (Y := Y) S rv, (qx rv.1, qy rv.1))).condFst c
  let Aevent : (Fin n → X) → Prop :=
    fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a
  let Bevent : (Fin n → Y) → Prop :=
    fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a (c.erase i) ys
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.generalRaoFull_views_condIndep_givenPublic n S c hc
  change J.cond (fun views => Aevent views.1 ∧ Bevent views.2) _ =
    (L.cond Aevent ha).prod (R.cond Bevent hb)
  have hp : (L.prod R).probNNReal (fun views => Aevent views.1 ∧ Bevent views.2) ≠ 0 := by
    rw [FDist.probNNReal_prod_event]
    exact mul_ne_zero ha hb
  have hcond :
      J.cond (fun views => Aevent views.1 ∧ Bevent views.2) hJ =
        (L.prod R).cond (fun views => Aevent views.1 ∧ Bevent views.2) hp := by
    ext views
    by_cases hviews : Aevent views.1 ∧ Bevent views.2
    · simp [FDist.cond_apply_of_mem, hviews, hprod]
    · simp [FDist.cond_apply_of_not_mem, hviews]
  rw [hcond]
  exact FDist.cond_prod_event L R Aevent Bevent ha hb

end

end

end Games.Rao
