import Games.Rao.General.Variables.PairProduct
import Games.Rao.General.Variables.WinEvent

/-!
# Conditioning the full-target product law on the selected-answer win event

Given `((X_i, Y_i), R_{-i})`, the repeated Alice and Bob question vectors of Rao's source are
independent. After fixing Alice's selected answer tuple, the event of winning the selected
coordinates depends only on Bob's questions, so the conditional law of the two question vectors
given the answer event and the Bob-side win event is still the product of the two one-sided
conditioned laws.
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

local instance _root_.Games.Game.selectedAliceFromLeftViewsDecidable
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) :
    DecidablePred fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.generalRaoBobWinsGivenAliceSelectedDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) (r : GeneralRaoR X Y n) :
    DecidablePred fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a r ys := by
  classical
  exact Classical.decPred _

/-- Fix `c = ((X_i, Y_i), R_{-i})` with positive mass and Alice's selected answer tuple `a`.
Conditioned on `c`, on Alice's selected answers being `a` and on the Bob-side win predicate, the
Alice and Bob question vectors are independent: the law is the product of Alice's vector
conditioned on the answer event and Bob's vector conditioned on the win event. -/
theorem _root_.Games.Game.generalRaoPair_views_condIndep_givenPublicAliceAnswerBobWins
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (c : (X × Y) × GeneralRaoR X Y n)
    (a : SelectedAnswers A S)
    (hc :
      ((G.generalRaoSource n).map fun rv =>
        generalRaoPairPublicVar S i rv).p c ≠ 0)
    (ha :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoPairPublicVar S i rv, qx rv.1)).condFst c).probNNReal
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a) ≠ 0)
    (hb :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoPairPublicVar S i rv, qy rv.1)).condFst c).probNNReal
          (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a c.2 ys) ≠ 0) :
    (hJ :
      (((G.generalRaoSource n).map fun rv =>
        (generalRaoPairPublicVar S i rv, (qx rv.1, qy rv.1))).condFst c).probNNReal
          (fun views =>
            generalRaoSelectedAliceFromLeftViews n σ S views.1 = a ∧
              G.generalRaoBobWinsGivenAliceSelected σ S a c.2 views.2) ≠ 0) →
    (((G.generalRaoSource n).map fun rv =>
      (generalRaoPairPublicVar S i rv, (qx rv.1, qy rv.1))).condFst c).cond
        (fun views =>
          generalRaoSelectedAliceFromLeftViews n σ S views.1 = a ∧
            G.generalRaoBobWinsGivenAliceSelected σ S a c.2 views.2)
        hJ =
      ((((G.generalRaoSource n).map fun rv =>
        (generalRaoPairPublicVar S i rv, qx rv.1)).condFst c).cond
          (fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a) ha).prod
        ((((G.generalRaoSource n).map fun rv =>
          (generalRaoPairPublicVar S i rv, qy rv.1)).condFst c).cond
            (fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a c.2 ys) hb) := by
  classical
  intro hJ
  let L : FDist (Fin n → X) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoPairPublicVar S i rv, qx rv.1)).condFst c
  let R : FDist (Fin n → Y) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoPairPublicVar S i rv, qy rv.1)).condFst c
  let J : FDist ((Fin n → X) × (Fin n → Y)) :=
    ((G.generalRaoSource n).map fun rv =>
      (generalRaoPairPublicVar S i rv, (qx rv.1, qy rv.1))).condFst c
  let Aevent : (Fin n → X) → Prop :=
    fun xs => generalRaoSelectedAliceFromLeftViews n σ S xs = a
  let Bevent : (Fin n → Y) → Prop :=
    fun ys => G.generalRaoBobWinsGivenAliceSelected σ S a c.2 ys
  have hprod : J = L.prod R := by
    dsimp [J, L, R]
    exact G.generalRaoPair_views_condIndep_givenPublic n S i c hc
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
