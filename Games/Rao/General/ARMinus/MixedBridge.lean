import Games.Rao.ConditionalFiberAverage
import Games.Rao.General.QuestionMovement
import Games.Rao.General.Variables.LocalProduct

/-!
# General-game `A R_{-i}` estimate from the mixed product law

This file proves one step of Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, for arbitrary games: a bound `δ` on the averaged TV distance between the
true law of `(X_i Y_i, A R_{-i})` and a mixed law built from a coarsening of the question pair
(for instance, to Alice's or Bob's question) gives the bound `δ + 2β` on the averaged
conditional-fiber TV of `A R_{-i}`. The extra `2β` comes from the movement of the question
marginal (`avgOutside_conditionedQuestionCoordTv_le_beta`).
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB uC

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB} {C : Type uC}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]
variable [Nonempty X] [Nonempty Y] [Nonempty A]

local instance _root_.Games.Game.generalRaoARMinusMixedBridgeSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y]
  [Nonempty A] in
local instance _root_.Games.Game.generalRaoARMinusMixedBridgeGeneralRNonempty
    (n : ℕ) : Nonempty (GeneralRaoR X Y n) :=
  ⟨{ mask := fun _ => false
     question := fun _ => none
     side := fun _ => none }⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Let `μ` be the Rao source conditioned on winning on `S`, with the winning probability at least
`2^(-β² (n - |S|))`. Suppose that, averaged over `i ∉ S`, the TV distance between the law of
`(X_i Y_i, A R_{-i})` under `μ` and the mixed law is at most `δ` (hypothesis `hjoint`). The mixed
law samples the coarse value `Coarse (X_i, Y_i)` from `μ`, resamples the question pair from `G.q`
inside that coarse fiber, and then samples `A R_{-i}` from the coarse conditional fiber of `μ`.
Then the averaged conditional-fiber TV of `A R_{-i}` relative to `Coarse` is at most `δ + 2β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusCondFiberTv_le_of_mixedProductTarget
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (Coarse : X × Y → C)
    {β δ : ℝ}
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense : pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hjoint :
      let hW :
          (G.generalRaoSource n).probNNReal
            (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
        rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
        exact hS
      let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
        (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
      avgOutside S
        (fun i =>
          FDist.tv
            (μ.map fun rv =>
              (rv.1 i, generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
            ((((μ.map fun rv => Coarse (rv.1 i)).bind fun c =>
                FDist.condLawGiven G.q Coarse id c).bind fun xy =>
              (FDist.condLawGivenCoarse μ (fun rv => rv.1 i) Coarse
                (fun rv =>
                  generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
                (Coarse xy)).map fun ζ => (xy, ζ))))
        ≤ δ) :
    let hW :
        (G.generalRaoSource n).probNNReal
          (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
      rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
      exact hS
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    avgOutside S
      (fun i =>
        FDist.condFiberTv μ (fun rv => rv.1 i) Coarse
          (fun rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
      ≤ δ + 2 * β := by
  classical
  let hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Fine : Fin n → ((Fin n → X × Y) × (Fin n → Bool)) → X × Y :=
    fun i rv => rv.1 i
  let Zvar : Fin n → ((Fin n → X × Y) × (Fin n → Bool)) →
      SelectedAnswers A S × GeneralRaoR X Y n :=
    fun i rv => generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)
  have hcoord :
      avgOutside S (fun i => FDist.tv (μ.map (Fine i)) G.q) ≤ β := by
    let coordTv : Fin n → ℝ := fun i =>
      FDist.tv ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i) G.q
    have hcoord_raw :
        avgOutside S coordTv ≤ β := by
      simpa [coordTv] using
        G.avgOutside_conditionedQuestionCoordTv_le_beta n σ S hβ hS hdense
    have hcoord_eq :
        (fun i => FDist.tv (μ.map (Fine i)) G.q) = coordTv := by
      funext i
      dsimp [coordTv, Fine, μ]
      rw [G.generalRaoSource_cond_winEvent_map_coord_eq_conditionedQuestions_coord
        n σ S hS i hW]
    rw [hcoord_eq]
    exact hcoord_raw
  exact
    FDist.avgOutside_condFiberTv_le_of_joint_mixed_coarse_base
      S μ Fine Coarse Zvar G.q
      (by simpa [μ, Fine, Zvar] using hjoint)
      hcoord

end

end

end Games.Rao
