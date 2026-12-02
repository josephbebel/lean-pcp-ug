import Games.Rao.ConditionalFiberAverage
import Games.Rao.General.QuestionMovement
import Games.Rao.General.Variables.LocalProduct
import Games.Rao.General.Paper.ARMinus

/-!
# The mixed-product step of Claim 30 for the paper's variable `A R_{-i}`

This is the analogue of `Games.Rao.General.ARMinus.MixedBridge` for the paper's variable
`A R_{-i}` (with the coordinate-`i` mask bit erased, `generalRaoPaperARMinusOfSample`), in the proof
of Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*: a
bound `δ` on the averaged TV distance to the mixed product law gives the bound `δ + 2β` on the
averaged conditional-fiber TV distance.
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

local instance _root_.Games.Game.generalRaoPaperARMinusMixedBridgeSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y]
  [Nonempty A] in
local instance _root_.Games.Game.generalRaoPaperARMinusMixedBridgeGeneralRNonempty
    (n : ℕ) : Nonempty (GeneralRaoR X Y n) :=
  ⟨{ mask := fun _ => false
     question := fun _ => none
     side := fun _ => none }⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- Claim 30 step for the paper's `A R_{-i}`. Let `Coarse` be a coarsening of the question pair
(for instance, to one player's question), `0 ≤ β` and `2^{-β²(n - |S|)} ≤ Pr[W_S]`. If the average
over `i ∉ S` of the TV distance between the law of `((X_i, Y_i), A R_{-i})` given `W_S` and the mixed
law (sample `Coarse(X_i, Y_i)` given `W_S`, then `(X_i, Y_i)` from `G.q` given that coarse value,
then `A R_{-i}` given `W_S` and the coarse value) is at most `δ`, then the average over `i ∉ S` of
the conditional-fiber TV distance of `A R_{-i}` between `(X_i, Y_i)` and `Coarse(X_i, Y_i)` is at
most `δ + 2β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoPaperARMinusCondFiberTv_le_of_mixedProductTarget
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
              (rv.1 i, generalRaoPaperARMinusOfSample i
                (G.generalRaoSample n σ S i rv.1 rv.2)))
            ((((μ.map fun rv => Coarse (rv.1 i)).bind fun c =>
                FDist.condLawGiven G.q Coarse id c).bind fun xy =>
              (FDist.condLawGivenCoarse μ (fun rv => rv.1 i) Coarse
                (fun rv =>
                  generalRaoPaperARMinusOfSample i
                    (G.generalRaoSample n σ S i rv.1 rv.2))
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
          (fun rv =>
            generalRaoPaperARMinusOfSample i
              (G.generalRaoSample n σ S i rv.1 rv.2)))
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
    fun i rv =>
      generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)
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
