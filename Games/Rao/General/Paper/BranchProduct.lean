import Games.Rao.General.Paper.ARMinus

/-!
# Corollary 27 for `(V_i, X_i, Y_i, A, R_{-i})`

The paper's `R_{-i}` (Anup Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*, Section 6.2) does not contain the coordinate-`i` mask bit `V_i`, which decides whether
Alice's or Bob's question at `i` would have been revealed. This file keeps `V_i` as a separate
component (called the *branch* in the declaration names) next to the paper's `A R_{-i}`, and
applies the map `(R, A, X_i, Y_i) ↦ (V_i, X_i, Y_i, A, R_{-i})` to the Corollary 27 estimate for the
full public variable `R`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]
variable [Nonempty X] [Nonempty Y] [Nonempty A]

local instance _root_.Games.Game.generalRaoPaperBranchProductSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

/-- Corollary 27 for `(V_i, (X_i, Y_i), A R_{-i})`, with `A R_{-i}` the paper's variable. Under the
hypotheses of
`avgOutside_generalRaoConditionedSource_fullPublic_arMinus_productTargetTv_le_of_density`, the
average over `i ∉ S` of the TV distance between the law of this triple given `W_S` and the law that
samples `(R, A)` given `W_S`, then `(X_i, Y_i)` from the unconditioned question law given the
coordinate-`i` part of `R`, is at most `β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoConditionedSource_fullPublic_branchPaperARMinus_productTargetTv_le_of_density
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    {c d β : ℝ}
    (hA : AnswerAlphabetBound A c)
    (hβ : 0 ≤ β)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense : pow2 (-d) ≤ G.rawWinsOnProb n σ S)
    (hbudget : c * (S.card : ℝ) + d ≤ β ^ 2 * (outsideCard S : ℝ)) :
    let hW :
        (G.generalRaoSource n).probNNReal
          (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
      rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
      exact hS
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
        GeneralRaoFullR X Y n × SelectedAnswers A S :=
      fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
        generalRaoSelectedAliceVar σ S rv)
    let Lfull : GeneralRaoFullR X Y n × SelectedAnswers A S → Fin n → FDist (X × Y) :=
      fun x i =>
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoFullCoordPublic S i qv, qv.1)).condFst
            (generalRaoFullCoordPublicOfPublic x.1 i))
    let Q : Fin n →
        FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
      fun i =>
        (μ.map Xvar).bind fun x =>
          (Lfull x i).map fun xy =>
            ((x.1.erase i).mask i, (xy, generalRaoPaperARMinusOfFullPublic S i x))
    avgOutside S
      (fun i =>
        FDist.tv
          (μ.map fun rv =>
            ((generalRaoARMinusOfSample
                (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i,
              (rv.1 i,
                generalRaoPaperARMinusOfSample i
                  (G.generalRaoSample n σ S i rv.1 rv.2))))
          (Q i))
      ≤ β := by
  classical
  let hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0 := by
    rw [G.generalRaoSourceWinEvent_probNNReal n σ S]
    exact hS
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
    (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
  let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
      generalRaoSelectedAliceVar σ S rv)
  let Lfull : GeneralRaoFullR X Y n × SelectedAnswers A S → Fin n → FDist (X × Y) :=
    fun x i =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S i qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic x.1 i))
  let LprodFull : Fin n → FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
    fun i =>
      (μ.map Xvar).bind fun x =>
        (Lfull x i).map fun xy => (xy, (x.2, x.1.erase i))
  let branchPaperTarget : Fin n →
      FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
    fun i =>
      (μ.map Xvar).bind fun x =>
        (Lfull x i).map fun xy =>
          ((x.1.erase i).mask i, (xy, generalRaoPaperARMinusOfFullPublic S i x))
  let trueFull : Fin n → FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
    fun i => μ.map fun rv =>
      (rv.1 i, generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let trueBranchPaper : Fin n →
      FDist (Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n))) :=
    fun i => μ.map fun rv =>
      ((generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)).2.mask i,
        (rv.1 i,
          generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2)))
  let branchPaperMap : Fin n →
      ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) →
        Bool × ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
    fun i z => (z.2.2.mask i, (z.1, (z.2.1, z.2.2.dropTargetMask i)))
  have hfull :
      avgOutside S (fun i => FDist.tv (trueFull i) (LprodFull i)) ≤ β := by
    simpa [μ, Xvar, Lfull, LprodFull, trueFull] using
      G.avgOutside_generalRaoConditionedSource_fullPublic_arMinus_productTargetTv_le_of_density
        n σ S hout hA hβ hS hdense hbudget
  have hpoint :
      ∀ i : Fin n, i ∉ S →
        FDist.tv (trueBranchPaper i) (branchPaperTarget i) ≤
          FDist.tv (trueFull i) (LprodFull i) := by
    intro i _hi
    have htrue :
        (trueFull i).map (branchPaperMap i) = trueBranchPaper i := by
      dsimp [trueFull, trueBranchPaper, branchPaperMap, generalRaoPaperARMinusOfSample,
        generalRaoARMinusOfSample]
      rw [FDist.map_map]
    have htarget :
        (LprodFull i).map (branchPaperMap i) = branchPaperTarget i := by
      dsimp [LprodFull, branchPaperTarget, branchPaperMap, generalRaoPaperARMinusOfFullPublic]
      rw [FDist.map_bind]
      congr
      funext x
      rw [FDist.map_map]
    calc
      FDist.tv (trueBranchPaper i) (branchPaperTarget i) =
          FDist.tv ((trueFull i).map (branchPaperMap i))
            ((LprodFull i).map (branchPaperMap i)) := by
        rw [htrue, htarget]
      _ ≤ FDist.tv (trueFull i) (LprodFull i) :=
          FDist.tv_map_le (trueFull i) (LprodFull i) (branchPaperMap i)
  calc
    avgOutside S (fun i => FDist.tv (trueBranchPaper i) (branchPaperTarget i))
        ≤ avgOutside S (fun i => FDist.tv (trueFull i) (LprodFull i)) :=
      avgOutside_le_avgOutside_of_forall_le S
        (fun i => FDist.tv (trueBranchPaper i) (branchPaperTarget i))
        (fun i => FDist.tv (trueFull i) (LprodFull i))
        hpoint
    _ ≤ β := hfull

end

end

end Games.Rao
