import Games.Rao.General.FullPublic.ARMinusProduct

/-!
# The paper's variable `A R_{-i}` with the coordinate-`i` mask bit removed

In Section 6.2 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*,
`R_{-i}` removes coordinate `i` from `R` entirely, mask bit `V_i` included. `GeneralRaoR` erases the
coordinate-`i` question but keeps `V_i`. This file defines the variable that also erases `V_i`
(setting it to `false`), and applies this map to the Corollary 27 estimate of
`Games.Rao.General.FullPublic.ARMinusProduct`.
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

local instance _root_.Games.Game.generalRaoPaperARMinusSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

section

/-- `r` with its coordinate-`i` mask bit set to `false`. -/
def _root_.Games.Game.GeneralRaoR.dropTargetMask {n : ℕ} (r : GeneralRaoR X Y n) (i : Fin n) :
    GeneralRaoR X Y n where
  mask := fun j => if j = i then false else r.mask j
  question := r.question
  side := r.side

end

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y]
  [Nonempty A] in
/-- The paper's `A R_{-i}` of an auxiliary sample: Alice's answers on `S` and `R_{-i}` with the
coordinate-`i` mask bit erased. -/
def _root_.Games.Game.generalRaoPaperARMinusOfSample
    {n : ℕ} {S : Finset (Fin n)}
    (i : Fin n) (ω : GeneralRaoSample X Y A n S) :
    SelectedAnswers A S × GeneralRaoR X Y n :=
  (ω.a, ω.r.dropTargetMask i)

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y]
  [Nonempty A] in
/-- The paper's `A R_{-i}` computed from a value `(R, A_S)`: erase coordinate `i` of `R`, including
its mask bit. -/
def _root_.Games.Game.generalRaoPaperARMinusOfFullPublic
    {n : ℕ} (S : Finset (Fin n)) (i : Fin n)
    (x : GeneralRaoFullR X Y n × SelectedAnswers A S) :
    SelectedAnswers A S × GeneralRaoR X Y n :=
  (x.2, (x.1.erase i).dropTargetMask i)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y]
  [Nonempty A] in
/-- On every source sample, `generalRaoPaperARMinusOfFullPublic` applied to `(R, A_S)` equals
`generalRaoPaperARMinusOfSample` of the auxiliary sample. -/
theorem _root_.Games.Game.generalRaoPaperARMinusOfFullPublic_eq_sample
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    generalRaoPaperARMinusOfFullPublic (X := X) (Y := Y) (A := A) S i
        (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
          generalRaoSelectedAliceVar σ S rv) =
      generalRaoPaperARMinusOfSample i (G.generalRaoSample n σ S i rv.1 rv.2) := by
  simp [generalRaoPaperARMinusOfFullPublic, generalRaoPaperARMinusOfSample,
    generalRaoSelectedAliceVar, generalRaoFullPublicVar, generalRaoSample,
    generalRaoFullR_erase_eq_generalRaoR]

/-- Corollary 27 for the paper's variable `(X_i, Y_i, A, R_{-i})` (mask bit `V_i` erased). Under the
hypotheses of
`avgOutside_generalRaoConditionedSource_fullPublic_arMinus_productTargetTv_le_of_density`, the
average over `i ∉ S` of the TV distance between the law of this variable given `W_S` and the law
that samples `(R, A)` given `W_S`, then `(X_i, Y_i)` from the unconditioned question law given the
coordinate-`i` part of `R`, is at most `β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoConditionedSource_fullPublic_paperARMinus_productTargetTv_le_of_density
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
    let Lprod : Fin n → FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
      fun i =>
        (μ.map Xvar).bind fun x =>
          (Lfull x i).map fun xy => (xy, generalRaoPaperARMinusOfFullPublic S i x)
    avgOutside S
      (fun i =>
        FDist.tv
          (μ.map fun rv =>
            (rv.1 i, generalRaoPaperARMinusOfSample i
              (G.generalRaoSample n σ S i rv.1 rv.2)))
          (Lprod i))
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
  let LprodPaper : Fin n → FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
    fun i =>
      (μ.map Xvar).bind fun x =>
        (Lfull x i).map fun xy => (xy, generalRaoPaperARMinusOfFullPublic S i x)
  let trueFull : Fin n → FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
    fun i => μ.map fun rv =>
      (rv.1 i, generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2))
  let truePaper : Fin n → FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
    fun i => μ.map fun rv =>
      (rv.1 i, generalRaoPaperARMinusOfSample i
        (G.generalRaoSample n σ S i rv.1 rv.2))
  let paperMap : Fin n →
      ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) →
        ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
    fun i z => (z.1, (z.2.1, z.2.2.dropTargetMask i))
  have hfull :
      avgOutside S (fun i => FDist.tv (trueFull i) (LprodFull i)) ≤ β := by
    simpa [μ, Xvar, Lfull, LprodFull, trueFull] using
      G.avgOutside_generalRaoConditionedSource_fullPublic_arMinus_productTargetTv_le_of_density
        n σ S hout hA hβ hS hdense hbudget
  have hpoint :
      ∀ i : Fin n, i ∉ S →
        FDist.tv (truePaper i) (LprodPaper i) ≤
          FDist.tv (trueFull i) (LprodFull i) := by
    intro i _hi
    have htrue :
        (trueFull i).map (paperMap i) = truePaper i := by
      dsimp [trueFull, truePaper, paperMap, generalRaoPaperARMinusOfSample,
        generalRaoARMinusOfSample]
      rw [FDist.map_map]
    have htarget :
        (LprodFull i).map (paperMap i) = LprodPaper i := by
      dsimp [LprodFull, LprodPaper, paperMap, generalRaoPaperARMinusOfFullPublic]
      rw [FDist.map_bind]
      congr
      funext x
      rw [FDist.map_map]
    calc
      FDist.tv (truePaper i) (LprodPaper i) =
          FDist.tv ((trueFull i).map (paperMap i)) ((LprodFull i).map (paperMap i)) := by
        rw [htrue, htarget]
      _ ≤ FDist.tv (trueFull i) (LprodFull i) :=
          FDist.tv_map_le (trueFull i) (LprodFull i) (paperMap i)
  calc
    avgOutside S (fun i => FDist.tv (truePaper i) (LprodPaper i))
        ≤ avgOutside S (fun i => FDist.tv (trueFull i) (LprodFull i)) :=
      avgOutside_le_avgOutside_of_forall_le S
        (fun i => FDist.tv (truePaper i) (LprodPaper i))
        (fun i => FDist.tv (trueFull i) (LprodFull i))
        hpoint
    _ ≤ β := hfull

end

end

end Games.Rao
