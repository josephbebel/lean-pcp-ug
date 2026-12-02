import Probability.FDist.TotalVariation.DataProcessingBindMap
import Games.Rao.General.FullPublic.Corollary27

/-!
# Corollary 27 for the variable `(X_i, Y_i, A, R_{-i})` (general games)

This file applies the erasure `R ↦ R_{-i}` to the Corollary 27 estimate for the full public
variable `R` (Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*). The
result compares the law of `(X_i, Y_i, A, R_{-i})` given `W_S` with the product law that first
samples `(R, A)` given `W_S` and then samples `(X_i, Y_i)` from its unconditioned law given the
coordinate-`i` part of `R`.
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

local instance _root_.Games.Game.generalRaoFullARMinusProductSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [Nonempty X] [Nonempty Y]
  [Nonempty A] in
/-- Alice's answers on `S` paired with `R` with coordinate `i` erased equal the `A R_{-i}`
variable of the auxiliary sample `generalRaoSample`. -/
theorem _root_.Games.Game.generalRaoARMinusOfFullPublic_eq_sample
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (i : Fin n)
    (rv : (Fin n → X × Y) × (Fin n → Bool)) :
    (generalRaoSelectedAliceVar σ S rv,
        (generalRaoFullPublicVar (X := X) (Y := Y) S rv).erase i) =
      generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2) := by
  simp [generalRaoSelectedAliceVar, generalRaoFullPublicVar, generalRaoARMinusOfSample,
    generalRaoSample, generalRaoFullR_erase_eq_generalRaoR]

/-- Corollary 27 for `(X_i, Y_i, A, R_{-i})`. Assume `S` is not everything, Alice's answer alphabet
has at most `2^c` elements, `0 ≤ β`, `2^{-d} ≤ Pr[W_S]` and `c·|S| + d ≤ β²(n - |S|)`. Then the
average over `i ∉ S` of the TV distance between the law of `((X_i, Y_i), (A, R_{-i}))` given `W_S`
and the following law is at most `β`: sample `(R, A)` given `W_S`, then `(X_i, Y_i)` from the
unconditioned question law given the coordinate-`i` part of `R`, and erase coordinate `i` from
`R`. -/
theorem _root_.Games.Game.avgOutside_generalRaoConditionedSource_fullPublic_arMinus_productTargetTv_le_of_density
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
          (Lfull x i).map fun xy => (xy, (x.2, x.1.erase i))
    avgOutside S
      (fun i =>
        FDist.tv
          (μ.map fun rv =>
            (rv.1 i, generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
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
  let Kfull : GeneralRaoFullR X Y n × SelectedAnswers A S → Fin n → FDist (X × Y) :=
    fun x i => FDist.condLawGiven μ Xvar (fun rv => rv.1 i) x
  let Lfull : GeneralRaoFullR X Y n × SelectedAnswers A S → Fin n → FDist (X × Y) :=
    fun x i =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S i qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic x.1 i))
  let Lprod : Fin n → FDist ((X × Y) × (SelectedAnswers A S × GeneralRaoR X Y n)) :=
    fun i =>
      (μ.map Xvar).bind fun x =>
        (Lfull x i).map fun xy => (xy, (x.2, x.1.erase i))
  let mappedTv : Fin n → ℝ := fun i =>
    FDist.tv
      ((μ.map Xvar).bind fun x => (Kfull x i).map fun xy => (xy, (x.2, x.1.erase i)))
      (Lprod i)
  let packedTv : Fin n → ℝ := fun i =>
    FDist.tv
      ((μ.map Xvar).bind fun x => (Kfull x i).map fun xy => (x, xy))
      ((μ.map Xvar).bind fun x => (Lfull x i).map fun xy => (x, xy))
  have hfull : avgOutside S packedTv ≤ β := by
    simpa [μ, Xvar, Kfull, Lfull, packedTv] using
      G.avgOutside_generalRaoConditionedSource_fullPublic_targetQuestion_productTv_le_of_density
        n σ S hout hA hβ hS hdense hbudget
  have hmapped : avgOutside S mappedTv ≤ β := by
    refine le_trans ?_ hfull
    exact avgOutside_le_avgOutside_of_forall_le S mappedTv packedTv (by
      intro i _hi
      dsimp [mappedTv, packedTv, Lprod]
      exact
        FDist.tv_bind_kernel_map_le_packed_det
          (μ.map Xvar) (fun x => Kfull x i) (fun x => Lfull x i)
          (fun x xy => (xy, (x.2, x.1.erase i))))
  have htrue :
      ∀ i : Fin n,
        (μ.map Xvar).bind (fun x => (Kfull x i).map fun xy =>
            (xy, (x.2, x.1.erase i))) =
          μ.map fun rv =>
            (rv.1 i,
              generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)) := by
    intro i
    have hbind :=
      FDist.bind_condLawGiven_map_pair_eq_map_det
        μ Xvar (fun rv => rv.1 i)
        (fun x xy => (xy, (x.2, x.1.erase i)))
    calc
      (μ.map Xvar).bind (fun x => (Kfull x i).map fun xy =>
          (xy, (x.2, x.1.erase i)))
          =
        μ.map fun rv => (rv.1 i, ((Xvar rv).2, (Xvar rv).1.erase i)) := by
          simpa [Kfull] using hbind
      _ =
        μ.map fun rv =>
          (rv.1 i,
            generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)) := by
          apply FDist.ext
          intro z
          rw [FDist.map_apply, FDist.map_apply]
          apply FDist.probNNReal_congr
          intro rv
          dsimp [Xvar]
          rw [G.generalRaoARMinusOfFullPublic_eq_sample n σ S i rv]
  calc
    avgOutside S
      (fun i =>
        FDist.tv
          (μ.map fun rv =>
            (rv.1 i, generalRaoARMinusOfSample (G.generalRaoSample n σ S i rv.1 rv.2)))
          (Lprod i))
        =
      avgOutside S mappedTv := by
        congr 1
        funext i
        dsimp [mappedTv]
        rw [htrue i]
    _ ≤ β := hmapped

end

end

end Games.Rao
