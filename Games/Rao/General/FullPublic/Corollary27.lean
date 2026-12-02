import Games.Rao.General.FullPublic.PiFiber

/-!
# Corollary 27 for the full public variable `R` (general games)

This file proves the conclusion of Corollary 27 of Anup Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*, for an arbitrary game, with `E = W_S` and the full public variable
`R` together with Alice's answers `A_S`. It applies the tensorization estimate
`avgOutside_generalRaoFullPublic_kernel_tv_le_of_density` and proves its per-fiber hypothesis with
`generalRaoFullPublicFiber_targetQuestion_product_tv_sum_le`.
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

local instance _root_.Games.Game.generalRaoFullCor27SourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

/-- Corollary 27 for `R` and `A_S`, for arbitrary games. Assume `S` is not everything, Alice's
answer alphabet has at most `2^c` elements, `0 ≤ β`, `2^{-d} ≤ Pr[W_S]` and
`c·|S| + d ≤ β²(n - |S|)`. Then the average over `i ∉ S` of the TV distance between the law of
`((R, A_S), (X_i, Y_i))` given `W_S` and the law that samples `(R, A_S)` given `W_S` and then
`(X_i, Y_i)` from the unconditioned question law given the coordinate-`i` part of `R` is at most
`β`. -/
theorem _root_.Games.Game.avgOutside_generalRaoConditionedSource_fullPublic_targetQuestion_productTv_le_of_density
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
    let Kfull : GeneralRaoFullR X Y n × SelectedAnswers A S → Fin n → FDist (X × Y) :=
      fun x i => FDist.condLawGiven μ Xvar (fun rv => rv.1 i) x
    let Lfull : GeneralRaoFullR X Y n × SelectedAnswers A S → Fin n → FDist (X × Y) :=
      fun x i =>
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoFullCoordPublic S i qv, qv.1)).condFst
            (generalRaoFullCoordPublicOfPublic x.1 i))
    avgOutside S
      (fun i =>
        FDist.tv
          ((μ.map Xvar).bind fun x => (Kfull x i).map fun xy => (x, xy))
          ((μ.map Xvar).bind fun x => (Lfull x i).map fun xy => (x, xy)))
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
  let K :
      {x : GeneralRaoFullR X Y n × SelectedAnswers A S //
        G.generalRaoFullPublicFiberMass n σ S x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist (X × Y) :=
    fun x i => Kfull x.1 i.1
  let L :
      {x : GeneralRaoFullR X Y n × SelectedAnswers A S //
        G.generalRaoFullPublicFiberMass n σ S x.1 x.2 ≠ 0} →
        {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist (X × Y) :=
    fun x i => Lfull x.1 i.1
  have hfiber :
      ∀ x : {x : GeneralRaoFullR X Y n × SelectedAnswers A S //
          G.generalRaoFullPublicFiberMass n σ S x.1 x.2 ≠ 0},
        (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
            FDist.tv (K x i) (L x i)) ≤
          Real.sqrt ((outsideCard S : ℝ) *
            log2 ((((G.generalRaoFullPublicFiberMass n σ S
              x.1.1 x.1.2 : NNReal) : ℝ))⁻¹)) := by
    intro x
    simpa [K, L, Kfull, Lfull, μ, Xvar] using
      G.generalRaoFullPublicFiber_targetQuestion_product_tv_sum_le n σ S hW x
  have hmain :
      avgOutside S
        (fun i =>
          FDist.tv
            ((FDist.publicFiberPosteriorFull
                ((G.generalRaoSource n).map
                  (generalRaoFullPublicVar (X := X) (Y := Y) S))
                (G.generalRaoFullPublicFiberMass n σ S)
                (G.generalRaoFullPublicFiberMass_eventMassNNReal_ne_zero n σ S hS)).bind
              fun x => (Kfull x i).map fun xy => (x, xy))
            ((FDist.publicFiberPosteriorFull
                ((G.generalRaoSource n).map
                  (generalRaoFullPublicVar (X := X) (Y := Y) S))
                (G.generalRaoFullPublicFiberMass n σ S)
                (G.generalRaoFullPublicFiberMass_eventMassNNReal_ne_zero n σ S hS)).bind
              fun x => (Lfull x i).map fun xy => (x, xy)))
        ≤ β := by
    exact
      G.avgOutside_generalRaoFullPublic_kernel_tv_le_of_density
        (α := X × Y) n σ S hout K L Kfull Lfull
        hA hβ hS hdense hbudget hfiber
        (by
          intro x i
          rfl)
        (by
          intro x i
          rfl)
  let hE :
      FDist.publicFiberEventMassNNReal
          ((G.generalRaoSource n).map
            (generalRaoFullPublicVar (X := X) (Y := Y) S))
          (G.generalRaoFullPublicFiberMass n σ S) ≠ 0 :=
    G.generalRaoFullPublicFiberMass_eventMassNNReal_ne_zero n σ S hS
  have hpost :
      FDist.publicFiberPosteriorFull
          ((G.generalRaoSource n).map
            (generalRaoFullPublicVar (X := X) (Y := Y) S))
          (G.generalRaoFullPublicFiberMass n σ S)
          hE =
        μ.map Xvar := by
    simpa [μ, Xvar, hE] using
      G.generalRaoFullPublicFiberPosteriorFull_eq_conditionedSource_map
        n σ S hW hE
  rw [show
    FDist.publicFiberPosteriorFull
        ((G.generalRaoSource n).map
          (generalRaoFullPublicVar (X := X) (Y := Y) S))
        (G.generalRaoFullPublicFiberMass n σ S)
        (G.generalRaoFullPublicFiberMass_eventMassNNReal_ne_zero n σ S hS) =
      μ.map Xvar by
        simpa [hE] using hpost] at hmain
  simpa [μ, Xvar, Kfull, Lfull] using hmain

end

end

end Games.Rao
