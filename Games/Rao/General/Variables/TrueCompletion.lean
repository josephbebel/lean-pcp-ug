import Games.Rao.General.ARMinus.Errors
import Games.Rao.General.Variables.TrueReference

/-!
# Reducing the general Rao completion error to a local product law

The completion step of the general Rao construction (Claim 30 of Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*) is local: it suffices that on each fiber of
`((X_i, Y_i), A, R_{-i})` with positive mass, the product of Alice's and Bob's completion kernels
equals the conditional law of the overwritten question-vector pair. This file proves that this
local identity makes the completion procedure reproduce the conditioned question law exactly, so
the error `generalRaoARMinusTrueIdealError` vanishes.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- Fix a target question pair `xy`. If on every positive atom `ζ` of the law of `(A, R_{-i})`
given `(X_i, Y_i) = xy` the product of the two completion kernels equals the conditional law of the
overwritten views given `ζ`, then sampling `ζ` and completing reproduces the law of the overwritten
view pair under the Rao sample law given `(X_i, Y_i) = xy`. -/
theorem _root_.Games.Game.generalRaoARMinusTrueReferenceLaw_productCompletion_eq_sameSampleViews_of_localProduct
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) (xy : X × Y)
    (hlocal :
      ∀ ζ : SelectedAnswers A S × GeneralRaoR X Y n,
        (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).p ζ ≠ 0 →
          letI : Nonempty ((Fin n → X) × (Fin n → Y)) :=
            ⟨(fun _ => G.generalRaoDefaultQuestion.1,
              fun _ => G.generalRaoDefaultQuestion.2)⟩
          (G.generalRaoARMinusLeftViewKernel n σ S hS j xy.1 ζ).prod
              (G.generalRaoARMinusRightViewKernel n σ S hS j xy.2 ζ) =
            ((G.generalRaoSampleGivenCoordPair n σ S hS j xy).map fun ω =>
              (generalRaoARMinusOfSample ω,
                (G.generalRaoPhi n j xy.1 ω, G.generalRaoPsi n j xy.2 ω))).condFst ζ) :
    (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).bind
        (fun ζ =>
          ((G.generalRaoARMinusLeftViewKernel n σ S hS j xy.1 ζ).prod
            (G.generalRaoARMinusRightViewKernel n σ S hS j xy.2 ζ)).map fun views =>
              ((xy.1, views.1), (xy.2, views.2))) =
      (G.generalRaoSampleGivenCoordPair n σ S hS j xy).map
        (fun ω =>
          ((xy.1, G.generalRaoPhi n j xy.1 ω),
            (xy.2, G.generalRaoPsi n j xy.2 ω))) := by
  classical
  let : Nonempty ((Fin n → X) × (Fin n → Y)) :=
    ⟨(fun _ => G.generalRaoDefaultQuestion.1,
      fun _ => G.generalRaoDefaultQuestion.2)⟩
  let T : FDist (GeneralRaoSample X Y A n S) :=
    G.generalRaoSampleGivenCoordPair n σ S hS j xy
  let Bvar : GeneralRaoSample X Y A n S → SelectedAnswers A S × GeneralRaoR X Y n :=
    generalRaoARMinusOfSample
  let Vvar : GeneralRaoSample X Y A n S → (Fin n → X) × (Fin n → Y) :=
    fun ω => (G.generalRaoPhi n j xy.1 ω, G.generalRaoPsi n j xy.2 ω)
  let J : FDist ((SelectedAnswers A S × GeneralRaoR X Y n) ×
      ((Fin n → X) × (Fin n → Y))) :=
    T.map fun ω => (Bvar ω, Vvar ω)
  have hbase :
      J.map Prod.fst = G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy := by
    dsimp [J, T, Bvar, generalRaoARMinusTrueReferenceLaw]
    rw [FDist.map_map]
  have hbind :
      (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).bind
          (fun ζ =>
            ((G.generalRaoARMinusLeftViewKernel n σ S hS j xy.1 ζ).prod
              (G.generalRaoARMinusRightViewKernel n σ S hS j xy.2 ζ)).map fun views =>
                ((xy.1, views.1), (xy.2, views.2))) =
        (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).bind
          (fun ζ => (J.condFst ζ).map fun views =>
            ((xy.1, views.1), (xy.2, views.2))) := by
    refine FDist.bind_congr_of_pos_kernel _ _ _ ?_
    intro ζ hζ
    rw [hlocal ζ hζ]
  have hreconstruct :
      (J.map Prod.fst).bind
          (fun ζ => (J.condFst ζ).map fun views =>
            ((xy.1, views.1), (xy.2, views.2))) =
        J.map fun z => ((xy.1, z.2.1), (xy.2, z.2.2)) := by
    calc
      (J.map Prod.fst).bind
          (fun ζ => (J.condFst ζ).map fun views =>
            ((xy.1, views.1), (xy.2, views.2)))
          =
        ((J.map Prod.fst).bind
            (fun ζ => (J.condFst ζ).map fun views => (ζ, views))).map
          (fun z => ((xy.1, z.2.1), (xy.2, z.2.2))) := by
          rw [FDist.map_bind]
          congr
          funext ζ
          rw [FDist.map_map]
      _ = J.map fun z => ((xy.1, z.2.1), (xy.2, z.2.2)) := by
          rw [FDist.bind_fst_condFst J]
  have hJmap :
      J.map (fun z => ((xy.1, z.2.1), (xy.2, z.2.2))) =
        T.map
          (fun ω =>
            ((xy.1, G.generalRaoPhi n j xy.1 ω),
              (xy.2, G.generalRaoPsi n j xy.2 ω))) := by
    dsimp [J, T, Bvar, Vvar]
    rw [FDist.map_map]
  calc
    (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).bind
        (fun ζ =>
          ((G.generalRaoARMinusLeftViewKernel n σ S hS j xy.1 ζ).prod
            (G.generalRaoARMinusRightViewKernel n σ S hS j xy.2 ζ)).map fun views =>
              ((xy.1, views.1), (xy.2, views.2)))
        =
      (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).bind
        (fun ζ => (J.condFst ζ).map fun views =>
          ((xy.1, views.1), (xy.2, views.2))) := hbind
    _ = (J.map Prod.fst).bind
        (fun ζ => (J.condFst ζ).map fun views =>
          ((xy.1, views.1), (xy.2, views.2))) := by
          rw [hbase]
    _ = J.map fun z => ((xy.1, z.2.1), (xy.2, z.2.2)) := hreconstruct
    _ = T.map
          (fun ω =>
            ((xy.1, G.generalRaoPhi n j xy.1 ω),
              (xy.2, G.generalRaoPsi n j xy.2 ω))) := hJmap

omit [DecidableEq X] [DecidableEq Y] in
/-- If the local product identity holds on every positive fiber `(xy, ζ)`, the completion
procedure started from the law of `(A, R_{-i})` given `(X_i, Y_i)`
(`generalRaoARMinusTrueCompletionSameSampleOutput`) equals the conditioned coordinate-view law
`conditionedCoordinateViews`. -/
theorem _root_.Games.Game.generalRaoARMinusTrueCompletionSameSampleOutput_eq_views_of_localProduct
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n)
    (hlocal :
      ∀ xy : X × Y,
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy ≠ 0 →
          ∀ ζ : SelectedAnswers A S × GeneralRaoR X Y n,
            (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).p ζ ≠ 0 →
              letI : Nonempty ((Fin n → X) × (Fin n → Y)) :=
                ⟨(fun _ => G.generalRaoDefaultQuestion.1,
                  fun _ => G.generalRaoDefaultQuestion.2)⟩
              (G.generalRaoARMinusLeftViewKernel n σ S hS j xy.1 ζ).prod
                  (G.generalRaoARMinusRightViewKernel n σ S hS j xy.2 ζ) =
                ((G.generalRaoSampleGivenCoordPair n σ S hS j xy).map fun ω =>
                  (generalRaoARMinusOfSample ω,
                    (G.generalRaoPhi n j xy.1 ω, G.generalRaoPsi n j xy.2 ω))).condFst ζ) :
    G.generalRaoARMinusTrueCompletionSameSampleOutput n σ S hS j =
      G.conditionedCoordinateViews n σ S hS j := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ S hS).map fun q => q j
  let Kprod : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).bind
      (fun ζ =>
        ((G.generalRaoARMinusLeftViewKernel n σ S hS j xy.1 ζ).prod
          (G.generalRaoARMinusRightViewKernel n σ S hS j xy.2 ζ)).map fun views =>
            ((xy.1, views.1), (xy.2, views.2)))
  let Ksample : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (G.generalRaoSampleGivenCoordPair n σ S hS j xy).map
      (fun ω =>
        ((xy.1, G.generalRaoPhi n j xy.1 ω),
          (xy.2, G.generalRaoPsi n j xy.2 ω)))
  have hbind : Pxy.bind Kprod = Pxy.bind Ksample := by
    refine FDist.bind_congr_of_pos_kernel Pxy Kprod Ksample ?_
    intro xy hxy
    dsimp [Kprod, Ksample]
    exact
      G.generalRaoARMinusTrueReferenceLaw_productCompletion_eq_sameSampleViews_of_localProduct
        n σ S hS j xy (hlocal xy hxy)
  calc
    G.generalRaoARMinusTrueCompletionSameSampleOutput n σ S hS j =
        Pxy.bind Kprod := by
          rfl
    _ = Pxy.bind Ksample := hbind
    _ = G.conditionedCoordinateViews n σ S hS j :=
          G.generalRaoSampleGivenCoordPair_sameSampleOutput_eq_views n σ S hS j

omit [DecidableEq X] [DecidableEq Y] in
/-- If the local product identity holds on every positive fiber `(xy, ζ)`, the total variation
error `generalRaoARMinusTrueIdealError` is zero. -/
theorem _root_.Games.Game.generalRaoARMinusTrueIdealError_eq_zero_of_localProduct
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n)
    (hlocal :
      ∀ xy : X × Y,
        ((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy ≠ 0 →
          ∀ ζ : SelectedAnswers A S × GeneralRaoR X Y n,
            (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).p ζ ≠ 0 →
              letI : Nonempty ((Fin n → X) × (Fin n → Y)) :=
                ⟨(fun _ => G.generalRaoDefaultQuestion.1,
                  fun _ => G.generalRaoDefaultQuestion.2)⟩
              (G.generalRaoARMinusLeftViewKernel n σ S hS j xy.1 ζ).prod
                  (G.generalRaoARMinusRightViewKernel n σ S hS j xy.2 ζ) =
                ((G.generalRaoSampleGivenCoordPair n σ S hS j xy).map fun ω =>
                  (generalRaoARMinusOfSample ω,
                    (G.generalRaoPhi n j xy.1 ω, G.generalRaoPsi n j xy.2 ω))).condFst ζ) :
    G.generalRaoARMinusTrueIdealError n σ S hS j = 0 := by
  unfold generalRaoARMinusTrueIdealError
  rw [G.generalRaoARMinusTrueCompletionSameSampleOutput_eq_views_of_localProduct
    n σ S hS j hlocal]
  exact FDist.tv_self (G.conditionedCoordinateViews n σ S hS j)

end

end

end Games.Rao
