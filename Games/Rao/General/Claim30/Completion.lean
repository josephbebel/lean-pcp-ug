import Probability.FDist.BindAssoc
import Games.Rao.General.Claim30.ThirdPlayer

/-!
# Completing the sampled `A R_{-i}` pair in general games

In the general-game form of Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*, a correlated-sampling protocol on three families of `A R_{-i}` laws (Alice's
endpoint laws, Bob's endpoint laws, and the true law given the target question pair, sampled by a
third player) produces Alice's and Bob's values of `A R_{-i}`. Each player then completes the
remaining repeated-question view from their own endpoint-conditioned fiber. This file shows that
applying the same completion kernels to the pair and to the third player's diagonal pair does not
increase total variation, so the averaged bound `2γ₁ + 2γ₂ + 2η` of the third-player comparison
carries over to the completed outputs, and identifies the completed diagonal output with the true
full-question-pair completion.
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

/-- Completion kernel: from a question pair `(x, y)` and a pair of sampled `A R_{-i}` values
`(ζ_A, ζ_B)`, Alice completes her repeated view from `ζ_A` and Bob his from `ζ_B`, independently. -/
def _root_.Games.Game.generalRaoARMinusTriplePairCompletionKernel
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    (X × Y) × GeneralRaoARMinusSamplePair X Y A n S →
      FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  fun z =>
    ((G.generalRaoARMinusLeftViewKernel n σ S hS j z.1.1 z.2.1).prod
      (G.generalRaoARMinusRightViewKernel n σ S hS j z.1.2 z.2.2)).map fun views =>
        ((z.1.1, views.1), (z.1.2, views.2))

/-- Completed output of Alice and Bob: the law of `generalRaoARMinusTriplePairOutput` followed by
the completion kernel `generalRaoARMinusTriplePairCompletionKernel`. -/
def _root_.Games.Game.generalRaoARMinusTriplePairCompletionOutput
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  (G.generalRaoARMinusTriplePairOutput n σ S hS j P).bind
    (G.generalRaoARMinusTriplePairCompletionKernel n σ S hS j)

/-- Completed output obtained from the third player's diagonal law
`generalRaoARMinusTripleTrueDiagonalOutput`, followed by the same completion kernel. -/
def _root_.Games.Game.generalRaoARMinusTripleTrueDiagonalCompletionOutput
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
  (G.generalRaoARMinusTripleTrueDiagonalOutput n σ S hS j P).bind
    (G.generalRaoARMinusTriplePairCompletionKernel n σ S hS j)

/-- Completing the sampled pair with the same local kernels cannot increase total variation. -/
theorem _root_.Games.Game.generalRaoARMinusTriplePairCompletionOutput_trueDiagonalCompletion_tv_le
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    FDist.tv
        (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j P)
        (G.generalRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j P)
      ≤
    FDist.tv
        (G.generalRaoARMinusTriplePairOutput n σ S hS j P)
        (G.generalRaoARMinusTripleTrueDiagonalOutput n σ S hS j P) := by
  exact FDist.tv_bind_le
    (G.generalRaoARMinusTriplePairOutput n σ S hS j P)
    (G.generalRaoARMinusTripleTrueDiagonalOutput n σ S hS j P)
    (G.generalRaoARMinusTriplePairCompletionKernel n σ S hS j)

/-- If the averaged Alice and Bob endpoint-versus-true `A R_{-i}` errors are at most `γ₁` and
`γ₂`, and each protocol has error `η ≥ 0`, then the averaged TV distance between the completed
pair output and the completed diagonal output is at most `2γ₁ + 2γ₂ + 2η`. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusTriplePairCompletionOutput_trueDiagonalCompletion_tv_le_of_trueReference_bounds
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {η γ₁ γ₂ : ℝ} (hη : 0 ≤ η)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hleft :
      avgOutside S (fun j =>
        G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ₁)
    (hright :
      avgOutside S (fun j =>
        G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ₂) :
    avgOutside S
        (fun j =>
          FDist.tv
            (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
            (G.generalRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j (P j)))
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
  have hdom :
      avgOutside S
          (fun j =>
            FDist.tv
              (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
              (G.generalRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j (P j)))
        ≤ avgOutside S
            (fun j =>
              FDist.tv
                (G.generalRaoARMinusTriplePairOutput n σ S hS j (P j))
                (G.generalRaoARMinusTripleTrueDiagonalOutput n σ S hS j (P j))) :=
    avgOutside_le_avgOutside_of_forall_le S _ _ (by
      intro j _hj
      exact
        G.generalRaoARMinusTriplePairCompletionOutput_trueDiagonalCompletion_tv_le
          n σ S hS j (P j))
  exact le_trans hdom
    (G.avgOutside_generalRaoARMinusTriplePairOutput_trueDiagonal_tv_le_of_trueReference_bounds
      n σ S hS hη P hleft hright)

/-- The conditioned third-player diagonal completion is the true full-question-pair
`A R_{-i}` completion. -/
theorem _root_.Games.Game.generalRaoARMinusTripleTrueDiagonalCompletionOutput_eq_trueCompletion
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) {η : ℝ}
    (P :
      FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
        (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η) :
    G.generalRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j P =
      G.generalRaoARMinusTrueCompletionSameSampleOutput n σ S hS j := by
  classical
  let Pxy := (G.conditionedQuestionsOnWins n σ S hS).map fun q => q j
  let DT : X × Y → {D : FDist (SelectedAnswers A S × GeneralRaoR X Y n) //
      D ∈ G.generalRaoARMinusTripleReferenceDistributions n σ S hS j} :=
    fun xy => G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy
  let H :
      (X × Y) × GeneralRaoARMinusSamplePair X Y A n S →
        FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) :=
    G.generalRaoARMinusTriplePairCompletionKernel n σ S hS j
  let Ksample : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (P.ρ.map fun r => P.sample (DT xy) r).bind fun ζ =>
      ((G.generalRaoARMinusLeftViewKernel n σ S hS j xy.1 ζ).prod
        (G.generalRaoARMinusRightViewKernel n σ S hS j xy.2 ζ)).map fun views =>
          ((xy.1, views.1), (xy.2, views.2))
  let Ktrue : X × Y → FDist ((X × (Fin n → X)) × (Y × (Fin n → Y))) := fun xy =>
    (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy).bind fun ζ =>
      ((G.generalRaoARMinusLeftViewKernel n σ S hS j xy.1 ζ).prod
        (G.generalRaoARMinusRightViewKernel n σ S hS j xy.2 ζ)).map fun views =>
          ((xy.1, views.1), (xy.2, views.2))
  have hdiag :
      G.generalRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j P =
        Pxy.bind Ksample := by
    unfold generalRaoARMinusTripleTrueDiagonalCompletionOutput
      generalRaoARMinusTripleTrueDiagonalOutput
    change
      (Pxy.bind fun xy =>
        P.ρ.map fun r =>
          let ζ := P.sample (DT xy) r
          (xy, (ζ, ζ))).bind H = Pxy.bind Ksample
    rw [FDist.bind_bind]
    congr
    funext xy
    dsimp [Ksample, H, generalRaoARMinusTriplePairCompletionKernel]
    rw [FDist.bind_map_eq_bind_comp]
    symm
    rw [FDist.bind_map_eq_bind_comp]
    rfl
  have hkernels : Ksample = Ktrue := by
    funext xy
    dsimp [Ksample, Ktrue, DT]
    rw [P.marginal (G.generalRaoARMinusTripleReferenceDTrue n σ S hS j xy)]
    rfl
  calc
    G.generalRaoARMinusTripleTrueDiagonalCompletionOutput n σ S hS j P =
        Pxy.bind Ksample := hdiag
    _ = Pxy.bind Ktrue := by
          rw [hkernels]
    _ = G.generalRaoARMinusTrueCompletionSameSampleOutput n σ S hS j := by
          rfl

end

end

end Games.Rao
