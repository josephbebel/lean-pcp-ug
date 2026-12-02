import Games.Rao.General.Claim30.Final
import Games.Rao.General.ARMinus.RawFiber

/-!
# General-game Claim 30 from raw fixed-event fiber estimates

This file states the general-game Claim 30 conclusion in the form closest to the fixed-event TV
estimates displayed in Anup Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*. Instead of bounds on the `A R_{-i}` laws, it assumes bounds `γ₁`, `γ₂` on the averaged TV
distances between the conditioned repeated-question vector given Alice's (resp. Bob's) target
question and given the whole target pair. Data processing turns these into the `A R_{-i}` bounds
used by the theorems of `Games.Rao.General.Claim30.Final`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]

/-- If the averaged raw Alice and Bob question-fiber TVs are at most `γ₁` and `γ₂` and each
protocol has error `η ≥ 0`, then the completed output of the three-player Claim 30 sampler is
within `2γ₁ + 2γ₂ + 2η` of the conditioned coordinate-view law on average. -/
theorem _root_.Games.Game.avgOutside_generalRaoARMinusTriplePairCompletionOutput_views_tv_le_of_rawFiber_bounds
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {η γ₁ γ₂ : ℝ} (hη : 0 ≤ η)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hleftRaw :
      avgOutside S
        (fun j =>
          ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
            FDist.tv
              (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
              (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy))
        ≤ γ₁)
    (hrightRaw :
      avgOutside S
        (fun j =>
          ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
            FDist.tv
              (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
              (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2))
        ≤ γ₂) :
    avgOutside S
        (fun j =>
          FDist.tv
            (G.generalRaoARMinusTriplePairCompletionOutput n σ S hS j (P j))
            (G.conditionedCoordinateViews n σ S hS j))
      ≤ 2 * γ₁ + 2 * γ₂ + 2 * η := by
  exact
    G.avgOutside_generalRaoARMinusTriplePairCompletionOutput_views_tv_le_of_trueReference_bounds
      n σ S hS hη P
      (G.avgOutside_generalRaoARMinusLeftTrueReferenceTvError_le_of_rawFiber
        n σ S hS hleftRaw)
      (G.avgOutside_generalRaoARMinusRightTrueReferenceTvError_le_of_rawFiber
        n σ S hS hrightRaw)

/-- Lemma 15 for general games from raw fixed-event fiber estimates: if `G` has value at most
`1 - ε`, the winning probability on `S` is at least `2^(-γ² (n - |S|))`, the averaged raw Alice and
Bob question-fiber TVs are at most `γ₁` and `γ₂`, and the protocols have error `η ≥ 0` with
`2γ₁ + 2γ₂ + 2η ≤ 24γ`, then the averaged conditional winning probability over the coordinates
outside `S` is at most `1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rawFiberComponents_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ η γ₁ γ₂ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hη : 0 ≤ η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (P :
      ∀ j : Fin n,
        FDist.CorrProtocolApprox (SelectedAnswers A S × GeneralRaoR X Y n)
          (G.generalRaoARMinusTripleReferenceDistributions n σ S hS j) η)
    (hleftRaw :
      avgOutside S
        (fun j =>
          ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
            FDist.tv
              (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
              (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy))
        ≤ γ₁)
    (hrightRaw :
      avgOutside S
        (fun j =>
          ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
            FDist.tv
              (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
              (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2))
        ≤ γ₂)
    (hbudget : 2 * γ₁ + 2 * γ₂ + 2 * η ≤ 24 * γ) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  have hleft :
      avgOutside S (fun j =>
        G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ₁ :=
    G.avgOutside_generalRaoARMinusLeftTrueReferenceTvError_le_of_rawFiber n σ S hS hleftRaw
  have hright :
      avgOutside S (fun j =>
        G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ₂ :=
    G.avgOutside_generalRaoARMinusRightTrueReferenceTvError_le_of_rawFiber n σ S hS hrightRaw
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusTripleComponents_density
      n σ S hval hγ hη hS hdense P hleft hright hbudget

/-- The statement of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rawFiberComponents_density`
for any `η > 0`, with the three-family correlated-sampling protocols constructed by the finite
correlated-sampling theorem. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rawFiberComponents_density_existsProtocol
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ η γ₁ γ₂ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hη : 0 < η)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (hleftRaw :
      avgOutside S
        (fun j =>
          ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
            FDist.tv
              (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
              (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy))
        ≤ γ₁)
    (hrightRaw :
      avgOutside S
        (fun j =>
          ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
            FDist.tv
              (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
              (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2))
        ≤ γ₂)
    (hbudget : 2 * γ₁ + 2 * γ₂ + 2 * η ≤ 24 * γ) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  have hleft :
      avgOutside S (fun j =>
        G.generalRaoARMinusLeftTrueReferenceTvError n σ S hS j) ≤ γ₁ :=
    G.avgOutside_generalRaoARMinusLeftTrueReferenceTvError_le_of_rawFiber n σ S hS hleftRaw
  have hright :
      avgOutside S (fun j =>
        G.generalRaoARMinusRightTrueReferenceTvError n σ S hS j) ≤ γ₂ :=
    G.avgOutside_generalRaoARMinusRightTrueReferenceTvError_le_of_rawFiber n σ S hS hrightRaw
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusTripleComponents_density_existsProtocol
      n σ S hval hγ hη hS hdense hleft hright hbudget

end

end

end Games.Rao
