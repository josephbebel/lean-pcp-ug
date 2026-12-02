import Probability.FDist.Information.ConditionalMutualInfo
import Games.Rao.General.Claim30.RawFiberFinal

/-!
# Conditional-fiber form of the general-game raw Claim 30 hypotheses

Claim 30 of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*, is a
conditional-fiber TV comparison. The general-game Claim 30 theorems for the raw repeated-question
fibers take the same comparison written out as a weighted sum over target question pairs: the TV
distance between the conditioned question vector given Alice's (or Bob's) target question and
given the whole target pair. This file proves that the two forms are equal, and restates the
Claim 30 conclusion with conditional-fiber hypotheses.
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
variable [Nonempty X] [Nonempty Y]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The Alice raw fixed-event sum is the conditional-fiber TV for the full target pair
coarsened to Alice's target question. -/
theorem _root_.Games.Game.generalRaoRawAliceFiberTvSum_eq_condFiberTv
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
      FDist.tv
        (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
        (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy))
      =
    FDist.condFiberTv
      (G.conditionedQuestionsOnWins n σ S hS)
      (fun q : Fin n → X × Y => q j)
      Prod.fst
      (fun q => q) := by
  classical
  unfold FDist.condFiberTv FDist.fiberTv
  refine Finset.sum_congr rfl ?_
  intro xy _hxy
  congr 1
  rw [FDist.tv_comm]
  simp [FDist.condLawGiven, FDist.condLawGivenCoarse, conditionedRawQuestionsGivenCoordPair,
    conditionedRawQuestionsWithCoordPair, conditionedRawQuestionsGivenAliceCoord,
    conditionedRawQuestionsWithAliceCoord, qx]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- The Bob raw fixed-event sum is the conditional-fiber TV for the full target pair coarsened
to Bob's target question. -/
theorem _root_.Games.Game.generalRaoRawBobFiberTvSum_eq_condFiberTv
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
      FDist.tv
        (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
        (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2))
      =
    FDist.condFiberTv
      (G.conditionedQuestionsOnWins n σ S hS)
      (fun q : Fin n → X × Y => q j)
      Prod.snd
      (fun q => q) := by
  classical
  unfold FDist.condFiberTv FDist.fiberTv
  refine Finset.sum_congr rfl ?_
  intro xy _hxy
  congr 1

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If the averaged Alice conditional-fiber TV of the conditioned question vector is at most `γ`,
then so is the averaged weighted sum over target pairs of
`TV(given Alice's target question, given the target pair)`. -/
theorem _root_.Games.Game.avgOutside_generalRaoRawAliceFiberTv_le_of_condFiberTv
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {γ : ℝ}
    (hcond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            (G.conditionedQuestionsOnWins n σ S hS)
            (fun q : Fin n → X × Y => q j)
            Prod.fst
            (fun q => q))
        ≤ γ) :
    avgOutside S
      (fun j =>
        ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
          FDist.tv
            (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
            (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy))
      ≤ γ := by
  have heq :
      (fun j =>
        ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
          FDist.tv
            (G.conditionedRawQuestionsGivenAliceCoord n σ S hS j xy.1)
            (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy))
        =
      (fun j =>
        FDist.condFiberTv
          (G.conditionedQuestionsOnWins n σ S hS)
          (fun q : Fin n → X × Y => q j)
          Prod.fst
          (fun q => q)) := by
    funext j
    exact G.generalRaoRawAliceFiberTvSum_eq_condFiberTv n σ S hS j
  rw [heq]
  exact hcond

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] in
/-- If the averaged Bob conditional-fiber TV of the conditioned question vector is at most `γ`,
then so is the averaged weighted sum over target pairs of
`TV(given Bob's target question, given the target pair)`. -/
theorem _root_.Games.Game.avgOutside_generalRaoRawBobFiberTv_le_of_condFiberTv
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    {γ : ℝ}
    (hcond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            (G.conditionedQuestionsOnWins n σ S hS)
            (fun q : Fin n → X × Y => q j)
            Prod.snd
            (fun q => q))
        ≤ γ) :
    avgOutside S
      (fun j =>
        ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
          FDist.tv
            (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
            (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2))
      ≤ γ := by
  have heq :
      (fun j =>
        ∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
          FDist.tv
            (G.conditionedRawQuestionsGivenCoordPair n σ S hS j xy)
            (G.conditionedRawQuestionsGivenBobCoord n σ S hS j xy.2))
        =
      (fun j =>
        FDist.condFiberTv
          (G.conditionedQuestionsOnWins n σ S hS)
          (fun q : Fin n → X × Y => q j)
          Prod.snd
          (fun q => q)) := by
    funext j
    exact G.generalRaoRawBobFiberTvSum_eq_condFiberTv n σ S hS j
  rw [heq]
  exact hcond

/-- General-game Claim 30 conclusion from conditional-fiber TV bounds on the raw question fibers:
if `G` has value at most `1 - ε`, the winning probability on `S` is at least `2^(-γ² (n - |S|))`,
the averaged Alice and Bob conditional-fiber TVs are at most `γ₁` and `γ₂`, and
`2γ₁ + 2γ₂ + 2η ≤ 24γ` for some `η > 0`, then the average over `j ∉ S` of the conditional
winning probability in coordinate `j` is at most `1 - ε + 25γ`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_condFiberTv_density
    (G : Game X Y A B) [Nonempty A] [Nonempty B]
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
    (hleftCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            (G.conditionedQuestionsOnWins n σ S hS)
            (fun q : Fin n → X × Y => q j)
            Prod.fst
            (fun q => q))
        ≤ γ₁)
    (hrightCond :
      avgOutside S
        (fun j =>
          FDist.condFiberTv
            (G.conditionedQuestionsOnWins n σ S hS)
            (fun q : Fin n → X × Y => q j)
            Prod.snd
            (fun q => q))
        ≤ γ₂)
    (hbudget : 2 * γ₁ + 2 * γ₂ + 2 * η ≤ 24 * γ) :
    avgOutside S
      (fun j => G.conditionedCoordinateWinProb n σ S hS j)
      ≤ 1 - ε + 25 * γ := by
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rawFiberComponents_density_existsProtocol
      n σ S hval hγ hη hS hdense
      (G.avgOutside_generalRaoRawAliceFiberTv_le_of_condFiberTv n σ S hS hleftCond)
      (G.avgOutside_generalRaoRawBobFiberTv_le_of_condFiberTv n σ S hS hrightCond)
      hbudget

end

end

end Games.Rao
