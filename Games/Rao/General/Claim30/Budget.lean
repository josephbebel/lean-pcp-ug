import Games.Rao.General.ARMinus.EmbeddingBudget
import Games.Rao.General.Variables.LocalProduct

/-!
# Lemma 15 for general games from the Claim 30 components

This file states the inputs of the general-game `A R_{-i}` argument in the form of Claim 30 of
Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*. The results of
`Games.Rao.General.ARMinus.EmbeddingBudget` take a bound on the endpoint mismatch and a bound on
the same-sample ideal error. Here both are reduced, by the triangle inequality and the identity
`generalRaoARMinusTrueIdealError_eq_zero` (the true local-completion output is exactly the
conditioned view law), to the two components that appear in the paper:

* Alice's endpoint `A R_{-i}` law versus the true law given the target question pair,
* Bob's endpoint `A R_{-i}` law versus the true law given the target question pair.

The averaged bound on these components is the content of the fixed-event theorem.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Probability Games.Game

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] [DecidableEq Y] in
/-- The weighted endpoint mismatch `generalRaoARMinusReferenceTvError` is at most the sum of the
weighted Alice-versus-true and true-versus-Bob `A R_{-i}` TV distances (triangle inequality in
each target pair). -/
theorem _root_.Games.Game.generalRaoARMinusReferenceTvError_le_endpoint_true
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (j : Fin n) :
    G.generalRaoARMinusReferenceTvError n σ S hS j ≤
      (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
        FDist.tv
          (G.generalRaoARMinusReferenceDA n σ S hS j xy.1).val
          (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy)) +
      (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q j).p xy : ℝ) *
        FDist.tv
          (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy)
          (G.generalRaoARMinusReferenceDB n σ S hS j xy.2).val) := by
  let Pxy := (G.conditionedQuestionsOnWins n σ S hS).map fun q => q j
  let aliceErr : X × Y → ℝ := fun xy =>
    FDist.tv
      (G.generalRaoARMinusReferenceDA n σ S hS j xy.1).val
      (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy)
  let bobErr : X × Y → ℝ := fun xy =>
    FDist.tv
      (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy)
      (G.generalRaoARMinusReferenceDB n σ S hS j xy.2).val
  let refErr : X × Y → ℝ := fun xy =>
    FDist.tv
      (G.generalRaoARMinusReferenceDA n σ S hS j xy.1).val
      (G.generalRaoARMinusReferenceDB n σ S hS j xy.2).val
  have hpoint : ∀ xy : X × Y, refErr xy ≤ aliceErr xy + bobErr xy := by
    intro xy
    exact FDist.tv_triangle
      (G.generalRaoARMinusReferenceDA n σ S hS j xy.1).val
      (G.generalRaoARMinusTrueReferenceLaw n σ S hS j xy)
      (G.generalRaoARMinusReferenceDB n σ S hS j xy.2).val
  unfold generalRaoARMinusReferenceTvError
  change (∑ xy, (Pxy.p xy : ℝ) * refErr xy) ≤
    (∑ xy, (Pxy.p xy : ℝ) * aliceErr xy) + ∑ xy, (Pxy.p xy : ℝ) * bobErr xy
  calc
    (∑ xy, (Pxy.p xy : ℝ) * refErr xy)
        ≤ ∑ xy, (Pxy.p xy : ℝ) * (aliceErr xy + bobErr xy) := by
          exact Finset.sum_le_sum (by
            intro xy _hxy
            exact mul_le_mul_of_nonneg_left (hpoint xy) (NNReal.coe_nonneg _))
    _ = (∑ xy, (Pxy.p xy : ℝ) * aliceErr xy) +
          ∑ xy, (Pxy.p xy : ℝ) * bobErr xy := by
          rw [show
            (∑ xy, (Pxy.p xy : ℝ) * (aliceErr xy + bobErr xy)) =
              ∑ xy, ((Pxy.p xy : ℝ) * aliceErr xy + (Pxy.p xy : ℝ) * bobErr xy) by
                refine Finset.sum_congr rfl ?_
                intro xy _hxy
                ring]
          rw [Finset.sum_add_distrib]

variable [DecidableEq A]

/-- Lemma 15 for general games, Alice reference, from the Claim 30 components: if `G` has value at
most `1 - ε`, the winning probability on `S` is at least `2^(-γ² (n - |S|))`, the weighted
Alice-versus-true and true-versus-Bob `A R_{-i}` TVs at `i ∉ S` are at most `leftTrue i` and
`rightTrue i`, and the average over `i ∉ S` of `2 (leftTrue i + rightTrue i) + η i + leftTrue i`
is at most `24γ` for some `η i > 0`, then the averaged conditional winning probability is at most
`1 - ε + 25γ`. In Rao's argument the component bounds come from the fixed-event estimates. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusClaim30Components_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (η leftTrue rightTrue : Fin n → ℝ)
    (hη : ∀ i : Fin n, i ∉ S → 0 < η i)
    (hleft :
      ∀ i : Fin n, i ∉ S →
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          FDist.tv
            (G.generalRaoARMinusReferenceDA n σ S hS i xy.1).val
            (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy)) ≤ leftTrue i)
    (hright :
      ∀ i : Fin n, i ∉ S →
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          FDist.tv
            (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy)
            (G.generalRaoARMinusReferenceDB n σ S hS i xy.2).val) ≤ rightTrue i)
    (hbudget :
      avgOutside S (fun i =>
        (2 * (leftTrue i + rightTrue i) + η i) + leftTrue i) ≤
          24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusReferenceEstimates_density
      n σ S hval hγ hS hdense
      η
      (fun i => 2 * (leftTrue i + rightTrue i) + η i)
      leftTrue
      hη
      (fun i hi => by
        have href :=
          G.generalRaoARMinusReferenceTvError_le_endpoint_true n σ S hS i
        have hleft_i := hleft i hi
        have hright_i := hright i hi
        nlinarith)
      (fun i hi => by
        have hideal :=
          G.generalRaoARMinusIdealErrorLeft_le_endpoint_true_add_trueIdeal n σ S hS i
        have hleft_i := hleft i hi
        have htrue_i : G.generalRaoARMinusTrueIdealError n σ S hS i ≤ 0 := by
          rw [G.generalRaoARMinusTrueIdealError_eq_zero n σ S hS i]
        nlinarith)
      hbudget

/-- Bob-reference version of
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusClaim30Components_density`:
the last summand in the averaged hypothesis is `rightTrue i` instead of `leftTrue i`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightArMinusClaim30Components_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S)
    (η leftTrue rightTrue : Fin n → ℝ)
    (hη : ∀ i : Fin n, i ∉ S → 0 < η i)
    (hleft :
      ∀ i : Fin n, i ∉ S →
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          FDist.tv
            (G.generalRaoARMinusReferenceDA n σ S hS i xy.1).val
            (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy)) ≤ leftTrue i)
    (hright :
      ∀ i : Fin n, i ∉ S →
        (∑ xy, (((G.conditionedQuestionsOnWins n σ S hS).map fun q => q i).p xy : ℝ) *
          FDist.tv
            (G.generalRaoARMinusTrueReferenceLaw n σ S hS i xy)
            (G.generalRaoARMinusReferenceDB n σ S hS i xy.2).val) ≤ rightTrue i)
    (hbudget :
      avgOutside S (fun i =>
        (2 * (leftTrue i + rightTrue i) + η i) + rightTrue i) ≤
          24 * γ) :
    avgOutside S
      (fun i => G.conditionedCoordinateWinProb n σ S hS i)
      ≤ 1 - ε + 25 * γ := by
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightArMinusReferenceEstimates_density
      n σ S hval hγ hS hdense
      η
      (fun i => 2 * (leftTrue i + rightTrue i) + η i)
      rightTrue
      hη
      (fun i hi => by
        have href :=
          G.generalRaoARMinusReferenceTvError_le_endpoint_true n σ S hS i
        have hleft_i := hleft i hi
        have hright_i := hright i hi
        nlinarith)
      (fun i hi => by
        have hideal :=
          G.generalRaoARMinusIdealErrorRight_le_endpoint_true_add_trueIdeal n σ S hS i
        have hright_i := hright i hi
        have htrue_i : G.generalRaoARMinusTrueIdealError n σ S hS i ≤ 0 := by
          rw [G.generalRaoARMinusTrueIdealError_eq_zero n σ S hS i]
        nlinarith)
      hbudget

end

end

end Games.Rao
