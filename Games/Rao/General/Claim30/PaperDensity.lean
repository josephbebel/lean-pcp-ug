import Games.Rao.General.Claim30.Budget
import Games.Rao.General.Paper.Density

/-!
# General-game Claim 30 components with Rao's displayed density

This file restates the theorems of `Games.Rao.General.Claim30.Budget` (Lemma 15 for general games
from the Claim 30 components, in the argument of Anup Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*) with the density hypothesis displayed in the paper: the winning
probability on `S` is at least `2^(-γ² (n - k) + k c)`, where `k = |S|` and the answer alphabet
`A` has size at most `2^c`. Since `k c ≥ 0`, this implies the Claim 29 density
`2^(-γ² (n - k))` used there.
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
variable [Nonempty A]

/-- The Alice-reference theorem
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusClaim30Components_density`
with Rao's displayed density `2^(-γ² (n - |S|) + c |S|)` and `AnswerAlphabetBound A c`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusClaim30Components_paperDensity
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ c : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hA : AnswerAlphabetBound A c)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ) + c * (S.card : ℝ)) ≤
        G.rawWinsOnProb n σ S)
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
  have hsupport_nonneg : 0 ≤ c * (S.card : ℝ) := by
    exact mul_nonneg (answerAlphabetBound_nonneg hA) (Nat.cast_nonneg _)
  have hdense_claim29 :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S :=
    pow2_claim29_density_le_of_smallSupport_density S hsupport_nonneg hdense
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_arMinusClaim30Components_density
      n σ S hval hγ hS hdense_claim29 η leftTrue rightTrue hη hleft hright hbudget

/-- The Bob-reference theorem
`avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightArMinusClaim30Components_density`
with Rao's displayed density `2^(-γ² (n - |S|) + c |S|)` and `AnswerAlphabetBound A c`. -/
theorem _root_.Games.Game.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightArMinusClaim30Components_paperDensity
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    {ε γ c : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 ≤ γ)
    (hA : AnswerAlphabetBound A c)
    (hS : G.rawWinsOnProbNNReal n σ S ≠ 0)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ) + c * (S.card : ℝ)) ≤
        G.rawWinsOnProb n σ S)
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
  have hsupport_nonneg : 0 ≤ c * (S.card : ℝ) := by
    exact mul_nonneg (answerAlphabetBound_nonneg hA) (Nat.cast_nonneg _)
  have hdense_claim29 :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S :=
    pow2_claim29_density_le_of_smallSupport_density S hsupport_nonneg hdense
  exact
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_rightArMinusClaim30Components_density
      n σ S hval hγ hS hdense_claim29 η leftTrue rightTrue hη hleft hright hbudget

end

end

end Games.Rao
