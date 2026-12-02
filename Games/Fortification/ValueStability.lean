import Games.Fortification.EdgeRectangle

/-!
# The value of a game is Lipschitz in the verifier's law

Theorem 1.6 of Bhangale–Saptharishi–Varma–Venkat (BSVV), *On fortification of projection
games* (fortifiers imply robustness), is assembled from two halves: an analytic half
(`Games.Fortification.NearUniform`), which says that the law of `G`-constraints checked inside a
large rectangle of a fortified game is close to the original law; and this half, which says
that closeness of laws transfers to closeness of values.

Concretely: if two hidden-edge games differ only in the verifier's edge law, their values differ
by at most the `ℓ¹` distance between the two laws (`EGame.value_le_value_add_l1Dist`, and
`Game.value_le_value_add_l1Dist` for question-pair games).  The sharp constant is the total
variation distance, i.e. half the `ℓ¹` distance; the factor of two is irrelevant in an `O(ε)`
statement.
-/

namespace Games.Fortification

open Games.Fortification
open scoped BigOperators
open Probability

noncomputable section

variable {Ω W Z X Y A B : Type*}
variable [Fintype Ω] [Fintype W] [Fintype Z] [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- An event's probability, written as a real sum of point masses. -/
theorem _root_.Probability.FDist.prob_eq_sum {α : Type*} [Fintype α]
    (μ : FDist α) (Ev : α → Prop) [DecidablePred Ev] :
    μ.prob Ev = ∑ a, if Ev a then (μ.p a : ℝ) else 0 := by
  classical
  unfold FDist.prob FDist.probNNReal
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : Ev a <;> simp [h]

/-- The `ℓ¹` distance between two laws on the same edge space. -/
def l1Dist (q₁ q₂ : FDist Ω) : ℝ := ∑ ω, |(q₁.p ω : ℝ) - (q₂.p ω : ℝ)|

theorem l1Dist_nonneg (q₁ q₂ : FDist Ω) : 0 ≤ l1Dist q₁ q₂ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem l1Dist_comm (q₁ q₂ : FDist Ω) : l1Dist q₁ q₂ = l1Dist q₂ q₁ :=
  Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- Probabilities of a fixed event under two laws differ by at most their `ℓ¹` distance. -/
theorem prob_le_prob_add_l1Dist (q₁ q₂ : FDist Ω) (Ev : Ω → Prop) [DecidablePred Ev] :
    q₁.prob Ev ≤ q₂.prob Ev + l1Dist q₁ q₂ := by
  classical
  rw [FDist.prob_eq_sum, FDist.prob_eq_sum, l1Dist, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  have habs : (q₁.p ω : ℝ) - (q₂.p ω : ℝ) ≤ |(q₁.p ω : ℝ) - (q₂.p ω : ℝ)| :=
    le_abs_self _
  have hnn : (0 : ℝ) ≤ |(q₁.p ω : ℝ) - (q₂.p ω : ℝ)| := abs_nonneg _
  by_cases h : Ev ω
  · simp only [h, ite_true]; linarith
  · simp only [h, ite_false]; linarith

/-- **The value is `ℓ¹`-Lipschitz in the verifier's law.**

Two hidden-edge games with the same views and the same constraint, but different edge laws, have
values within the `ℓ¹` distance of the two laws. -/
theorem EGame.value_le_value_add_l1Dist [Nonempty A] [Nonempty B]
    (q₁ q₂ : FDist Ω) (left : Ω → W) (right : Ω → Z) (accept : Ω → A → B → Prop) :
    (EGame.mk q₁ left right accept).value ≤
      (EGame.mk q₂ left right accept).value + l1Dist q₁ q₂ := by
  classical
  refine EGame.value_le_of_forall_strategy _ ?_
  intro σ
  have hcalc : (EGame.mk q₁ left right accept).winProb σ ≤
      (EGame.mk q₂ left right accept).winProb σ + l1Dist q₁ q₂ := by
    unfold EGame.winProb
    exact prob_le_prob_add_l1Dist q₁ q₂ _
  have hval := EGame.strategyValue_le_value (EGame.mk q₂ left right accept) σ
  linarith

/-- The same statement for question-pair games. -/
theorem Game.value_le_value_add_l1Dist [Nonempty A] [Nonempty B]
    (q₁ q₂ : FDist (X × Y)) (accept : X → Y → A → B → Prop) :
    (Game.mk q₁ accept).value ≤ (Game.mk q₂ accept).value + l1Dist q₁ q₂ := by
  classical
  refine Game.value_le_of_forall_strategy _ ?_
  intro σ
  have hcalc : (Game.mk q₁ accept).winProb σ ≤
      (Game.mk q₂ accept).winProb σ + l1Dist q₁ q₂ := by
    unfold Game.winProb
    exact prob_le_prob_add_l1Dist q₁ q₂ _
  have hval := Game.strategyValue_le_value (Game.mk q₂ accept) σ
  linarith

end

end Games.Fortification
