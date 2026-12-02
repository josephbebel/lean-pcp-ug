import Probability.FDist.Basic

/-!
# Uniform finite distributions

This file provides the finite uniform distribution and the elementary real-valued probability
formula needed to compare `FDist` probabilities with uniform finite averages.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

/-- Uniform distribution on a nonempty finite type. -/
def uniform (α : Type*) [Fintype α] [Nonempty α] : FDist α := by
  classical
  refine
    { p := fun _ => (Fintype.card α : NNReal)⁻¹
      mass_one := ?_ }
  have hcard : (Fintype.card α : NNReal) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := α))
  rw [Finset.sum_const]
  rw [Finset.card_univ]
  rw [nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

@[simp]
theorem uniform_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    (uniform α).p a = (Fintype.card α : NNReal)⁻¹ := rfl

/-- Probability under the finite uniform distribution is the uniform average of the indicator. -/
theorem uniform_prob_eq_average_indicator
    (α : Type*) [Fintype α] [Nonempty α]
    (E : α → Prop) [DecidablePred E] :
    (uniform α).prob E =
      (∑ a : α, if E a then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
  classical
  unfold prob probNNReal uniform
  rw [NNReal.coe_sum]
  calc
    (∑ a : α, ↑(if E a then (Fintype.card α : NNReal)⁻¹ else 0))
        = ∑ a : α, (if E a then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          by_cases h : E a <;> simp [h]
    _ = (∑ a : α, if E a then (1 : ℝ) else 0) / (Fintype.card α : ℝ) := by
          rw [Finset.sum_div]

end FDist

end

end Probability
