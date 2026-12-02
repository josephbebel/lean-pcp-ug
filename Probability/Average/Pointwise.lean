import Probability.Average.Lemmas

/-!
# Pointwise bounds from finite uniform averages

This file proves that one value of a nonnegative function on a finite type is at most `|α|`
times its uniform average.
-/

noncomputable section

namespace Probability

/-- One value of a nonnegative function is at most the cardinality times its
uniform average. -/
theorem value_le_card_mul_avg_of_nonneg
    {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (f : alpha → ℝ) (hf : ∀ a, 0 ≤ f a) (a : alpha) :
    f a ≤ (Fintype.card alpha : ℝ) * avg f := by
  classical
  have hsum : f a ≤ ∑ b : alpha, f b := by
    exact Finset.single_le_sum (fun b _hb ↦ hf b) (Finset.mem_univ a)
  have hcard : (Fintype.card alpha : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card alpha ≠ 0)
  apply hsum.trans_eq
  unfold avg
  field_simp

end Probability
