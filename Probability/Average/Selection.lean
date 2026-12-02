import Probability.Average.Fubini

/-!
# Selection from finite averages

On a nonempty finite uniform sample space, some sample has cost at most any upper bound
on the average cost. Applying this to a sum selects one sample under a combined budget.
-/

namespace Probability

/-- Some sample has cost at most an upper bound on its average. -/
theorem exists_le_of_avg_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {A : ℝ} (hf : avg f ≤ A) : ∃ ω, f ω ≤ A := by
  by_contra h
  push Not at h
  have hneg := avg_lt_of_forall_lt (fun ω => (-1 : ℝ) * f ω) (-A) (fun ω => by
    simpa only [neg_one_mul, neg_lt_neg_iff] using h ω)
  rw [avg_mul_left, neg_one_mul, neg_lt_neg_iff] at hneg
  exact (not_lt_of_ge hf) hneg

/-- Averaged bounds on two costs give a combined bound at a common sample. -/
theorem exists_common_good_of_avg_bounds {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f g : Ω → ℝ) {A B : ℝ} (hf : avg f ≤ A) (hg : avg g ≤ B) :
    ∃ ω, f ω + g ω ≤ A + B := by
  apply exists_le_of_avg_le (fun ω => f ω + g ω)
  rw [avg_add]
  exact add_le_add hf hg

end Probability
