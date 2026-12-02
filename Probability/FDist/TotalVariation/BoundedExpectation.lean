import Probability.FDist.TotalVariation.Basic

/-!
# Bounded expectation changes under total variation

For finite distributions, changing the law changes the expectation of a `[0, 1]`-valued
observable by at most the `L¹` distance `2 * tv`. This bound is weaker by a factor of two than
the sharp bound `tv`, and suffices for the changes of source distribution in Rao's
parallel-repetition argument.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α]

/-- For `f` with values in `[0, 1]`, `E_μ f ≤ E_ν f + 2 * tv μ ν`. -/
theorem expect_le_expect_add_two_tv_of_unit_interval
    (μ ν : FDist α) (f : α → ℝ)
    (hf_nonneg : ∀ a, 0 ≤ f a)
    (hf_le_one : ∀ a, f a ≤ 1) :
    (∑ a, (μ.p a : ℝ) * f a) ≤
      (∑ a, (ν.p a : ℝ) * f a) + 2 * FDist.tv μ ν := by
  classical
  let d : α → ℝ := fun a => (μ.p a : ℝ) - (ν.p a : ℝ)
  have hdiff :
      (∑ a, (μ.p a : ℝ) * f a) =
        (∑ a, (ν.p a : ℝ) * f a) + ∑ a, d a * f a := by
    calc
      (∑ a, (μ.p a : ℝ) * f a)
          = ∑ a, ((ν.p a : ℝ) * f a + d a * f a) := by
            refine Finset.sum_congr rfl ?_
            intro a _ha
            dsimp [d]
            ring
      _ = (∑ a, (ν.p a : ℝ) * f a) + ∑ a, d a * f a := by
            rw [Finset.sum_add_distrib]
  have hterm : ∀ a, d a * f a ≤ |d a| := by
    intro a
    calc
      d a * f a ≤ |d a * f a| := le_abs_self _
      _ = |d a| * f a := by
            rw [abs_mul, abs_of_nonneg (hf_nonneg a)]
      _ ≤ |d a| * 1 := by
            exact mul_le_mul_of_nonneg_left (hf_le_one a) (abs_nonneg _)
      _ = |d a| := by
            ring
  have hsum : (∑ a, d a * f a) ≤ ∑ a, |d a| := by
    exact Finset.sum_le_sum (by
      intro a _ha
      exact hterm a)
  calc
    (∑ a, (μ.p a : ℝ) * f a)
        = (∑ a, (ν.p a : ℝ) * f a) + ∑ a, d a * f a := hdiff
    _ ≤ (∑ a, (ν.p a : ℝ) * f a) + ∑ a, |d a| := by
          exact add_le_add le_rfl hsum
    _ = (∑ a, (ν.p a : ℝ) * f a) + 2 * FDist.tv μ ν := by
          unfold FDist.tv
          dsimp [d]
          ring

end FDist

end

end Probability
