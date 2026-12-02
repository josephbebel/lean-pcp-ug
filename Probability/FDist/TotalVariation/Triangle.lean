import Probability.FDist.TotalVariation.Basic

/-!
# Triangle inequality for total variation

The total-variation distance between finite distributions satisfies the triangle inequality.
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α]

/-- Total variation satisfies the triangle inequality. -/
theorem tv_triangle (μ ν ρ : FDist α) :
    tv μ ρ ≤ tv μ ν + tv ν ρ := by
  have hpoint :
      ∀ a : α,
        |(μ.p a : ℝ) - (ρ.p a : ℝ)|
          ≤ |(μ.p a : ℝ) - (ν.p a : ℝ)| +
            |(ν.p a : ℝ) - (ρ.p a : ℝ)| := by
    intro a
    have hdecomp :
        ((μ.p a : ℝ) - (ρ.p a : ℝ)) =
          ((μ.p a : ℝ) - (ν.p a : ℝ)) +
            ((ν.p a : ℝ) - (ρ.p a : ℝ)) := by
      ring
    rw [hdecomp]
    exact abs_add_le _ _
  have hsum :
      (∑ a, |(μ.p a : ℝ) - (ρ.p a : ℝ)|)
        ≤
      ∑ a,
        (|(μ.p a : ℝ) - (ν.p a : ℝ)| +
          |(ν.p a : ℝ) - (ρ.p a : ℝ)|) := by
    exact Finset.sum_le_sum (by
      intro a _ha
      exact hpoint a)
  unfold tv
  calc
    (1 / 2 : ℝ) * ∑ a, |(μ.p a : ℝ) - (ρ.p a : ℝ)|
        ≤
      (1 / 2 : ℝ) *
        ∑ a,
          (|(μ.p a : ℝ) - (ν.p a : ℝ)| +
            |(ν.p a : ℝ) - (ρ.p a : ℝ)|) := by
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ =
      (1 / 2 : ℝ) * ∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)| +
        (1 / 2 : ℝ) * ∑ a, |(ν.p a : ℝ) - (ρ.p a : ℝ)| := by
        rw [Finset.sum_add_distrib]
        ring

end FDist

end

end Probability
