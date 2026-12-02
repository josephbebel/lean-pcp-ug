import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Absolute deviation from a convex combination

The triangle inequality `|a - ∑ w_k b_k| ≤ ∑ w_k |a - b_k|` for nonnegative weights summing to `1`.
-/

namespace ForMathlib
/-- Triangle inequality for a convex combination:
`|a - ∑ w_k b_k| ≤ ∑ w_k |a - b_k|` when the weights are nonnegative and sum to 1. -/
lemma abs_sub_sum_mul_le_sum_mul_abs_sub
    {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℝ) (b : α → ℝ) (a : ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hsum : Finset.sum s w = 1) :
    |a - Finset.sum s (fun x => w x * b x)| ≤
      Finset.sum s (fun x => w x * |a - b x|) := by
  -- Rewrite as a single sum of `w x * (a - b x)` and use `abs_sum_le_sum_abs`.
  have hrew :
      a - Finset.sum s (fun x => w x * b x) =
        Finset.sum s (fun x => w x * (a - b x)) := by
    calc
      a - Finset.sum s (fun x => w x * b x)
          = (Finset.sum s w) * a - Finset.sum s (fun x => w x * b x) := by
              simp only [hsum, one_mul]
      _ = Finset.sum s (fun x => w x * a) - Finset.sum s (fun x => w x * b x) := by
              -- `(∑ w) * a = ∑ (w*a)`
              simp only [mul_comm, Finset.mul_sum]
      _ = Finset.sum s (fun x => (w x * a - w x * b x)) := by
              simp only [Finset.sum_sub_distrib]
      _ = Finset.sum s (fun x => w x * (a - b x)) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              ring
  rw [hrew]
  calc
    |Finset.sum s (fun x => w x * (a - b x))|
        ≤ Finset.sum s (fun x => |w x * (a - b x)|) := by
              simpa using (Finset.abs_sum_le_sum_abs (s := s)
                (f := fun x => w x * (a - b x)))
      _ = Finset.sum s (fun x => w x * |a - b x|) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          simp only [abs_mul, abs_of_nonneg (hw_nonneg x)]
end ForMathlib
