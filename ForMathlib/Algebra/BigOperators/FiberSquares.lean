import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.Card

/-!
# Squared norms of sums along finite fibers

Cauchy–Schwarz bounds the squared norm of each fiber sum by its
cardinality times the energy on that fiber. The summed form retains
the separate fiber sizes and only uses input points with selected outputs.
-/

namespace ForMathlib

variable {X Y E : Type*} [Fintype X] [DecidableEq Y] [SeminormedAddCommGroup E]

/-- Sum the fiberwise Cauchy–Schwarz inequalities with nonnegative output
weights. The weight and size of each fiber transfer to its input points. -/
theorem sum_mul_norm_fiber_sum_sq_le (g : X → Y) (f : X → E) (s : Finset Y)
    (a : Y → ℝ) (ha : ∀ y ∈ s, 0 ≤ a y) :
    (∑ y ∈ s, a y * ‖∑ x, if g x = y then f x else 0‖ ^ 2) ≤
      ∑ x, if g x ∈ s then
        (a (g x) * (Fintype.card {z : X // g z = g x} : ℝ)) * ‖f x‖ ^ 2 else 0 := by
  have h (y : Y) :
      ‖∑ x, if g x = y then f x else 0‖ ^ 2 ≤
        (Fintype.card {x : X // g x = y} : ℝ) *
          ∑ x, if g x = y then ‖f x‖ ^ 2 else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter, Fintype.card_subtype]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      sq_sum_le_card_mul_sum_sq
  calc
    _ ≤ ∑ y ∈ s, a y * (Fintype.card {x : X // g x = y} : ℝ) *
        ∑ x, if g x = y then ‖f x‖ ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro y hy
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h y) (ha y hy)
    _ = _ := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp

/-- A common bound on the sizes of the selected fibers controls the
total squared norm of their sums. -/
theorem sum_norm_fiber_sum_sq_le_of_card_le (g : X → Y) (f : X → E) (s : Finset Y)
    (N : ℕ) (hN : ∀ y ∈ s, Fintype.card {x : X // g x = y} ≤ N) :
    (∑ y ∈ s, ‖∑ x, if g x = y then f x else 0‖ ^ 2) ≤
      (N : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  calc
    _ ≤ ∑ x, if g x ∈ s then
        (Fintype.card {z : X // g z = g x} : ℝ) * ‖f x‖ ^ 2 else 0 := by
      simpa only [one_mul] using sum_mul_norm_fiber_sum_sq_le g f s (fun _ => 1)
        (fun _ _ => zero_le_one)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      split_ifs with hx
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN (g x) hx) (sq_nonneg _)
      · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

end ForMathlib
