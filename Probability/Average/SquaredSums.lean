import Probability.Average.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Second moments of finite sums

Cauchy–Schwarz and orthogonality for the uniform second moment.
-/

open Finset
open scoped BigOperators

namespace Probability

noncomputable section

/-- The uniform mean of the squared values. -/
def meanSquare {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  avg fun x => f x ^ 2

theorem meanSquare_nonneg {α : Type*} [Fintype α] (f : α → ℝ) : 0 ≤ meanSquare f := by
  unfold meanSquare avg
  exact div_nonneg (sum_nonneg fun x _ => sq_nonneg (f x)) (Nat.cast_nonneg _)

theorem meanSquare_sum_le {α ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    meanSquare (fun x => ∑ i ∈ s, f i x) ≤
      (s.card : ℝ) * ∑ i ∈ s, meanSquare (f i) := by
  classical
  unfold meanSquare avg
  have h := sum_le_sum (s := (univ : Finset α)) fun x _ =>
    sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => f i x)
  rw [← mul_sum, sum_comm (s := (univ : Finset α))] at h
  simp_rw [div_eq_mul_inv, ← sum_mul, ← mul_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem meanSquare_sub_le {α : Type*} [Fintype α] (f g : α → ℝ) :
    meanSquare (fun x => f x - g x) ≤ 2 * (meanSquare f + meanSquare g) := by
  classical
  unfold meanSquare avg
  have h := sum_le_sum (s := (univ : Finset α)) fun x _ =>
    show (f x - g x) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2) by nlinarith [sq_nonneg (f x + g x)]
  rw [← mul_sum, sum_add_distrib] at h
  rw [← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

theorem meanSquare_add_of_orthogonal {α : Type*} [Fintype α] (f g : α → ℝ)
    (h : ∑ x, f x * g x = 0) :
    meanSquare (fun x => f x + g x) = meanSquare f + meanSquare g := by
  classical
  unfold meanSquare avg
  have hpoint (x : α) : (f x + g x) ^ 2 = f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by ring
  simp_rw [hpoint]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, h, mul_zero, add_zero, add_div]

theorem meanSquare_add_le {α : Type*} [Fintype α] (f g : α → ℝ) :
    meanSquare (fun x => f x + g x) ≤ 2 * (meanSquare f + meanSquare g) := by
  simpa [meanSquare, sub_neg_eq_add] using meanSquare_sub_le f (fun x => -g x)

end

end Probability
