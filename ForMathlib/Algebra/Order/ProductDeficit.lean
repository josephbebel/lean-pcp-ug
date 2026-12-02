import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite product bound from a sum of deficits

The product of factors in `[0, 1]` is bounded below by one minus the
sum of their deficits.
-/

namespace ForMathlib

/-- A finite product bound for factors of the form `1 - x i`. -/
theorem one_sub_sum_le_prod {α : Type*} (s : Finset α) (x : α → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self _ _)
      have ha1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self _ _)
      have hs0 : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi =>
        hx0 i (Finset.mem_insert_of_mem hi)
      have hi := ih (fun i hi => hx0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hx1 i (Finset.mem_insert_of_mem hi))
      have hmul := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr ha1)
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      calc
        1 - (x a + ∑ i ∈ s, x i) ≤ (1 - x a) * (1 - ∑ i ∈ s, x i) := by
          nlinarith [mul_nonneg ha0 hs0]
        _ ≤ (1 - x a) * ∏ i ∈ s, (1 - x i) := hmul

end ForMathlib
