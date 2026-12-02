import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Basic

/-!
# Counting products of incidences

The dot product of the incidence counts of two indexed families of finite
sets is the sum of the cardinalities of their pairwise intersections.
-/

open scoped BigOperators

namespace Finset

theorem sum_filter_card_mul_filter_card_eq_sum_inter_card
    {α ι κ : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (t : Finset κ) (A : ι → Finset α) (B : κ → Finset α) :
    (∑ a : α, (s.filter (fun i => a ∈ A i)).card * (t.filter (fun j => a ∈ B j)).card) =
      ∑ i ∈ s, ∑ j ∈ t, (A i ∩ B j).card := by
  calc
    _ = ∑ a : α, ∑ i ∈ s, ∑ j ∈ t, (if a ∈ A i ∧ a ∈ B j then 1 else 0 : ℕ) := by
      refine sum_congr rfl fun a _ => ?_
      have hs := sum_boole (R := ℕ) (fun i => a ∈ A i) s
      have ht := sum_boole (R := ℕ) (fun j => a ∈ B j) t
      simp only [Nat.cast_id] at hs ht
      rw [← hs, ← ht, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hi : a ∈ A i <;> by_cases hj : a ∈ B j <;> simp [hi, hj]
    _ = ∑ i ∈ s, ∑ j ∈ t, ∑ a : α, (if a ∈ A i ∧ a ∈ B j then 1 else 0 : ℕ) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      have h : univ.filter (fun a => a ∈ A i ∧ a ∈ B j) = A i ∩ B j := by
        ext a
        simp
      simpa only [Nat.cast_id, h] using sum_boole (R := ℕ) (fun a => a ∈ A i ∧ a ∈ B j) univ

end Finset
