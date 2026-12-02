import Probability.Average.Basic

/-!
# Algebra of finite uniform averages

Linearity, monotonicity, reindexing and Fubini-type lemmas for the finite uniform average
`Probability.avg`.
-/

noncomputable section

open scoped BigOperators

namespace Probability

/-- Uniform averages are invariant under a finite equivalence of index types. -/
theorem avg_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  classical
  unfold avg
  rw [e.sum_comp, Fintype.card_congr e]

/-- Average of a constant over a nonempty finite type. -/
lemma avg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    avg (fun _ : α => c) = c := by
  classical
  unfold avg
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp [hcard]

/-- Average is additive. -/
lemma avg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    avg (fun x : α => f x + g x) = avg f + avg g := by
  classical
  unfold avg
  rw [Finset.sum_add_distrib]
  ring

/-- Pull a left scalar through an average. -/
lemma avg_mul_left {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    avg (fun x : α => c * f x) = c * avg f := by
  classical
  unfold avg
  rw [← Finset.mul_sum]
  ring

/-- Average is compatible with subtraction. -/
lemma avg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    avg (fun x : α => f x - g x) = avg f - avg g := by
  classical
  unfold avg
  rw [Finset.sum_sub_distrib]
  ring

/-- Average is monotone with respect to pointwise inequalities. -/
lemma avg_le_avg {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ a, f a ≤ g a) :
    avg f ≤ avg g := by
  classical
  unfold avg
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun a _ha => hfg a)) (by positivity)

/-- A nonnegative function has zero uniform average exactly when it vanishes pointwise. -/
theorem avg_eq_zero_iff_of_nonneg {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    avg f = 0 ↔ ∀ a, f a = 0 := by
  classical
  constructor
  · intro havg
    have hcard : (Fintype.card α : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
    have hsum : ∑ a, f a = 0 := by
      unfold avg at havg
      exact (div_eq_zero_iff).mp havg |>.resolve_right hcard
    intro a
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hf a).mp hsum a (Finset.mem_univ a)
  · intro hzero
    simp [avg, hzero]

/-- Uniform averages commute with adding a constant on a nonempty finite type. -/
lemma avg_const_add {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) (f : α → ℝ) :
    avg (fun a : α => c + f a) = c + avg f := by
  rw [avg_add, avg_const]

/-- Finite sums commute with a finite average. -/
lemma avg_sum_comm {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    avg (fun a : α => ∑ b : β, f a b) =
      ∑ b : β, avg (fun a : α => f a b) := by
  classical
  unfold avg
  rw [Finset.sum_comm]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [div_eq_mul_inv]

/-- Iterated finite averages commute over nonempty finite types. -/
lemma avg_avg_comm
    {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → β → ℝ) :
    avg (fun a : α => avg (fun b : β => f a b)) =
      avg (fun b : β => avg (fun a : α => f a b)) := by
  classical
  unfold avg
  have hα : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
  field_simp [hα, hβ]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  field_simp [hα, hβ]
  rw [Finset.sum_comm]

/-- Repeating a finite average over a nonempty second coordinate does not change it. -/
lemma avg_product_right_const {α β : Type*} [Fintype α] [Fintype β] [Nonempty β]
    (f : α → ℝ) :
    avg (fun ab : α × β => f ab.1) = avg f := by
  classical
  unfold avg
  rw [Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
  field_simp [hβ]
  rw [Finset.mul_sum]

/-- Average over a product as the average of fiber sums divided by the second cardinality. -/
lemma avg_product_right_eq_avg_sum_div {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (f : α → β → ℝ) :
    avg (fun ab : α × β => f ab.1 ab.2) =
      avg (fun a : α => ∑ b : β, f a b) / (Fintype.card β : ℝ) := by
  classical
  unfold avg
  rw [Fintype.card_prod]
  rw [Fintype.sum_prod_type]
  have hα : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
  field_simp [hα, hβ]
  rw [Nat.cast_mul]
  ring

/-- Absolute value of an average is bounded by the average absolute value. -/
lemma abs_avg_le_avg_abs {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    |avg f| ≤ avg (fun x => |f x|) := by
  classical
  unfold avg
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by
    exact Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_nonneg (le_of_lt hcard_pos)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (le_of_lt hcard_pos)

end Probability
