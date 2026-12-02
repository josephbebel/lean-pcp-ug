import Boolean.Polynomial.Basic

/-!
# Evaluation lemmas for multilinear polynomials

This module provides lemmas about evaluating multilinear polynomials, including:
* `prod_update_of_not_mem` - Product over a set is unchanged when updating outside the set
* `prod_update_of_mem` - Product over a set factors when updating inside the set
* `Boolean.MultilinearPoly.discrete_deriv` - The discrete derivative in one coordinate
* `Boolean.MultilinearPoly.eval_update` - The multilinearity property under evaluation

These are the core lemmas that establish multilinearity of `Boolean.MultilinearPoly.eval`.
-/

namespace Boolean
noncomputable section

open scoped BigOperators
open Finset

/-! ### Generic Finset.prod lemmas for Function.update -/

/-- Product over a set with one element updated: if i ∉ S, update doesn't affect the product. -/
lemma prod_update_of_not_mem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (hi : i ∉ S) : ∏ j ∈ S, Function.update x i t j = ∏ j ∈ S, x j := by
  apply Finset.prod_congr rfl
  intro j hj
  exact Function.update_of_ne (ne_of_mem_of_not_mem hj hi) t x

/-- Product over a set with one element updated: if i ∈ S, factor out t. -/
lemma prod_update_of_mem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (hi : i ∈ S) : ∏ j ∈ S, Function.update x i t j = t * ∏ j ∈ S.erase i, x j := by
  conv_lhs => rw [← Finset.insert_erase hi]
  rw [Finset.prod_insert (Finset.notMem_erase i S)]
  rw [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact Function.update_of_ne (Finset.ne_of_mem_erase hj) t x

/-! ### Multilinear polynomial evaluation lemmas -/

namespace MultilinearPoly

/-- The discrete derivative of a multilinear polynomial in coordinate `i`.

For F(x) = ∑_S c_S ∏_{j∈S} x_j, we have:
  F(update x i 1) - F(update x i 0) = ∑_{S ∋ i} c_S ∏_{j ∈ S\{i}} x_j -/
theorem discrete_deriv {n : ℕ} (p : MultilinearPoly n) (x : Fin n → ℝ) (i : Fin n) :
    p.eval (Function.update x i 1) - p.eval (Function.update x i 0) =
    ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), p.coeff S * ∏ j ∈ S.erase i, x j := by
  unfold MultilinearPoly.eval
  rw [← Finset.sum_sub_distrib]
  have h_term : ∀ S : Finset (Fin n),
      p.coeff S * ∏ j ∈ S, Function.update x i 1 j -
      p.coeff S * ∏ j ∈ S, Function.update x i 0 j =
      if i ∈ S then p.coeff S * ∏ j ∈ S.erase i, x j else 0 := by
    intro S
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      rw [Boolean.prod_update_of_mem S x i 1 hi, Boolean.prod_update_of_mem S x i 0 hi]
      ring
    · simp only [hi, ↓reduceIte]
      rw [prod_update_of_not_mem S x i 1 hi, prod_update_of_not_mem S x i 0 hi]
      ring
  simp_rw [h_term]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Multilinear polynomials satisfy the multilinearity property under evaluation.

For F(x) = ∑_S c_S ∏_{i∈S} x_i, we have:
  F(update x i t) = (1-t) · F(update x i 0) + t · F(update x i 1)

This is the defining property of multilinear functions. -/
theorem eval_update {n : ℕ} (p : MultilinearPoly n) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    p.eval (Function.update x i t) =
    (1 - t) * p.eval (Function.update x i 0) + t * p.eval (Function.update x i 1) := by
  unfold MultilinearPoly.eval
  -- Split the sum based on whether i ∈ S
  have h_split : ∀ S : Finset (Fin n),
      p.coeff S * ∏ j ∈ S, Function.update x i t j =
      (1 - t) * (p.coeff S * ∏ j ∈ S, Function.update x i 0 j) +
      t * (p.coeff S * ∏ j ∈ S, Function.update x i 1 j) := by
    intro S
    by_cases hi : i ∈ S
    · -- Case i ∈ S: product becomes t * (product over S \ {i})
      rw [Boolean.prod_update_of_mem S x i t hi]
      rw [Boolean.prod_update_of_mem S x i 0 hi]
      rw [Boolean.prod_update_of_mem S x i 1 hi]
      ring
    · -- Case i ∉ S: product is unchanged
      rw [prod_update_of_not_mem S x i t hi]
      rw [prod_update_of_not_mem S x i 0 hi]
      rw [prod_update_of_not_mem S x i 1 hi]
      ring
  simp_rw [h_split, Finset.sum_add_distrib, ← Finset.mul_sum]

end MultilinearPoly

end
end Boolean
