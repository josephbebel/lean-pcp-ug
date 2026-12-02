import Probability.Average.Basic
import Mathlib.Basic.Real.Basic
import Slice.Profile.VarianceFormula

/-!
# A vector inequality on the unit cube

For `a ∈ [0,1]^n`, `∑_{p<q} (a_p - a_q)² ≤ n · ∑_i (1 - a_i)`
(`pairwise_diff_sq_le_n_sum_one_minus`). Applied to the profile of a `[0,1]`-valued function, it
bounds the profile variance by the total deficit of the conditional expectations from `1`.
-/

open Finset

namespace Slice

open BigOperators Real Slice

variable {n m : ℕ}

/-! ## Vector Inequality for [0,1]^n -/

/--
For x ∈ [0,1], we have x² ≤ x.
-/
lemma sq_le_self_of_mem_unit_interval {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ^ 2 ≤ x := by
  have h : x ^ 2 - x = x * (x - 1) := by ring
  have h_nonpos : x * (x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
  linarith

/--
For `a ∈ [0,1]^n`, `∑_{p < q} (a_p - a_q)² ≤ n · ∑_i (1 - a_i)`: the pairwise squared
differences are bounded by the coordinatewise deficits from `1`.
-/
lemma pairwise_diff_sq_le_n_sum_one_minus
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∑ p : Fin n, ∑ q : Fin n, (if p < q then (a p - a q) ^ 2 else 0)
    ≤ n * ∑ i, (1 - a i) := by
  -- Step 1: Use sum_pairwise_diff_sq to rewrite LHS
  rw [sum_pairwise_diff_sq a]

  -- Step 2: Use a_i² ≤ a_i for a_i ∈ [0,1]
  have sq_le : ∑ i, a i ^ 2 ≤ ∑ i, a i := by
    apply Finset.sum_le_sum
    intro i _
    exact sq_le_self_of_mem_unit_interval (ha i).1 (ha i).2

  -- Step 3: Therefore n * ∑ a_i² ≤ n * ∑ a_i
  have h_prod : (n : ℝ) * ∑ i, a i ^ 2 ≤ (n : ℝ) * ∑ i, a i := by
    apply mul_le_mul_of_nonneg_left sq_le
    exact_mod_cast (Nat.zero_le n)

  -- Step 4: So LHS ≤ n * ∑ a_i - (∑ a_i)²
  calc (n : ℝ) * ∑ i, a i ^ 2 - (∑ i, a i) ^ 2
      ≤ (n : ℝ) * ∑ i, a i - (∑ i, a i) ^ 2 := by linarith
    _ ≤ (n : ℝ) * ∑ i, (1 - a i) := by
        -- Simplify RHS: n * ∑(1 - a_i) = n * (n - ∑a_i) = n² - n·∑a_i
        have rhs_expand : (n : ℝ) * ∑ i, (1 - a i) = (n : ℝ) * n - (n : ℝ) * ∑ i, a i := by
          have h_sum : ∑ i : Fin n, (1 - a i) = ∑ i : Fin n, (1 : ℝ) - ∑ i : Fin n, a i := by
            rw [← Finset.sum_sub_distrib]
          rw [h_sum]
          have h_const : ∑ i : Fin n, (1 : ℝ) = (n : ℝ) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          rw [h_const]
          ring
        rw [rhs_expand]
        -- n·∑a_i - (∑a_i)² ≤ n² - n·∑a_i is equivalent to 0 ≤ (n - ∑a_i)²
        have h_sq_nonneg : 0 ≤ ((n : ℝ) - ∑ i, a i) ^ 2 := sq_nonneg _
        linarith [h_sq_nonneg]


end Slice
