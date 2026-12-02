import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Exponential bounds with finite products and scale factors
-/

namespace ForMathlib

open scoped BigOperators

/-- A positive scale factor on an exponential is an additive shift in
its exponent. -/
theorem exp_le_mul_exp_iff {a b c : ℝ} (hc : 0 < c) :
    Real.exp a ≤ c * Real.exp b ↔ a ≤ Real.log c + b := by
  calc
    Real.exp a ≤ c * Real.exp b ↔ Real.exp a ≤ Real.exp (Real.log c + b) := by
      rw [Real.exp_add, Real.exp_log hc]
    _ ↔ a ≤ Real.log c + b := Real.exp_le_exp

/-- Multiplying finite exponential upper bounds adds their exponents. -/
theorem nat_prod_cast_le_exp_sum_of_bounds
    {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f : ι → ℕ} {E : ι → ℝ}
    (h : ∀ i ∈ s, ((f i : ℕ) : ℝ) ≤ Real.exp (E i)) :
    (((∏ i ∈ s, f i : ℕ) : ℝ)) ≤ Real.exp (∑ i ∈ s, E i) := by
  rw [Nat.cast_prod, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) h

end ForMathlib
