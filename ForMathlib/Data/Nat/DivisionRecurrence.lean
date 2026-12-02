import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic

/-!
# Repeated integer division

Dividing a natural-number budget at each step is exactly one division by
the product of the denominators. Positive denominators give an equivalent
multiplicative criterion for any lower bound on the remaining budget.
-/

namespace ForMathlib

open scoped BigOperators

theorem nat_sequence_eq_initial_div_prod {upper denom : ℕ → ℕ} {N U : ℕ}
    (hzero : upper 0 = U)
    (hsucc : ∀ i : ℕ, i < N → upper (i + 1) = upper i / denom i)
    {i : ℕ} (hi : i ≤ N) :
    upper i = U / (∏ j ∈ Finset.range i, denom j) := by
  induction i with
  | zero => simpa using hzero
  | succ i ih =>
      rw [hsucc i (by omega), ih (by omega), Nat.div_div_eq_div_mul, Finset.prod_range_succ]

theorem nat_sequence_le_initial_of_div_succ
    {upper denom : ℕ → ℕ} {N U : ℕ}
    (hzero : upper 0 = U)
    (hsucc : ∀ i : ℕ, i < N → upper (i + 1) = upper i / denom i) :
    ∀ i : ℕ, i ≤ N → upper i ≤ U := by
  intro i hi
  rw [nat_sequence_eq_initial_div_prod hzero hsucc hi]
  exact Nat.div_le_self _ _

theorem le_nat_sequence_iff_mul_denoms_le_initial
    {upper denom : ℕ → ℕ} {N U : ℕ}
    (hzero : upper 0 = U)
    (hsucc : ∀ i : ℕ, i < N → upper (i + 1) = upper i / denom i)
    (hdenom_pos : ∀ i : ℕ, i < N → 0 < denom i)
    {i : ℕ} (hi : i ≤ N) (M : ℕ) :
    M ≤ upper i ↔ M * (∏ j ∈ Finset.range i, denom j) ≤ U := by
  rw [nat_sequence_eq_initial_div_prod hzero hsucc hi]
  apply Nat.le_div_iff_mul_le
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Finset.prod_range_succ]
      exact Nat.mul_pos (ih (by omega)) (hdenom_pos i (by omega))

theorem nat_sequence_le_of_mul_denoms_le_initial
    {upper denom : ℕ → ℕ} {N U : ℕ}
    (hzero : upper 0 = U)
    (hsucc : ∀ i : ℕ, i < N → upper (i + 1) = upper i / denom i)
    (hdenom_pos : ∀ i : ℕ, i < N → 0 < denom i) :
    ∀ i : ℕ, i ≤ N →
      ∀ M : ℕ, M * (∏ j ∈ Finset.range i, denom j) ≤ U → M ≤ upper i := by
  intro i hi M hM
  exact (le_nat_sequence_iff_mul_denoms_le_initial hzero hsucc hdenom_pos hi M).mpr hM

end ForMathlib
