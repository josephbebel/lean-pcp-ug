import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Matrix.Basic

/-!
# Matrix extensionality with prescribed marginal sums

The entries outside a distinguished row and column, together with the
row and column sums, determine a finite matrix.
-/

open scoped BigOperators

/-- Recover a single omitted term from the sum of all terms. -/
theorem Finset.eq_of_sum_eq_of_eq_off {α R : Type*} [AddCancelCommMonoid R]
    {s : Finset α} {x : α} (hx : x ∈ s) {a b : α → R}
    (hsum : ∑ y ∈ s, a y = ∑ y ∈ s, b y)
    (h : ∀ y ∈ s, y ≠ x → a y = b y) : a x = b x := by
  classical
  have hrest : ∑ y ∈ s.erase x, a y = ∑ y ∈ s.erase x, b y :=
    Finset.sum_congr rfl fun y hy => h y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
  rw [← Finset.sum_erase_add s a hx, ← Finset.sum_erase_add s b hx, hrest] at hsum
  exact add_left_cancel hsum

namespace Matrix

/-- Delete a distinguished row and column. The remaining entries and both sets of
marginal sums uniquely determine the matrix. -/
theorem eq_of_eq_off_row_col_of_sum_eq {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [AddCancelCommMonoid R] {A B : Matrix ι κ R} (i₀ : ι) (j₀ : κ)
    (hrow : ∀ i, ∑ j, A i j = ∑ j, B i j) (hcol : ∀ j, ∑ i, A i j = ∑ i, B i j)
    (hoff : ∀ i j, i ≠ i₀ → j ≠ j₀ → A i j = B i j) : A = B := by
  classical
  have hrows (i : ι) (hi : i ≠ i₀) (j : κ) : A i j = B i j := by
    by_cases hj : j = j₀
    · subst j
      exact Finset.eq_of_sum_eq_of_eq_off (Finset.mem_univ j₀) (hrow i)
        (fun j _ hj => hoff i j hi hj)
    · exact hoff i j hi hj
  ext i j
  by_cases hi : i = i₀
  · subst i
    exact Finset.eq_of_sum_eq_of_eq_off (a := fun i => A i j) (b := fun i => B i j)
      (Finset.mem_univ i₀) (hcol j) (fun i _ hi => hrows i hi j)
  · exact hrows i hi j

end Matrix
