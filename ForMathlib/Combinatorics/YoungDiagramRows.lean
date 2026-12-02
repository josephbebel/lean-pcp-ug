import ForMathlib.Combinatorics.YoungDiagramContent
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Row sums for Young diagrams

A sum over cells decomposes into sums over rows. The first and second moments
of cell content have closed formulas in the row lengths.
-/

namespace YoungDiagram

open Finset

/-- Sum over rows up to any bound on the height of the diagram. -/
theorem sum_cells_by_row {A : Type*} [AddCommMonoid A] (μ : YoungDiagram) {h : ℕ}
    (hh : μ.colLen 0 ≤ h) (f : ℕ × ℕ → A) :
    (∑ p ∈ μ.cells, f p) = ∑ i ∈ range h, ∑ j ∈ range (μ.rowLen i), f (i, j) := by
  have hrow : ∀ p ∈ μ.cells, p.1 ∈ range h := by
    intro p hp
    apply mem_range.mpr (lt_of_lt_of_le ?_ hh)
    exact mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl (Nat.zero_le p.2) hp)
  rw [← sum_fiberwise_of_maps_to hrow f]
  apply sum_congr rfl
  intro i hi
  change (∑ p ∈ μ.row i, f p) = _
  rw [row_eq_prod, sum_product, sum_singleton]

/-- The total of the contents in a row of length `k` and index `i`. -/
theorem sum_content_row (i k : ℕ) :
    (∑ j ∈ range k, ((j : ℝ) - i)) = (k : ℝ) * ((k : ℝ) - 1 - 2 * i) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- The total squared content in a row of length `k` and index `i`. -/
theorem sum_content_sq_row (i k : ℕ) :
    (∑ j ∈ range k, ((j : ℝ) - i) ^ 2) =
      (k : ℝ) * (2 * (k : ℝ) ^ 2 - 3 * (k : ℝ) + 1 -
        6 * (i : ℝ) * (k : ℝ) + 6 * (i : ℝ) + 6 * (i : ℝ) ^ 2) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem contentSum_eq_sum_rows (μ : YoungDiagram) {h : ℕ} (hh : μ.colLen 0 ≤ h) :
    (μ.contentSum : ℝ) =
      ∑ i ∈ range h, (μ.rowLen i : ℝ) * ((μ.rowLen i : ℝ) - 1 - 2 * i) / 2 := by
  simp only [contentSum, Int.cast_sum, Int.cast_sub, Int.cast_natCast]
  rw [μ.sum_cells_by_row hh]
  exact sum_congr rfl fun i _ => sum_content_row i (μ.rowLen i)

theorem contentSquareSum_eq_sum_rows (μ : YoungDiagram) {h : ℕ} (hh : μ.colLen 0 ≤ h) :
    (μ.contentSquareSum : ℝ) =
      ∑ i ∈ range h, (μ.rowLen i : ℝ) *
        (2 * (μ.rowLen i : ℝ) ^ 2 - 3 * (μ.rowLen i : ℝ) + 1 -
          6 * (i : ℝ) * (μ.rowLen i : ℝ) + 6 * (i : ℝ) + 6 * (i : ℝ) ^ 2) / 6 := by
  simp only [contentSquareSum, Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_natCast]
  rw [μ.sum_cells_by_row hh]
  exact sum_congr rfl fun i _ => sum_content_sq_row i (μ.rowLen i)

theorem card_eq_sum_rowLen (μ : YoungDiagram) {h : ℕ} (hh : μ.colLen 0 ≤ h) :
    μ.card = ∑ i ∈ range h, μ.rowLen i := by
  simpa [YoungDiagram.card] using μ.sum_cells_by_row hh (fun _ => (1 : ℕ))

end YoungDiagram
