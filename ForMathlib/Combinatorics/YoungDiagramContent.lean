import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Content statistics for Young diagrams

When a Young diagram grows by one cell, the increase in the sum of
squared contents is the square of the increase in total content.
-/

namespace YoungDiagram

/-- The total content of a Young diagram, with cell content given by its
column index minus its row index. -/
def contentSum (μ : YoungDiagram) : ℤ :=
  ∑ c ∈ μ.cells, ((c.2 : ℤ) - (c.1 : ℤ))

/-- The sum of the squared contents of the cells in a Young diagram. -/
def contentSquareSum (μ : YoungDiagram) : ℤ :=
  ∑ c ∈ μ.cells, ((c.2 : ℤ) - (c.1 : ℤ)) ^ 2

/-- Growing a diagram by one cell increases the squared-content sum by
the square of the content of the new cell. -/
theorem contentSquareSum_eq_add_sq_contentSum_sub {μ ν : YoungDiagram}
    (h : μ ≤ ν) (hcard : ν.cells.card = μ.cells.card + 1) :
    ν.contentSquareSum = μ.contentSquareSum + (ν.contentSum - μ.contentSum) ^ 2 := by
  have hsub := cells_subset_iff.mpr h
  have hdiff : (ν.cells \ μ.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard]
    omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hdiff
  have hcontent := Finset.sum_sdiff (f := fun c : ℕ × ℕ => (c.2 : ℤ) - (c.1 : ℤ)) hsub
  rw [hc, Finset.sum_singleton] at hcontent
  have hsubcontent : ν.contentSum - μ.contentSum = (c.2 : ℤ) - (c.1 : ℤ) := by
    change (c.2 : ℤ) - (c.1 : ℤ) + μ.contentSum = ν.contentSum at hcontent
    omega
  have hsq := Finset.sum_sdiff (f := fun c : ℕ × ℕ => ((c.2 : ℤ) - (c.1 : ℤ)) ^ 2) hsub
  rw [hc, Finset.sum_singleton] at hsq
  rw [hsubcontent, add_comm]
  exact hsq.symm

end YoungDiagram
