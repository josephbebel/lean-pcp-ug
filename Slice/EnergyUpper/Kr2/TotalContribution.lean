import Slice.EnergyUpper.Kr2.CountPairs

/-!
# Total indicator-product contribution of overlap-`(r - 2)` pairs

`kr2_total_contribution`: summed over the ordered pairs of fibers with `|F₁ ∩ F₂| = r - 2`, the
sum over `i` of the product of the two threshold indicators at `i` equals the sum of the numbers
of coordinates outside `F₁ ∪ F₂` below both thresholds. The primed versions take their
hypotheses from a `SliceContext`, the record of the bounds `2 < r < n`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The number of ordered pairs of distinct `(r - 1)`-fibers with `|F₁ ∩ F₂| = r - 2` is
`C(n, r - 2) · (n - r + 2) · (n - r + 1)` (`count_kr2_pairs`, with the bounds taken from a
`SliceContext`). -/
lemma _root_.Slice.UniqueTester.count_kr2_pairs' {n r : ℕ} (ctx : SliceContext n r) :
    (Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      p.1 ≠ p.2 ∧ (p.1.val ∩ p.2.val).card = r - 2)).card =
    Nat.choose n (r - 2) * (n - r + 2) * (n - r + 1) := by
  exact count_kr2_pairs n r ctx.hr ctx.hrn

/-- For `2 < r`: summed over the ordered pairs of fibers with `|F₁ ∩ F₂| = r - 2`, the sum over
`i` of the product of the two threshold indicators equals the number of `i ∉ F₁ ∪ F₂` below both
thresholds. The proof applies `indicator_product_kr2` to each pair. -/
lemma _root_.Slice.UniqueTester.kr2_total_contribution {n r : ℕ} [DecidableEq (Fin n)]
    (hr : 2 < r)
    (U : Finset (Slice n r))
    (hr_pos : 0 < r) :
    ∑ p ∈ Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      p.1 ≠ p.2 ∧ (p.1.val ∩ p.2.val).card = r - 2),
      ∑ i : Fin n,
        (if i ∉ p.1.val ∧ fiberRank p.1 i < fiberCount hr_pos U p.1
         then (1 : ℝ) else 0) *
        (if i ∉ p.2.val ∧ fiberRank p.2 i < fiberCount hr_pos U p.2
         then (1 : ℝ) else 0) =
    ∑ p ∈ Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      p.1 ≠ p.2 ∧ (p.1.val ∩ p.2.val).card = r - 2),
      (Finset.univ.filter (fun i =>
        i ∉ p.1.val ∧ i ∉ p.2.val ∧
        fiberRank p.1 i < fiberCount hr_pos U p.1 ∧
        fiberRank p.2 i < fiberCount hr_pos U p.2)).card := by
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp at hp
  have h_ne : p.1 ≠ p.2 := hp.1
  have h_overlap : (p.1.val ∩ p.2.val).card = r - 2 := hp.2

  rw [← indicator_product_kr2 hr U p.1 p.2]

/-- `kr2_total_contribution` with the bounds and `0 < r` taken from a `SliceContext`. -/
lemma _root_.Slice.UniqueTester.kr2_total_contribution' {n r : ℕ} [DecidableEq (Fin n)]
    (ctx : SliceContext n r)
    (U : Finset (Slice n r)) :
    ∑ p ∈ Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      p.1 ≠ p.2 ∧ (p.1.val ∩ p.2.val).card = r - 2),
      ∑ i : Fin n,
        (if i ∉ p.1.val ∧ fiberRank p.1 i < fiberCount ctx.h_r_pos U p.1
         then (1 : ℝ) else 0) *
        (if i ∉ p.2.val ∧ fiberRank p.2 i < fiberCount ctx.h_r_pos U p.2
         then (1 : ℝ) else 0) =
    ∑ p ∈ Finset.univ.filter (fun (p : Slice n (r - 1) × Slice n (r - 1)) =>
      p.1 ≠ p.2 ∧ (p.1.val ∩ p.2.val).card = r - 2),
      (Finset.univ.filter (fun i =>
        i ∉ p.1.val ∧ i ∉ p.2.val ∧
        fiberRank p.1 i < fiberCount ctx.h_r_pos U p.1 ∧
        fiberRank p.2 i < fiberCount ctx.h_r_pos U p.2)).card := by
  exact kr2_total_contribution ctx.hr U ctx.h_r_pos

end
end Slice
