import Slice.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Basic.Real.Basic
import Slice.Fiber.Count
open Finset

namespace Slice
section
open Probability

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-!
# Definitions for fiber pairs with overlap `r - 2`

Definitions used in the combinatorial computation of the off-diagonal part of `∑ᵢ αᵢ²` for the
energy upper bound on the slice. A *fiber* is an `(r - 1)`-subset `F` of `Fin n`, and its
threshold `T(F)` is the fiber count `fiberCount hr_pos U F`. For a pair `(F1, F2)` of fibers with
overlap `|F1 ∩ F2| = r - 2` (so `F1 = K ∪ {a}` and `F2 = K ∪ {b}` with
`K = F1 ∩ F2`), the inner count decomposes into three regions according to the positions of
coordinates in the sorted complement of `K`:

- `R1`: coordinates with position `< p_a` (before both `a` and `b`);
- `R2`: coordinates with position in `[p_a, p_b)` (between `a` and `b`);
- `R3`: coordinates with position `≥ p_b` (after both `a` and `b`).

Each region has a closed-form count in terms of the thresholds `T1`, `T2` and the positions
`p_a`, `p_b`.

The file defines the complement rank `compRank`, the positions `kr2Positions`, the overlap-`(r - 2)`
neighbours `kr2Neighbors`, and the sums and averages of the thresholds `T(F)` and their squares.
-/

/-- Position (rank) of coordinate `i` in the sorted complement of fiber `F`.

For a fiber `F` of size `r - 1`, there are `N = n - r + 1` coordinates not in `F`.
This function returns the 1-indexed position of `i` in the sorted complement, and `0` if `i ∈ F`.
-/
def _root_.Slice.UniqueTester.compRank {n r : ℕ} [DecidableEq (Fin n)] (F : Slice n (r - 1)) (i : Fin n) : ℕ :=
  if i ∈ (F : Finset _) then 0
  else (Finset.univ \ (F : Finset _)).filter (fun j => j < i) |>.card + 1
open Slice.UniqueTester

/-- The 1-indexed positions `(p_a, p_b)` of `a` and `b` in the sorted complement of `K`.

For a pair of fibers `F1 = K ∪ {a}`, `F2 = K ∪ {b}` with `K = F1 ∩ F2`, these positions
determine which region (`R1`, `R2` or `R3`) each coordinate falls into when computing
`innerCount`.
-/
def _root_.Slice.UniqueTester.kr2Positions {n: ℕ} [DecidableEq (Fin n)]
    (K : Finset (Fin n)) (a b : Fin n) : ℕ × ℕ :=
  let compK := Finset.univ \ K
  let p_a := (compK.filter (fun j => j < a)).card + 1
  let p_b := (compK.filter (fun j => j < b)).card + 1
  (p_a, p_b)

/-- The overlap-`(r - 2)` neighbours of a fiber `F`: all fibers `F' ≠ F` with `|F ∩ F'| = r - 2`.

These are the fibers obtained from `F` by removing one element and adding another.
-/
def _root_.Slice.UniqueTester.kr2Neighbors {n r : ℕ} [DecidableEq (Fin n)] (F : Slice n (r - 1)) :
    Finset (Slice n (r - 1)) :=
  Finset.univ.filter (fun F' => F ≠ F' ∧ (F.val ∩ F'.val).card = r - 2)

/-- Sum of the fiber thresholds over all `(r - 1)`-slices: `∑_F T(F)`. -/
@[simp]
noncomputable def _root_.Slice.UniqueTester.sumThreshold {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r)) : ℝ :=
  ∑ F : Slice n (r - 1), (fiberCount hr_pos U F : ℝ)

/-- Sum of the squared fiber thresholds over all `(r - 1)`-slices: `∑_F T(F)²`. -/
@[simp]
noncomputable def _root_.Slice.UniqueTester.sumThresholdSq {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r)) : ℝ :=
  ∑ F : Slice n (r - 1), (fiberCount hr_pos U F : ℝ) ^ 2

/-- Average fiber threshold over all `(r - 1)`-slices: `(1 / #fibers) · ∑_F T(F)`. -/
noncomputable def _root_.Slice.UniqueTester.avgThreshold {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r)) : ℝ :=
  sumThreshold hr_pos U / Fintype.card (Slice n (r - 1))

/-- Average squared fiber threshold over all `(r - 1)`-slices. -/
@[simp]
noncomputable def _root_.Slice.UniqueTester.avgThresholdSq {n r : ℕ} [DecidableEq (Fin n)] (hr_pos : 0 < r)
    (U : Finset (Slice n r)) : ℝ :=
  avg (fun F : Slice n (r - 1) => (fiberCount hr_pos U F : ℝ) ^ 2)

end
end Slice
