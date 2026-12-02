import Slice.EnergyUpper.Kr2.IsInThreshold

/-!
# Context for overlap-`(r - 2)` fiber pairs

Indexing sets and constants for pairs of `(r - 1)`-fibers `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}` that
share an `(r - 2)`-set `K` (called kr2 pairs in the declaration names): the structure
`SliceContext` recording `2 < r < n`, and the three region counts `region_R1`, `region_R2`,
`region_R3` into which the inner count of such a pair splits according to the positions of `a`
and `b` in the complement of `K`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/-- The `(r - 2)`-subsets of `Fin n`. Each such `K` gives the overlap-`(r - 2)` pairs
`K ∪ {a}`, `K ∪ {b}` with `a ≠ b` in the complement of `K`. -/
def _root_.Slice.UniqueTester.kr2Subsets (n r : ℕ) [DecidableEq (Fin n)] : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun K => K.card = r - 2)

/-- The binomial coefficient `C(n-1, r-1)`: the number of `r`-slices of `Fin n` that contain a
fixed coordinate. -/
def _root_.Slice.coordFiberCount (n r : ℕ) : ℕ :=
  Nat.choose (n - 1) (r - 1)

/-- The number `C(n, r - 1)` of `(r - 1)`-fibers, that is, `|Slice n (r - 1)|`. -/
def _root_.Slice.UniqueTester.C_n_r1 (n r : ℕ) : ℕ :=
  Nat.choose n (r - 1)

/-- All `(r - 1)`-fibers, as a `Finset`. -/
def _root_.Slice.UniqueTester.allFibers (n r : ℕ) [DecidableEq (Fin n)] : Finset (Slice n (r - 1)) :=
  (Finset.univ : Finset (Slice n (r - 1)))

/-- Parameters of the slice `Slice n r` used in the overlap-`(r - 2)` analysis: the bounds
`2 < r < n` and the nonvanishing of `coordFiberCount n r = C(n - 1, r - 1)` and of
`C_n_r1 n r = C(n, r - 1)`. The last two fields are filled in automatically from the bounds. -/
structure _root_.Slice.UniqueTester.SliceContext (n r : ℕ) where
  /-- `2 < r`. -/
  hr : 2 < r

  /-- `r < n`. -/
  hrn : r < n

  /-- `coordFiberCount n r = C(n - 1, r - 1)` is nonzero. -/
  h_C_ne_zero : Slice.coordFiberCount n r ≠ 0 := by
    simp only [C, Nat.choose_eq_zero_iff]
    omega

  /-- `C_n_r1 n r = C(n, r - 1)` is nonzero. -/
  h_C_n_r1_ne_zero : C_n_r1 n r ≠ 0 := by
    simp only [C_n_r1, Nat.choose_eq_zero_iff]
    omega

namespace UniqueTester.SliceContext

variable {n r : ℕ} (ctx : SliceContext n r)

/-- `N = n - r + 1`, the size of the complement of an `(r - 1)`-fiber. -/
def N : ℕ := n - r + 1

/-- `0 < r`. -/
theorem h_r_pos (ctx : SliceContext n r) : 0 < r := by
  have : 2 < r := ctx.hr
  omega

/-- `coordFiberCount n r ≠ 0`. -/
theorem h_C_nonzero (ctx : SliceContext n r) : Slice.coordFiberCount n r ≠ 0 := ctx.h_C_ne_zero

/-- `C_n_r1 n r ≠ 0`. -/
theorem h_C_n_r1_nonzero (ctx : SliceContext n r) : C_n_r1 n r ≠ 0 :=
  ctx.h_C_n_r1_ne_zero

end UniqueTester.SliceContext

/-- Region `R1` of an overlap-`(r - 2)` pair `F₁ = K ∪ {a}`, `F₂ = K ∪ {b}` with positions
`(p_a, p_b) = kr2Positions K a b` in the complement `Kᶜ` and thresholds `T₁`, `T₂`:
the value `max(0, min(p_a - 1, T₁, T₂))`.

When `p_a < p_b`, this is the number of coordinates of `Kᶜ` positioned before both `a` and `b`
whose ranks in the complements of `F₁` and `F₂` are below `T₁` and `T₂`. The formula is used
for every pair; it does not check `p_a < p_b`.
-/
noncomputable def _root_.Slice.UniqueTester.region_R1
    {n r : ℕ} [DecidableEq (Fin n)] (hr : 1 < r)
    (U : Finset (Slice n r))
    (K : Finset (Fin n)) (a b : Fin n)
    (hK : K.card = r - 2) (ha : a ∉ K) (hb : b ∉ K) (hab : a ≠ b) : ℝ :=
  let hr_pos : 0 < r := by omega
  let F₁ : Slice n (r - 1) := ⟨insert a K, by rw [Finset.card_insert_of_notMem ha, hK]; omega⟩
  let F₂ : Slice n (r - 1) := ⟨insert b K, by rw [Finset.card_insert_of_notMem hb, hK]; omega⟩
  let T₁ := fiberCount hr_pos U F₁
  let T₂ := fiberCount hr_pos U F₂
  let (p_a, p_b) := kr2Positions K a b
  max 0 (min (p_a - 1) (min T₁ T₂))

/-- Region `R2` of an overlap-`(r - 2)` pair (notation as in `region_R1`): the value
`max(0, min(p_b - 1, T₁ + 1, T₂) - p_a)`.

When `p_a < p_b`, this counts the coordinates of `Kᶜ` positioned strictly between `a` and `b`
that meet both rank conditions; the bound for `F₁` is shifted by one because `a` precedes them.
-/
noncomputable def _root_.Slice.UniqueTester.region_R2
    {n r : ℕ} [DecidableEq (Fin n)] (hr : 1 < r)
    (U : Finset (Slice n r))
    (K : Finset (Fin n)) (a b : Fin n)
    (hK : K.card = r - 2) (ha : a ∉ K) (hb : b ∉ K) (hab : a ≠ b) : ℝ :=
  let hr_pos : 0 < r := by omega
  let F₁ : Slice n (r - 1) := ⟨insert a K, by rw [Finset.card_insert_of_notMem ha, hK]; omega⟩
  let F₂ : Slice n (r - 1) := ⟨insert b K, by rw [Finset.card_insert_of_notMem hb, hK]; omega⟩
  let T₁ := fiberCount hr_pos U F₁
  let T₂ := fiberCount hr_pos U F₂
  let (p_a, p_b) := kr2Positions K a b
  max 0 (min (p_b - 1) (min (T₁ + 1) T₂) - p_a)

/-- Region `R3` of an overlap-`(r - 2)` pair (notation as in `region_R1`, `N = n - r + 1`): the
value `max(0, min(N + 1, T₁ + 1, T₂ + 1) - p_b)`.

When `p_a < p_b`, this counts the coordinates of `Kᶜ` positioned after both `a` and `b` that
meet both rank conditions; both bounds are shifted by one because `a` and `b` precede them.
-/
noncomputable def _root_.Slice.UniqueTester.region_R3
    {n r : ℕ} [DecidableEq (Fin n)] (hr : 1 < r)
    (U : Finset (Slice n r))
    (K : Finset (Fin n)) (a b : Fin n)
    (hK : K.card = r - 2) (ha : a ∉ K) (hb : b ∉ K) (hab : a ≠ b) : ℝ :=
  let hr_pos : 0 < r := by omega
  let F₁ : Slice n (r - 1) := ⟨insert a K, by rw [Finset.card_insert_of_notMem ha, hK]; omega⟩
  let F₂ : Slice n (r - 1) := ⟨insert b K, by rw [Finset.card_insert_of_notMem hb, hK]; omega⟩
  let T₁ := fiberCount hr_pos U F₁
  let T₂ := fiberCount hr_pos U F₂
  let (p_a, p_b) := kr2Positions K a b
  let N := n - r + 1
  max 0 (min (N + 1) (min (T₁ + 1) (T₂ + 1)) - p_b)

end
end Slice
