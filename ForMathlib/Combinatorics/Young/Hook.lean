import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Hook-shaped Young diagrams

A hook has an arm of length `r` and a leg of length `s`, sharing one
corner. Its cells split into the first row and the cells below the corner.
The hook-length product is `(r + s + 1) * r! * s!`.
-/

namespace YoungDiagram

open scoped BigOperators

/-- The diagram `(r + 1, 1^s)` with `r + s + 1` cells. -/
def hookShape (r s : ℕ) : YoungDiagram :=
  ofRowLens ((r + 1) :: List.replicate s 1) (by
    rw [List.sortedGE_iff_pairwise, List.pairwise_cons]
    exact ⟨fun x hx => by rw [List.eq_of_mem_replicate hx]; omega,
      List.pairwise_replicate.mpr (Or.inr le_rfl)⟩)

theorem mem_hookShape {r s i j : ℕ} :
    (i, j) ∈ hookShape r s ↔ (i = 0 ∧ j ≤ r) ∨ (0 < i ∧ i ≤ s ∧ j = 0) := by
  rw [hookShape, mem_ofRowLens]
  cases i <;> simp

/-- The first row, including the corner, indexed from left to right. -/
def hookTopCell (r : ℕ) : Fin (r + 1) ↪ (ℕ × ℕ) :=
  ⟨fun j => (0, j), fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩

/-- The cells below the corner, indexed from top to bottom. -/
def hookLegCell (s : ℕ) : Fin s ↪ (ℕ × ℕ) :=
  ⟨fun i => (i.val + 1, 0), fun _ _ h => Fin.ext (Nat.add_right_cancel (congrArg Prod.fst h))⟩

theorem hookShape_cells (r s : ℕ) :
    (hookShape r s).cells =
      Finset.univ.map (hookTopCell r) ∪ Finset.univ.map (hookLegCell s) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_hookShape, Finset.mem_union]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  change _ ↔ (∃ a : Fin (r + 1), (0, a.val) = (i, j)) ∨
    (∃ a : Fin s, (a.val + 1, 0) = (i, j))
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, hj⟩ | ⟨hi, his, rfl⟩)
    · exact Or.inl ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl, rfl⟩
    · exact Or.inr ⟨⟨i - 1, by omega⟩, by change i - 1 + 1 = i; omega, rfl⟩
  · rintro (⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, Nat.le_of_lt_succ k.isLt⟩
    · exact Or.inr ⟨by omega, k.isLt, rfl⟩

theorem hookTopCells_disjoint_hookLegCells (r s : ℕ) :
    Disjoint (Finset.univ.map (hookTopCell r)) (Finset.univ.map (hookLegCell s)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hx
  obtain ⟨j, _, h⟩ := Finset.mem_map.1 hx'
  have hrow := congrArg Prod.fst h
  change j.val + 1 = 0 at hrow
  omega

@[simp]
theorem card_hookShape (r s : ℕ) : (hookShape r s).card = r + s + 1 := by
  rw [YoungDiagram.card, hookShape_cells, Finset.card_union_of_disjoint
    (hookTopCells_disjoint_hookLegCells r s)]
  simp
  omega

theorem hookShape_rowLen_zero (r s : ℕ) : (hookShape r s).rowLen 0 = r + 1 := by
  rw [hookShape]
  exact rowLen_ofRowLens ⟨0, by simp⟩

theorem hookShape_rowLen_leg {r s i : ℕ} (hi : 0 < i) (hs : i ≤ s) :
    (hookShape r s).rowLen i = 1 := by
  have h0 : (i, 0) ∈ hookShape r s := mem_hookShape.2 (Or.inr ⟨hi, hs, rfl⟩)
  have h1 : (i, 1) ∉ hookShape r s := by simp [mem_hookShape, hi.ne']
  rw [mem_iff_lt_rowLen] at h0 h1
  omega

theorem hookShape_colLen_zero (r s : ℕ) : (hookShape r s).colLen 0 = s + 1 := by
  have h0 : (s, 0) ∈ hookShape r s := by
    rw [mem_hookShape]
    omega
  have h1 : (s + 1, 0) ∉ hookShape r s := by simp [mem_hookShape]
  rw [mem_iff_lt_colLen] at h0 h1
  omega

theorem hookShape_colLen_arm {r s j : ℕ} (hj : 0 < j) (hr : j ≤ r) :
    (hookShape r s).colLen j = 1 := by
  have h0 : (0, j) ∈ hookShape r s := mem_hookShape.2 (Or.inl ⟨rfl, hr⟩)
  have h1 : (1, j) ∉ hookShape r s := by simp [mem_hookShape, hj.ne']
  rw [mem_iff_lt_colLen] at h0 h1
  omega

/-- The hook length at a cell: one plus the numbers of cells to its right and below it. -/
def cellHookLength (μ : YoungDiagram) (p : ℕ × ℕ) : ℕ :=
  μ.rowLen p.1 + μ.colLen p.2 - (p.1 + p.2 + 1)

/-- Product of hook lengths over a Young diagram. -/
def cellHookLengthProduct (μ : YoungDiagram) : ℕ :=
  ∏ p ∈ μ.cells, μ.cellHookLength p

theorem cellHookLengthProduct_hookShape (r s : ℕ) :
    (hookShape r s).cellHookLengthProduct = (r + s + 1) * r.factorial * s.factorial := by
  rw [cellHookLengthProduct, hookShape_cells, Finset.prod_union
    (hookTopCells_disjoint_hookLegCells r s), Finset.prod_map, Finset.prod_map, Fin.prod_univ_succ]
  have hcorner : (hookShape r s).cellHookLength (hookTopCell r 0) = r + s + 1 := by
    change (hookShape r s).rowLen 0 + (hookShape r s).colLen 0 - (0 + 0 + 1) = _
    rw [hookShape_rowLen_zero, hookShape_colLen_zero]
    omega
  have harm (j : Fin r) : (hookShape r s).cellHookLength (hookTopCell r j.succ) = r - j.val := by
    change (hookShape r s).rowLen 0 + (hookShape r s).colLen (j.val + 1) -
      (0 + (j.val + 1) + 1) = _
    rw [hookShape_rowLen_zero, hookShape_colLen_arm (by omega) j.isLt]
    omega
  have hleg (i : Fin s) : (hookShape r s).cellHookLength (hookLegCell s i) = s - i.val := by
    change (hookShape r s).rowLen (i.val + 1) + (hookShape r s).colLen 0 -
      (i.val + 1 + 0 + 1) = _
    rw [hookShape_rowLen_leg (by omega) i.isLt, hookShape_colLen_zero]
    omega
  simp only [hcorner, harm, hleg]
  have hprod (m : ℕ) : (∏ i : Fin m, (m - i.val)) = m.factorial := by
    rw [Fin.prod_univ_eq_prod_range, Nat.factorial_eq_prod_range_add_one,
      ← Finset.prod_range_reflect (fun i : ℕ => i + 1) m]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.1 hi
    omega
  rw [hprod, hprod]

end YoungDiagram
