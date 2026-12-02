import PCP.Dinur.Cheeger.Converse

/-!
# Grid construction for the Cheeger level-set sweep

This module constructs the grid data that the converse-Cheeger sweep
`edgeExpansion_sq_le_of_sweep` (in `PCP.Dinur.Cheeger.Converse`) takes as input: for a
fixed nonnegative function `g : V → ℝ` on a finite type, a strictly monotone grid
`t : ℕ → ℝ` with `t 0 = 0`, an index map `idx : V → ℕ`, and the facts
`g v = t (idx v)` and `idx v ≤ m` (`grid_of_nonneg`).

The grid is the sorted list of distinct values of `{0} ∪ {g v : v}`, extended
past its last entry by integer steps to remain strictly monotone on all of `ℕ`.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators
open Finset

variable {V : Type*} [Fintype V]

/-- The sorted finite set of grid values: `{0}` together with all values `g v`.
Its sorted order is the threshold grid of the level-set sweep. -/
noncomputable def gridValues (g : V → ℝ) : Finset ℝ :=
  insert 0 (Finset.image g Finset.univ)

/-- `0` is always a grid value (it is inserted explicitly). -/
theorem zero_mem_gridValues (g : V → ℝ) : (0 : ℝ) ∈ gridValues g :=
  Finset.mem_insert_self _ _

/-- Every value `g v` is a grid value. -/
theorem gridValue_mem (g : V → ℝ) (v : V) : g v ∈ gridValues g :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ v))

/-- The grid is nonempty (it contains `0`). -/
theorem gridValues_nonempty (g : V → ℝ) : (gridValues g).Nonempty :=
  ⟨0, zero_mem_gridValues g⟩

/-- The number of distinct grid values; the grid length `m`. -/
@[reducible] noncomputable def gridCard (g : V → ℝ) : ℕ := (gridValues g).card

/-- `gridCard g ≥ 1` since the grid is nonempty. -/
theorem gridCard_pos (g : V → ℝ) : 0 < gridCard g :=
  Finset.card_pos.mpr (gridValues_nonempty g)

/-- The order embedding of `Fin (gridCard g)` onto the sorted grid values. -/
noncomputable def gridEmb (g : V → ℝ) :
    Fin (gridCard g) ↪o ℝ :=
  (gridValues g).orderEmbOfFin rfl

/-- The grid embedding is strictly monotone. -/
theorem gridEmb_strictMono (g : V → ℝ) : StrictMono (gridEmb g) :=
  (gridEmb g).strictMono

/-- Each embedded value is a grid value. -/
theorem gridEmb_mem (g : V → ℝ) (i : Fin (gridCard g)) :
    gridEmb g i ∈ gridValues g :=
  Finset.orderEmbOfFin_mem _ _ _

/-- The strictly-monotone grid function `t : ℕ → ℝ`, extending the sorted grid
values past their last entry by unit integer steps (to stay strictly monotone on
all of `ℕ`). -/
noncomputable def gridFun (g : V → ℝ) : ℕ → ℝ := fun k =>
  if h : k < gridCard g then gridEmb g ⟨k, h⟩
  else gridEmb g ⟨gridCard g - 1, by have := gridCard_pos g; omega⟩ +
        ((k : ℝ) - ((gridCard g - 1 : ℕ) : ℝ))

/-- On its in-range part, `gridFun g k = gridEmb g ⟨k, h⟩`. -/
theorem gridFun_of_lt (g : V → ℝ) {k : ℕ} (h : k < gridCard g) :
    gridFun g k = gridEmb g ⟨k, h⟩ := by
  rw [gridFun, dite_eq_left h]

/-- `gridFun g 0 = 0` when `g` is nonnegative: the smallest grid value is `0`. -/
theorem gridFun_zero (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) : gridFun g 0 = 0 := by
  rw [gridFun_of_lt g (gridCard_pos g)]
  show (gridValues g).orderEmbOfFin rfl ⟨0, gridCard_pos g⟩ = 0
  rw [Finset.orderEmbOfFin_zero rfl (gridCard_pos g)]
  apply le_antisymm
  · exact Finset.min'_le _ 0 (zero_mem_gridValues g)
  · apply Finset.le_min'
    intro a ha
    rw [gridValues, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact le_refl 0
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ha
      exact hg v

/-- The grid value past the last sorted entry. -/
theorem gridFun_of_ge (g : V → ℝ) {k : ℕ} (h : ¬ k < gridCard g) :
    gridFun g k = gridEmb g ⟨gridCard g - 1, by have := gridCard_pos g; omega⟩ +
        ((k : ℝ) - ((gridCard g - 1 : ℕ) : ℝ)) := by
  rw [gridFun, dite_eq_right h]

/-- `gridFun` is strictly monotone on all of `ℕ` (the sorted grid in range, then
unit integer steps). -/
theorem gridFun_strictMono (g : V → ℝ) : StrictMono (gridFun g) := by
  have hlast := gridCard_pos g
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases hk1 : k + 1 < gridCard g
  · -- both in range: use the embedding's strict monotonicity
    have hk : k < gridCard g := by omega
    rw [gridFun_of_lt g hk, gridFun_of_lt g hk1]
    exact gridEmb_strictMono g (by simp [Fin.lt_def])
  · by_cases hk : k < gridCard g
    · -- k in range, k+1 at/after the end: so k+1 = gridCard g, k = gridCard g - 1
      have hk1eq : k + 1 = gridCard g := by omega
      rw [gridFun_of_lt g hk, gridFun_of_ge g hk1]
      have hkeq : k = gridCard g - 1 := by omega
      have heq : (gridEmb g ⟨k, hk⟩ : ℝ) =
          gridEmb g ⟨gridCard g - 1, by omega⟩ := by
        congr 1
        exact Fin.mk.injEq _ _ _ _ |>.mpr hkeq
      rw [heq]
      have hcast : ((k + 1 : ℕ) : ℝ) - ((gridCard g - 1 : ℕ) : ℝ) = 1 := by
        have : (k + 1 : ℕ) = gridCard g := hk1eq
        rw [this, Nat.cast_sub (by omega : 1 ≤ gridCard g)]
        push_cast; ring
      rw [hcast]; linarith
    · -- both past the end
      rw [gridFun_of_ge g hk, gridFun_of_ge g hk1]
      have h1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [h1]; linarith

/-- Every grid value is nonnegative (for nonnegative `g`): `0 = gridFun g 0 ≤
gridFun g k` by strict monotonicity. -/
theorem gridFun_nonneg (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) (k : ℕ) :
    0 ≤ gridFun g k := by
  rw [← gridFun_zero g hg]
  exact (gridFun_strictMono g).monotone (Nat.zero_le k)

/-- The value `g v` is in the range of the grid embedding (it is a grid value). -/
theorem gridValue_mem_range (g : V → ℝ) (v : V) :
    g v ∈ Set.range (gridEmb g) := by
  rw [gridEmb, Finset.range_orderEmbOfFin]
  exact_mod_cast gridValue_mem g v

/-- The `Fin (gridCard g)` index of `g v` in the sorted grid: the (unique)
embedding preimage. -/
noncomputable def gridFinIdx (g : V → ℝ) (v : V) : Fin (gridCard g) :=
  (gridValue_mem_range g v).choose

/-- The grid embedding at `gridFinIdx g v` recovers `g v`. -/
theorem gridEmb_gridFinIdx (g : V → ℝ) (v : V) :
    gridEmb g (gridFinIdx g v) = g v :=
  (gridValue_mem_range g v).choose_spec

/-- The natural-number index of `g v` in the sorted grid. -/
noncomputable def gridIdx (g : V → ℝ) (v : V) : ℕ := (gridFinIdx g v : ℕ)

/-- `gridIdx g v ≤ gridCard g`. -/
theorem gridIdx_le (g : V → ℝ) (v : V) : gridIdx g v ≤ gridCard g := by
  rw [gridIdx]
  exact le_of_lt (gridFinIdx g v).isLt

/-- The grid recovers the value: `g v = gridFun g (gridIdx g v)`. -/
theorem gridFun_gridIdx (g : V → ℝ) (v : V) :
    g v = gridFun g (gridIdx g v) := by
  rw [gridIdx, gridFun_of_lt g (gridFinIdx g v).isLt]
  rw [← gridEmb_gridFinIdx g v]

/-- **The grid of a nonnegative function.**  For a nonnegative
`g : V → ℝ`, `gridFun g` is strictly monotone with `gridFun g 0 = 0`, and every value satisfies
`g v = gridFun g (gridIdx g v)` with `gridIdx g v ≤ gridCard g`: these are the grid hypotheses
of the sweep `edgeExpansion_sq_le_of_sweep`. -/
theorem grid_of_nonneg (g : V → ℝ) (hg : ∀ v, 0 ≤ g v) :
    StrictMono (gridFun g) ∧ gridFun g 0 = 0 ∧
      (∀ v, g v = gridFun g (gridIdx g v)) ∧
      (∀ v, gridIdx g v ≤ gridCard g) :=
  ⟨gridFun_strictMono g, gridFun_zero g hg, gridFun_gridIdx g, gridIdx_le g⟩

end ConstraintGraph
end
end PCP.Dinur
