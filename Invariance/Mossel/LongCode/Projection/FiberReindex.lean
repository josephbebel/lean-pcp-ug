import Invariance.Mossel.LongCode.Projection.SamplerMass

/-!
# Reindexing projection queries by right fibers

A many-to-one projection edge is analyzed by grouping the left coordinates
over each right coordinate.  This file gives the exact equivalence between
left long-code queries and their right-indexed block family.
-/

namespace Invariance.Mossel

open scoped BigOperators
open UniqueGames

noncomputable section

/-- The fiber of a projection edge over a right coordinate. -/
abbrev ProjectionFiber {RL RR : ℕ} (π : Fin RL → Fin RR) (j : Fin RR) :=
  { i : Fin RL // π i = j }

/-- Left query coordinates grouped by the fibers of a projection edge. -/
abbrev ProjectionFiberBlockPoint (q RL RR : ℕ) [NeZero q]
    (π : Fin RL → Fin RR) :=
  ∀ j : Fin RR, ProjectionFiber π j → LongCodeValue q

/--
Regroup a left long-code query into its right-indexed projection fibers.
-/
def projectionFiberPointEquiv
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR) :
    LongCodePoint q RL ≃ ProjectionFiberBlockPoint q RL RR π where
  toFun x := fun j i => x i.1
  invFun xb := fun i => xb (π i) ⟨i, rfl⟩
  left_inv x := by
    ext i
    rfl
  right_inv xb := by
    funext j i
    rcases i with ⟨i, hi⟩
    cases hi
    rfl

@[simp]
theorem projectionFiberPointEquiv_apply
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (x : LongCodePoint q RL) (j : Fin RR) (i : ProjectionFiber π j) :
    projectionFiberPointEquiv (q := q) π x j i = x i.1 :=
  rfl

@[simp]
theorem projectionFiberPointEquiv_symm_apply
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (xb : ProjectionFiberBlockPoint q RL RR π) (i : Fin RL) :
    (projectionFiberPointEquiv (q := q) π).symm xb i =
      xb (π i) ⟨i, rfl⟩ :=
  rfl

/-- The block family with every coordinate equal to `c`. -/
def projectionFiberBlockConstPoint
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (c : LongCodeValue q) : ProjectionFiberBlockPoint q RL RR π :=
  fun _j _i => c

@[simp]
theorem projectionFiberBlockConstPoint_apply
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (c : LongCodeValue q) (j : Fin RR) (i : ProjectionFiber π j) :
    projectionFiberBlockConstPoint (q := q) π c j i = c :=
  rfl

/-- Regrouping sends a constant long-code point to a constant block family. -/
theorem projectionFiberPointEquiv_constPoint
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (c : LongCodeValue q) :
    projectionFiberPointEquiv (q := q) π
        (longCodeConstPoint (q := q) (R := RL) c)
      =
    projectionFiberBlockConstPoint (q := q) π c := by
  funext j i
  rfl

/-- Global addition of a constant commutes with projection-fiber regrouping. -/
theorem projectionFiberPointEquiv_add_constPoint
    {q RL RR : ℕ} [NeZero q] (π : Fin RL → Fin RR)
    (x : LongCodePoint q RL) (c : LongCodeValue q) :
    projectionFiberPointEquiv (q := q) π
        (x + longCodeConstPoint (q := q) (R := RL) c)
      =
    fun j i => projectionFiberPointEquiv (q := q) π x j i + c := by
  funext j i
  rfl

/-- The subtype cardinality of a projection fiber is the corresponding filter cardinality. -/
theorem projectionFiber_card_eq_filter_card
    {RL RR : ℕ} (π : Fin RL → Fin RR) (j : Fin RR) :
    Fintype.card (ProjectionFiber π j) =
      (Finset.univ.filter fun i : Fin RL => π i = j).card := by
  classical
  simpa [ProjectionFiber] using
    (Fintype.card_subtype (p := fun i : Fin RL => π i = j))

/-- A multiplicity bound `#{i | π i = j} ≤ D` for every `j` bounds the size of each fiber by `D`. -/
theorem projectionFiber_card_le_of_multiplicity
    {RL RR D : ℕ} (π : Fin RL → Fin RR)
    (hmult :
      ∀ j : Fin RR,
        (Finset.univ.filter fun i : Fin RL => π i = j).card ≤ D)
    (j : Fin RR) :
    Fintype.card (ProjectionFiber π j) ≤ D := by
  rw [projectionFiber_card_eq_filter_card]
  exact hmult j

end

end Invariance.Mossel
