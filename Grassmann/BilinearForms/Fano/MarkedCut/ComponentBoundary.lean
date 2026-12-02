import Grassmann.BilinearForms.Fano.MarkedCut.Components

/-!
# Row marks between Fano column components

Two distinct planes of `F₂³` meet in exactly one nonzero point, `fanoCommonPoint`. Two column-side
planes are adjacent when this point is the row direction of neither local cross
(`fanoUnblockedColumnAdjacency`). Hence, if two distinct column-side planes lie in different
`FanoColumnConnected` components, their common point is the row direction of at least one of the
two local crosses. In particular this holds for two planes of column types with different
directions.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

/-- The unique nonzero point lying in both of two distinct planes of `F₂³`. -/
def fanoCommonPoint (n m : NonzeroVector 3) (hnm : n ≠ m) : NonzeroVector 3 :=
  ⟨Classical.choose (existsUnique_mem_fanoPlane_and_ne_zero n m hnm),
    (Classical.choose_spec
      (existsUnique_mem_fanoPlane_and_ne_zero n m hnm)).1.1⟩

/-- The common point lies in the first plane. -/
theorem fanoCommonPoint_mem_left (n m : NonzeroVector 3) (hnm : n ≠ m) :
    (fanoCommonPoint n m hnm).1 ∈ fanoPlane n := by
  exact (Classical.choose_spec
    (existsUnique_mem_fanoPlane_and_ne_zero n m hnm)).1.2.1

/-- The common point lies in the second plane. -/
theorem fanoCommonPoint_mem_right (n m : NonzeroVector 3) (hnm : n ≠ m) :
    (fanoCommonPoint n m hnm).1 ∈ fanoPlane m := by
  exact (Classical.choose_spec
    (existsUnique_mem_fanoPlane_and_ne_zero n m hnm)).1.2.2

/-- Every nonzero point lying in two distinct planes is their common point. -/
theorem eq_fanoCommonPoint_of_mem
    (n m x : NonzeroVector 3) (hnm : n ≠ m)
    (hxn : x.1 ∈ fanoPlane n) (hxm : x.1 ∈ fanoPlane m) :
    x = fanoCommonPoint n m hnm := by
  apply Subtype.ext
  exact (Classical.choose_spec
    (existsUnique_mem_fanoPlane_and_ne_zero n m hnm)).2 x.1
      ⟨x.2, hxn, hxm⟩

/-- The common point does not depend on the order of the two planes. -/
theorem fanoCommonPoint_comm
    (n m : NonzeroVector 3) (hnm : n ≠ m) :
    fanoCommonPoint n m hnm = fanoCommonPoint m n hnm.symm := by
  symm
  apply eq_fanoCommonPoint_of_mem n m _ hnm
  · exact fanoCommonPoint_mem_right m n hnm.symm
  · exact fanoCommonPoint_mem_left m n hnm.symm

namespace Cross

/-- A column-type plane cannot also belong to the offset side of the marked
cut. -/
theorem FanoColumnPlaneType_not_mem_fanoOffsetTypePlanes
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n : NonzeroVector 3) (v : NonzeroVector q)
    (hnColumn : FanoColumnPlaneType localCross n v) :
    n ∉ fanoOffsetTypePlanes localCross := by
  intro hnOffsetMem
  have hnOffset : FanoOffsetPlaneType localCross n := by
    simpa [fanoOffsetTypePlanes] using hnOffsetMem
  have hcard := two_le_card_fanoNonRowAlignedPoints (localCross n) n
  have hnonempty : (localCross n).fanoNonRowAlignedPoints n ≠ ∅ := by
    intro hempty
    rw [hempty] at hcard
    simp at hcard
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hnonempty
  have hxNotAligned : (localCross n).rowDirection? ≠ some x.1 := by
    simpa [fanoNonRowAlignedPoints] using hx
  exact not_offsetBranch_and_columnBranch
    (localCross n) x.1 (1 / 4) (by norm_num)
    (hnOffset x hxNotAligned) ⟨v, hnColumn x hxNotAligned⟩

/-- If two distinct column-side planes are not `FanoColumnConnected`, their common point is the row
direction of one of their local crosses. -/
theorem rowAligned_at_fanoCommonPoint_of_not_FanoColumnConnected
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n m : NonzeroVector 3) (hnm : n ≠ m)
    (hnOutside : n ∉ fanoOffsetTypePlanes localCross)
    (hmOutside : m ∉ fanoOffsetTypePlanes localCross)
    (hnotConnected : ¬FanoColumnConnected localCross n m) :
    (localCross n).rowDirection? = some (fanoCommonPoint n m hnm) ∨
      (localCross m).rowDirection? = some (fanoCommonPoint n m hnm) := by
  by_contra hnotAligned
  rw [not_or] at hnotAligned
  apply hnotConnected
  apply Relation.ReflTransGen.single
  exact ⟨hnOutside, hmOutside, fanoCommonPoint n m hnm,
    fanoCommonPoint_mem_left n m hnm,
    fanoCommonPoint_mem_right n m hnm,
    hnotAligned.1, hnotAligned.2⟩

/-- Under the residual bound `< 1/84` and the overlap bound `< 1/504`, if two distinct planes have
column types with different directions, their common point is the row direction of one of their
local crosses. -/
theorem rowAligned_at_fanoCommonPoint_of_columnDirections_ne
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (n m : NonzeroVector 3) (hnm : n ≠ m)
    (v w : NonzeroVector q) (hvw : v ≠ w)
    (hnColumn : FanoColumnPlaneType localCross n v)
    (hmColumn : FanoColumnPlaneType localCross m w) :
    (localCross n).rowDirection? = some (fanoCommonPoint n m hnm) ∨
      (localCross m).rowDirection? = some (fanoCommonPoint n m hnm) := by
  have hnOutside := FanoColumnPlaneType_not_mem_fanoOffsetTypePlanes
    localCross n v hnColumn
  have hmOutside := FanoColumnPlaneType_not_mem_fanoOffsetTypePlanes
    localCross m w hmColumn
  have hnotConnected : ¬FanoColumnConnected localCross n m := by
    intro hconnected
    apply hvw
    exact columnDirections_eq_of_FanoColumnConnected
      localCross hresidual hoverlap n m v w
      hconnected hnColumn hmColumn
  exact rowAligned_at_fanoCommonPoint_of_not_FanoColumnConnected
    localCross n m hnm hnOutside hmOutside hnotConnected

end Cross

end
end Grassmann.BilinearForms
