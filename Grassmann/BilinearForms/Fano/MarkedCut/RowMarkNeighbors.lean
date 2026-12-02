import Grassmann.BilinearForms.Fano.MarkedCut.ComponentBoundary

/-!
# Neighbors blocked by a Fano row mark

A distinguished row point of one Fano plane lies on exactly two other planes.  Hence one local row
mark can block at most two plane-overlap edges (`card_fanoRowMarkedNeighbors_le_two`).  The
theorem `rowAligned_at_fanoCommonPoint_of_not_FanoColumnConnected` is restated as a directed cover
by these two-element neighbor sets: of two column-side planes that are not `FanoColumnConnected`,
one is a row-marked neighbor of the other.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

/-- The normals of the other two planes through a Fano point. -/
def fanoOtherPlaneNormalsAtPoint
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) :
    Finset (NonzeroVector 3) :=
  (Finset.univ.erase n).image (fun m : FanoPlanesThroughPoint x ↦ m.1)

/-- Membership in the other-plane set means precisely being distinct from
the selected plane and containing the chosen Fano point. -/
theorem mem_fanoOtherPlaneNormalsAtPoint_iff
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x)
    (m : NonzeroVector 3) :
    m ∈ fanoOtherPlaneNormalsAtPoint x n ↔
      m ≠ n.1 ∧ x.1 ∈ fanoPlane m := by
  constructor
  · intro hm
    rcases Finset.mem_image.mp hm with ⟨m', hm', rfl⟩
    have hmErase := Finset.mem_erase.mp hm'
    exact ⟨by
      intro heq
      apply hmErase.1
      exact Subtype.ext heq,
      m'.2⟩
  · rintro ⟨hmn, hxm⟩
    let m' : FanoPlanesThroughPoint x := ⟨m, hxm⟩
    have hm'n : m' ≠ n := by
      intro heq
      apply hmn
      exact congrArg Subtype.val heq
    exact Finset.mem_image.mpr
      ⟨m', Finset.mem_erase.mpr ⟨hm'n, Finset.mem_univ m'⟩, rfl⟩

/-- Exactly two other plane normals contain a fixed point of a selected Fano
plane. -/
theorem card_fanoOtherPlaneNormalsAtPoint
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) :
    (fanoOtherPlaneNormalsAtPoint x n).card = 2 := by
  unfold fanoOtherPlaneNormalsAtPoint
  have hinjective : Function.Injective
      (fun m : FanoPlanesThroughPoint x ↦ m.1) := by
    intro a b hab
    exact Subtype.ext hab
  rw [Finset.card_image_of_injective _ hinjective]
  rw [Finset.card_erase_of_mem (Finset.mem_univ n)]
  rw [Finset.card_univ, card_fanoPlanesThroughPoint]

namespace Cross

/-- The row-marked neighbors of `n`: if the local cross on `n` has a row direction `x` lying in
the plane `n`, the normals of the other two planes through `x`; otherwise the empty set.  These are
the planes whose overlap with `n` is blocked by the row direction of the local cross on `n`. -/
def fanoRowMarkedNeighbors {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (n : NonzeroVector 3) : Finset (NonzeroVector 3) :=
  match (localCross n).rowDirection? with
  | none => ∅
  | some x =>
      if hxn : x.1 ∈ fanoPlane n then
        fanoOtherPlaneNormalsAtPoint x
          (⟨n, hxn⟩ : FanoPlanesThroughPoint x)
      else
        ∅

/-- If the row direction of a local plane is an incident Fano point, its
marked-neighbor set is exactly the other two planes through that point. -/
theorem fanoRowMarkedNeighbors_eq_of_rowDirection_eq
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n x : NonzeroVector 3) (hxn : x.1 ∈ fanoPlane n)
    (hrow : (localCross n).rowDirection? = some x) :
    fanoRowMarkedNeighbors localCross n =
      fanoOtherPlaneNormalsAtPoint x
        (⟨n, hxn⟩ : FanoPlanesThroughPoint x) := by
  unfold fanoRowMarkedNeighbors
  rw [hrow]
  simp only [dite_eq_left hxn]

/-- Every local row mark blocks at most two other plane normals. -/
theorem card_fanoRowMarkedNeighbors_le_two
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n : NonzeroVector 3) :
    (fanoRowMarkedNeighbors localCross n).card ≤ 2 := by
  generalize hdirection : (localCross n).rowDirection? = direction
  cases direction with
  | none =>
      unfold fanoRowMarkedNeighbors
      rw [hdirection]
      simp
  | some x =>
    by_cases hxn : x.1 ∈ fanoPlane n
    · rw [fanoRowMarkedNeighbors_eq_of_rowDirection_eq
          localCross n x hxn hdirection]
      exact (card_fanoOtherPlaneNormalsAtPoint x
        (⟨n, hxn⟩ : FanoPlanesThroughPoint x)).le
    · unfold fanoRowMarkedNeighbors
      rw [hdirection]
      simp [hxn]

/-- If the row direction of the local cross on `n` is a point `x` common to the planes `n ≠ m`,
then `m` is a row-marked neighbor of `n`. -/
theorem mem_fanoRowMarkedNeighbors_of_rowDirection_eq
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n m x : NonzeroVector 3) (hnm : n ≠ m)
    (hxn : x.1 ∈ fanoPlane n) (hxm : x.1 ∈ fanoPlane m)
    (hrow : (localCross n).rowDirection? = some x) :
    m ∈ fanoRowMarkedNeighbors localCross n := by
  rw [fanoRowMarkedNeighbors_eq_of_rowDirection_eq
    localCross n x hxn hrow]
  exact (mem_fanoOtherPlaneNormalsAtPoint_iff x ⟨n, hxn⟩ m).mpr
    ⟨hnm.symm, hxm⟩

/-- Two distinct column-side planes (outside `fanoOffsetTypePlanes`) that are not
`FanoColumnConnected` are covered by one endpoint's row-marked neighbor set. -/
theorem rowMarkedNeighbor_cover_of_not_FanoColumnConnected
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n m : NonzeroVector 3) (hnm : n ≠ m)
    (hnOutside : n ∉ fanoOffsetTypePlanes localCross)
    (hmOutside : m ∉ fanoOffsetTypePlanes localCross)
    (hnotConnected : ¬FanoColumnConnected localCross n m) :
    m ∈ fanoRowMarkedNeighbors localCross n ∨
      n ∈ fanoRowMarkedNeighbors localCross m := by
  have hboundary :=
    rowAligned_at_fanoCommonPoint_of_not_FanoColumnConnected
      localCross n m hnm hnOutside hmOutside hnotConnected
  rcases hboundary with hnRow | hmRow
  · left
    exact mem_fanoRowMarkedNeighbors_of_rowDirection_eq
      localCross n m (fanoCommonPoint n m hnm) hnm
      (fanoCommonPoint_mem_left n m hnm)
      (fanoCommonPoint_mem_right n m hnm) hnRow
  · right
    exact mem_fanoRowMarkedNeighbors_of_rowDirection_eq
      localCross m n (fanoCommonPoint n m hnm) hnm.symm
      (fanoCommonPoint_mem_right n m hnm)
      (fanoCommonPoint_mem_left n m hnm) hmRow

end Cross

end
end Grassmann.BilinearForms
