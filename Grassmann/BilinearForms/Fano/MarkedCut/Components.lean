import Grassmann.BilinearForms.Fano.PlaneTypeObstruction

/-!
# Column directions on connected Fano components

On the column side of the marked Fano cut (the planes outside `fanoOffsetTypePlanes`), two planes
are adjacent when they share a point that is the row direction of neither local cross
(`fanoUnblockedColumnAdjacency`), and `FanoColumnConnected` is the reflexive-transitive closure of
this relation. Under the residual and overlap bounds, adjacent planes have the same column
direction (`columnDirections_eq_of_commonPoint_not_rowAligned`), so by induction along paths every
component has one column direction (`Cross.columnDirections_eq_of_FanoColumnConnected`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- A plane has at most one column type: if it has column types `v` and `w`, then `v = w`. -/
theorem FanoColumnPlaneType_direction_eq
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (n : NonzeroVector 3) (v w : NonzeroVector q)
    (hv : FanoColumnPlaneType localCross n v)
    (hw : FanoColumnPlaneType localCross n w) :
    v = w := by
  have hcard := two_le_card_fanoNonRowAlignedPoints (localCross n) n
  have hnonempty : (localCross n).fanoNonRowAlignedPoints n ≠ ∅ := by
    intro hempty
    rw [hempty] at hcard
    simp at hcard
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hnonempty
  have hxNotAligned : (localCross n).rowDirection? ≠ some x.1 := by
    simpa [fanoNonRowAlignedPoints] using hx
  exact conditionalColumnBranch_direction_eq
    (localCross n) x.1 x.1 (1 / 4) v w
    (hv x hxNotAligned) (hw x hxNotAligned)

/-- Two planes on the column side of the marked cut are adjacent when they
share a Fano point that is the row direction of neither of their local crosses. -/
def fanoUnblockedColumnAdjacency {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (n m : NonzeroVector 3) : Prop :=
  n ∉ fanoOffsetTypePlanes localCross ∧
    m ∉ fanoOffsetTypePlanes localCross ∧
    ∃ x : NonzeroVector 3,
      x.1 ∈ fanoPlane n ∧ x.1 ∈ fanoPlane m ∧
        (localCross n).rowDirection? ≠ some x ∧
          (localCross m).rowDirection? ≠ some x

/-- Unblocked column adjacency is symmetric. -/
theorem fanoUnblockedColumnAdjacency_symm
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    {n m : NonzeroVector 3}
    (h : fanoUnblockedColumnAdjacency localCross n m) :
    fanoUnblockedColumnAdjacency localCross m n := by
  rcases h with ⟨hn, hm, x, hxn, hxm, hnNotAligned, hmNotAligned⟩
  exact ⟨hm, hn, x, hxm, hxn, hmNotAligned, hnNotAligned⟩

/-- The reflexive-transitive closure of `fanoUnblockedColumnAdjacency`. -/
def FanoColumnConnected {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (n m : NonzeroVector 3) : Prop :=
  Relation.ReflTransGen (fanoUnblockedColumnAdjacency localCross) n m

/-- Connectivity through unblocked column adjacencies is symmetric. -/
theorem FanoColumnConnected.symm
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    {n m : NonzeroVector 3} (h : FanoColumnConnected localCross n m) :
    FanoColumnConnected localCross m n := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpath hedge ih =>
      exact Relation.ReflTransGen.head
        (fanoUnblockedColumnAdjacency_symm localCross hedge) ih

/-- Under the residual bound `< 1/84` and the overlap bound `< 1/504`, two `FanoColumnConnected`
planes of column types `v` and `w` have `v = w`. The proof is by induction along the path, using
`columnDirections_eq_of_commonPoint_not_rowAligned` for each edge. -/
theorem columnDirections_eq_of_FanoColumnConnected
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (n m : NonzeroVector 3) (v w : NonzeroVector q)
    (hconnected : FanoColumnConnected localCross n m)
    (hnColumn : FanoColumnPlaneType localCross n v)
    (hmColumn : FanoColumnPlaneType localCross m w) :
    v = w := by
  have hcolumn :=
    (fanoOffsetTypePlanes_column_and_rowAligned_cut
      localCross hresidual hoverlap).1
  revert v
  refine Relation.ReflTransGen.head_induction_on hconnected ?_ ?_
  · intro v hv
    exact FanoColumnPlaneType_direction_eq localCross m v w hv hmColumn
  · intro a c hac hcm ih v hv
    rcases hac with
      ⟨haOutside, hcOutside, x, hxa, hxc, haNotAligned, hcNotAligned⟩
    obtain ⟨u, hcColumn⟩ := hcolumn c hcOutside
    have hvu := columnDirections_eq_of_commonPoint_not_rowAligned
      localCross hresidual hoverlap a c x hxa hxc v u
      hv hcColumn haNotAligned hcNotAligned
    exact hvu.trans (ih u hcColumn)

end Cross

end
end Grassmann.BilinearForms
