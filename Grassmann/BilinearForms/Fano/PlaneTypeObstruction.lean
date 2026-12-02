import Grassmann.BilinearForms.Fano.UniformBranchPropagation

/-!
# The Fano plane-type obstruction

This file is part of the Fano-plane localization for three row coordinates.  When the average
conditional residual is below `1/84`, each local plane is either offset-like away from its possible
row direction (`FanoOffsetPlaneType`) or column-like there in one column direction
(`FanoColumnPlaneType`).  When in addition the average overlap disagreement is below `1/504`, an
offset plane and a column plane can meet only at a point that one of the two local crosses has as
its row direction.  The offset planes `fanoOffsetTypePlanes` and their complement, the column side,
therefore form a cut of the Fano incidence geometry in which every crossing incidence is marked as
row-aligned by an endpoint (`fanoOffsetTypePlanes_column_and_rowAligned_cut`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- The local cross on plane `n` is on the offset (constant-like) branch at scale `1/4` at every
point of the plane other than its row direction. -/
def FanoOffsetPlaneType {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (n : NonzeroVector 3) : Prop :=
  ∀ x : FanoPlanePoint n,
    (localCross n).rowDirection? ≠ some x.1 →
      conditionalOffsetBranch (localCross n) x.1 (1 / 4)

/-- The local cross on plane `n` is on the column branch at scale `1/4` with one fixed direction
`v` at every point of the plane other than its row direction. -/
def FanoColumnPlaneType {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (n : NonzeroVector 3) (v : NonzeroVector q) : Prop :=
  ∀ x : FanoPlanePoint n,
    (localCross n).rowDirection? ≠ some x.1 →
      conditionalColumnBranch (localCross n) x.1 (1 / 4) v

/-- Under the residual bounds `< 1/84` and `< 1/504`, if `n` is an offset-type plane and `m` a
column-type plane through a common point `x`, then `x` is the row direction of the local cross on
`n` or on `m`. -/
theorem rowAligned_at_commonPoint_of_offsetPlane_of_columnPlane
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (n m x : NonzeroVector 3) (hnx : x.1 ∈ fanoPlane n)
    (hmx : x.1 ∈ fanoPlane m) (v : NonzeroVector q)
    (hnOffset : FanoOffsetPlaneType localCross n)
    (hmColumn : FanoColumnPlaneType localCross m v) :
    (localCross n).rowDirection? = some x ∨
      (localCross m).rowDirection? = some x := by
  by_contra hnotAligned
  rw [not_or] at hnotAligned
  have hnNotAligned : (localCross n).rowDirection? ≠ some x :=
    hnotAligned.1
  have hmNotAligned : (localCross m).rowDirection? ≠ some x :=
    hnotAligned.2
  have hnOffsetAtX := hnOffset (⟨x, hnx⟩ : FanoPlanePoint n) hnNotAligned
  have hmColumnAtX := hmColumn (⟨x, hmx⟩ : FanoPlanePoint m) hmNotAligned
  have hmatch := uniform_quarterBranches_match
    localCross hresidual hoverlap x
      (⟨n, hnx⟩ : FanoPlanesThroughPoint x)
      (⟨m, hmx⟩ : FanoPlanesThroughPoint x)
      hnNotAligned hmNotAligned
  rcases hmatch with
    ⟨hnOffsetAtX', hmOffsetAtX, hlabels⟩ |
      ⟨w, hnColumnAtX, hmColumnAtX'⟩
  · exact not_offsetBranch_and_columnBranch
      (localCross m) x (1 / 4) (by norm_num)
      hmOffsetAtX ⟨v, hmColumnAtX⟩
  · exact not_offsetBranch_and_columnBranch
      (localCross n) x (1 / 4) (by norm_num)
      hnOffsetAtX ⟨w, hnColumnAtX⟩

/-- Under the residual bounds `< 1/84` and `< 1/504`, two column-type planes through a point `x`
that is the row direction of neither local cross have the same column direction. -/
theorem columnDirections_eq_of_commonPoint_not_rowAligned
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (n m x : NonzeroVector 3) (hnx : x.1 ∈ fanoPlane n)
    (hmx : x.1 ∈ fanoPlane m) (v w : NonzeroVector q)
    (hnColumn : FanoColumnPlaneType localCross n v)
    (hmColumn : FanoColumnPlaneType localCross m w)
    (hnNotAligned : (localCross n).rowDirection? ≠ some x)
    (hmNotAligned : (localCross m).rowDirection? ≠ some x) :
    v = w := by
  have hnColumnAtX := hnColumn
    (⟨x, hnx⟩ : FanoPlanePoint n) hnNotAligned
  have hmColumnAtX := hmColumn
    (⟨x, hmx⟩ : FanoPlanePoint m) hmNotAligned
  have hmatch := uniform_quarterBranches_match
    localCross hresidual hoverlap x
      (⟨n, hnx⟩ : FanoPlanesThroughPoint x)
      (⟨m, hmx⟩ : FanoPlanesThroughPoint x)
      hnNotAligned hmNotAligned
  rcases hmatch with
    ⟨hnOffsetAtX, hmOffsetAtX, hlabels⟩ |
      ⟨u, hnColumnAtX', hmColumnAtX'⟩
  · exact False.elim (not_offsetBranch_and_columnBranch
      (localCross n) x (1 / 4) (by norm_num)
      hnOffsetAtX ⟨v, hnColumnAtX⟩)
  · have hvu := conditionalColumnBranch_direction_eq
      (localCross n) x x (1 / 4) v u hnColumnAtX hnColumnAtX'
    have hwu := conditionalColumnBranch_direction_eq
      (localCross m) x x (1 / 4) w u hmColumnAtX hmColumnAtX'
    exact hvu.trans hwu.symm

/-- The planes classified as offset-like.  The complement is the column side
of the marked Fano cut. -/
def fanoOffsetTypePlanes {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) : Finset (NonzeroVector 3) :=
  Finset.univ.filter (FanoOffsetPlaneType localCross)

/-- The marked cut: under the residual bounds `< 1/84` and `< 1/504`, every plane outside
`fanoOffsetTypePlanes` is column-type in some direction `v`, and at every common point `x` of an
offset-type plane and a column-side plane, `x` is the row direction of one of the two local crosses.
-/
theorem fanoOffsetTypePlanes_column_and_rowAligned_cut
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504) :
    (∀ m : NonzeroVector 3, m ∉ fanoOffsetTypePlanes localCross →
      ∃ v : NonzeroVector q, FanoColumnPlaneType localCross m v) ∧
    ∀ n m x : NonzeroVector 3,
      n ∈ fanoOffsetTypePlanes localCross →
      m ∉ fanoOffsetTypePlanes localCross →
      x.1 ∈ fanoPlane n → x.1 ∈ fanoPlane m →
      (localCross n).rowDirection? = some x ∨
        (localCross m).rowDirection? = some x := by
  constructor
  · intro m hm
    have hmNotOffset : ¬FanoOffsetPlaneType localCross m := by
      simpa [fanoOffsetTypePlanes] using hm
    rcases uniform_quarterResidual_localCross_planeDichotomy
        localCross hresidual m with hmOffset | ⟨v, hmColumn⟩
    · exact False.elim (hmNotOffset hmOffset)
    · exact ⟨v, hmColumn⟩
  · intro n m x hn hm hnx hmx
    have hnOffset : FanoOffsetPlaneType localCross n := by
      simpa [fanoOffsetTypePlanes] using hn
    obtain ⟨v, hmColumn⟩ :=
      (uniform_quarterResidual_localCross_planeDichotomy
        localCross hresidual m).resolve_left (by
          intro hmOffset
          apply hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, hmOffset⟩)
    exact rowAligned_at_commonPoint_of_offsetPlane_of_columnPlane
      localCross hresidual hoverlap n m x hnx hmx v hnOffset hmColumn

end Cross

end
end Grassmann.BilinearForms
