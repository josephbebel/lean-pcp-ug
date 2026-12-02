import Grassmann.BilinearForms.Fano.MarkedCut.ComponentRepresentatives

/-!
# Zero, one, or two Fano column components

Let `s` be a family of column-side planes (outside `fanoOffsetTypePlanes`) such that every
column-side plane is `FanoColumnConnected` to a member of `s`.  This file describes the column side
when `s` has zero, one, or two elements: if `s` is empty every plane is offset-type; if `s = {n}`
all column-side planes are column planes in one common direction; if `s = {n, a}` with `n` and `a`
not connected, every column-side plane is connected to `n` or to `a` and shares its direction, and
the common point of `n` and `a` is the row direction of one of the two local crosses.  The last two
statements assume the residual bounds `< 1/84` and `< 1/504`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- If a representative family meeting every column component is empty, then
there are no column-side planes: every Fano plane is offset-type. -/
theorem all_offsetType_of_componentRepresentatives_eq_empty
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (s : Finset (NonzeroVector 3))
    (hcover : ∀ n, n ∉ fanoOffsetTypePlanes localCross →
      ∃ m ∈ s, FanoColumnConnected localCross n m)
    (hs : s = ∅) :
    ∀ n, n ∈ fanoOffsetTypePlanes localCross := by
  intro n
  by_contra hnOutside
  obtain ⟨m, hm, _⟩ := hcover n hnOutside
  rw [hs] at hm
  simp at hm

/-- If the average conditional residual is below `1/84`, the average overlap disagreement is
below `1/504`, and a single column-side plane `n` is connected to every column-side plane, then
there is a direction `v` such that every column-side plane (including `n`) is a column plane in
direction `v`. -/
theorem exists_common_columnDirection_of_componentRepresentatives_eq_singleton
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ m ∈ s, m ∉ fanoOffsetTypePlanes localCross)
    (hcover : ∀ m, m ∉ fanoOffsetTypePlanes localCross →
      ∃ r ∈ s, FanoColumnConnected localCross m r)
    (n : NonzeroVector 3) (hs : s = {n}) :
    ∃ v : NonzeroVector q,
      FanoColumnPlaneType localCross n v ∧
        ∀ m, m ∉ fanoOffsetTypePlanes localCross →
          FanoColumnPlaneType localCross m v := by
  have hnMem : n ∈ s := by
    rw [hs]
    simp
  have hnOutside := houtside n hnMem
  have hcolumn :=
    (fanoOffsetTypePlanes_column_and_rowAligned_cut
      localCross hresidual hoverlap).1
  obtain ⟨v, hnColumn⟩ := hcolumn n hnOutside
  refine ⟨v, hnColumn, ?_⟩
  intro m hmOutside
  obtain ⟨r, hr, hmrConnected⟩ := hcover m hmOutside
  have hrEq : r = n := by
    rw [hs] at hr
    simpa using hr
  subst r
  obtain ⟨w, hmColumn⟩ := hcolumn m hmOutside
  have hwv := columnDirections_eq_of_FanoColumnConnected
    localCross hresidual hoverlap m n w v hmrConnected hmColumn hnColumn
  subst w
  exact hmColumn

/-- Under the same residual bounds, if `s = {n, a}` consists of two non-connected column-side
planes and every column-side plane is connected to `n` or `a`, then there are directions `vN`, `vA`
such that `n` and `a` are column planes in these directions, the common point
`fanoCommonPoint n a hna` is the row direction of the local cross on `n` or on `a`, and every
column-side plane is connected to `n` with direction `vN` or connected to `a` with direction `vA`.
-/
theorem exists_two_columnDirections_of_componentRepresentatives_eq_pair
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hresidual : fanoAverageConditionalResidual localCross < (1 : ℝ) / 84)
    (hoverlap :
      fanoLocalCrossAverageOverlapDisagreement localCross < (1 : ℝ) / 504)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ m ∈ s, m ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ m ∈ s, ∀ r ∈ s, m ≠ r →
      ¬FanoColumnConnected localCross m r)
    (hcover : ∀ m, m ∉ fanoOffsetTypePlanes localCross →
      ∃ r ∈ s, FanoColumnConnected localCross m r)
    (n a : NonzeroVector 3) (hna : n ≠ a) (hs : s = {n, a}) :
    ∃ vN vA : NonzeroVector q,
      FanoColumnPlaneType localCross n vN ∧
        FanoColumnPlaneType localCross a vA ∧
        ((localCross n).rowDirection? = some (fanoCommonPoint n a hna) ∨
          (localCross a).rowDirection? = some (fanoCommonPoint n a hna)) ∧
        ∀ m, m ∉ fanoOffsetTypePlanes localCross →
          (FanoColumnConnected localCross m n ∧
            FanoColumnPlaneType localCross m vN) ∨
          (FanoColumnConnected localCross m a ∧
            FanoColumnPlaneType localCross m vA) := by
  have hnMem : n ∈ s := by
    rw [hs]
    simp
  have haMem : a ∈ s := by
    rw [hs]
    simp
  have hnOutside := houtside n hnMem
  have haOutside := houtside a haMem
  have hnaDisconnected := hdisconnected n hnMem a haMem hna
  have hcolumn :=
    (fanoOffsetTypePlanes_column_and_rowAligned_cut
      localCross hresidual hoverlap).1
  obtain ⟨vN, hnColumn⟩ := hcolumn n hnOutside
  obtain ⟨vA, haColumn⟩ := hcolumn a haOutside
  have hboundary := rowAligned_at_fanoCommonPoint_of_not_FanoColumnConnected
    localCross n a hna hnOutside haOutside hnaDisconnected
  refine ⟨vN, vA, hnColumn, haColumn, hboundary, ?_⟩
  intro m hmOutside
  obtain ⟨r, hr, hmrConnected⟩ := hcover m hmOutside
  rw [hs] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  obtain ⟨w, hmColumn⟩ := hcolumn m hmOutside
  rcases hr with hr | hr
  · left
    subst r
    refine ⟨hmrConnected, ?_⟩
    have hwv := columnDirections_eq_of_FanoColumnConnected
      localCross hresidual hoverlap m n w vN
        hmrConnected hmColumn hnColumn
    subst w
    exact hmColumn
  · right
    subst r
    refine ⟨hmrConnected, ?_⟩
    have hwv := columnDirections_eq_of_FanoColumnConnected
      localCross hresidual hoverlap m a w vA
        hmrConnected hmColumn haColumn
    subst w
    exact hmColumn

end Cross

end
end Grassmann.BilinearForms
