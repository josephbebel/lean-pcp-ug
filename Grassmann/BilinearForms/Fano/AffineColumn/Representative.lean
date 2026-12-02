import Grassmann.BilinearForms.Fano.AffineColumn.Patch

/-!
# Representatives of affine Fano column components

The close-overlap column component rooted at a selected plane (`fanoAffineJointColumnComponent`)
is a nonempty set of at most seven Fano planes. If the root stores a column direction, every
member stores the same direction; in particular a column-type root gives one direction shared by
its whole component
(`FanoAffineJointColumnPlane.exists_commonStoredDirection_on_component`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The close-overlap column component of a Fano plane `root`: the planes reachable from `root`
by close column adjacency edges (`FanoAffineJointColumnConnected`). -/
def fanoAffineJointColumnComponent {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3) : Finset (NonzeroVector 3) :=
  Finset.univ.filter (fun n ↦
    FanoAffineJointColumnConnected g localCross root n)

/-- Membership in the rooted component is exactly close-overlap
connectivity. -/
theorem mem_fanoAffineJointColumnComponent_iff {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root n : NonzeroVector 3) :
    n ∈ fanoAffineJointColumnComponent g localCross root ↔
      FanoAffineJointColumnConnected g localCross root n := by
  simp [fanoAffineJointColumnComponent]

/-- The root belongs to its own affine column component. -/
theorem root_mem_fanoAffineJointColumnComponent {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3) :
    root ∈ fanoAffineJointColumnComponent g localCross root := by
  rw [mem_fanoAffineJointColumnComponent_iff]
  exact Relation.ReflTransGen.refl

/-- Every rooted affine column component is nonempty. -/
theorem fanoAffineJointColumnComponent_nonempty {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3) :
    (fanoAffineJointColumnComponent g localCross root).Nonempty :=
  ⟨root, root_mem_fanoAffineJointColumnComponent g localCross root⟩

/-- Every affine column component contains at most the seven Fano planes. -/
theorem card_fanoAffineJointColumnComponent_le_seven {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3) :
    (fanoAffineJointColumnComponent g localCross root).card ≤ 7 := by
  calc
    (fanoAffineJointColumnComponent g localCross root).card ≤
        (Finset.univ : Finset (NonzeroVector 3)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = 7 := by
      rw [Finset.card_univ, card_nonzeroVector_three]

/-- The root's stored optional column direction propagates to every member
of its close-overlap component. -/
theorem storedColumnDirection_eq_on_fanoAffineJointColumnComponent {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3) (v : NonzeroVector q)
    (hrootDirection :
      (fanoAffineJointSelectedPlaneCross g localCross root).columnDirection? = some v) :
    ∀ n ∈ fanoAffineJointColumnComponent g localCross root,
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v := by
  intro n hn
  exact storedColumnDirection_eq_of_FanoAffineJointColumnConnected
    g localCross v (mem_fanoAffineJointColumnComponent_iff g localCross root n |>.mp hn)
      hrootDirection

/-- A column-type root stores a nonzero column direction `v` that every plane of its
close-overlap component also stores. -/
theorem FanoAffineJointColumnPlane.exists_commonStoredDirection_on_component
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3)
    (hroot : FanoAffineJointColumnPlane g localCross root) :
    ∃ v : NonzeroVector q, ∀ n ∈ fanoAffineJointColumnComponent g localCross root,
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v := by
  obtain ⟨v, hrootDirection⟩ :=
    hroot.exists_storedColumnDirection g localCross root
  exact ⟨v, storedColumnDirection_eq_on_fanoAffineJointColumnComponent
    g localCross root v hrootDirection⟩

end
end Grassmann.BilinearForms
