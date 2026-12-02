import Grassmann.BilinearForms.Fano.Affine.JointPlaneCrossStructure

/-!
# Exact active-row patterns on affine Fano planes

For a nonzero `u ∈ F₂²`, exactly two of the three nonzero directions `d` satisfy `⟨u, d⟩ = 1`:
all except the perpendicular of `u`. Transporting this through the coordinate bijection
`fanoPlanePointCoordinateEquiv`, the active points of a jointly selected plane cross with row
direction `u` are all points of the plane except the one corresponding to the perpendicular of
`u`, and a cross without row direction has no active point
(`fanoAffineJointActivePoints_exact_pattern`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- For nonzero `u, d ∈ F₂²`, `⟨u, d⟩ = 1` iff `d` is not the perpendicular of `u`. -/
theorem dotProduct_eq_one_iff_ne_perpendicularTwoVector
    (u d : NonzeroVector 2) :
    dotProduct u.1 d.1 = 1 ↔ d ≠ perpendicularTwoVector u := by
  rcases twoRow_nonzeroVector_classification u with rfl | rfl | rfl <;>
    rcases twoRow_nonzeroVector_classification d with rfl | rfl | rfl <;>
    decide

/-- If a two-row cross has row direction `u`, its affine row line in direction `d` is active iff
`d` is not the perpendicular of `u`. -/
theorem Cross.affineRowLineActive_iff_ne_perpendicular_of_rowDirection
    {q : ℕ} (G : Cross 2 q) (u d : NonzeroVector 2)
    (hrow : G.rowDirection? = some u) :
    G.AffineRowLineActive d ↔ d ≠ perpendicularTwoVector u := by
  constructor
  · rintro ⟨w, hw, hpair⟩
    have hwu : w = u := Option.some.inj (hw.symm.trans hrow)
    subst w
    exact (dotProduct_eq_one_iff_ne_perpendicularTwoVector u d).mp hpair
  · intro hne
    refine ⟨u, hrow, ?_⟩
    exact (dotProduct_eq_one_iff_ne_perpendicularTwoVector u d).mpr hne

/-- If the selected cross of plane `n` has row direction `u`, its active points are all three
points of the plane except the one corresponding to the perpendicular of `u`. -/
theorem fanoAffineJointActivePoints_eq_erase_perpendicular
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (u : NonzeroVector 2)
    (hrow : (fanoAffineJointSelectedPlaneCross g localCross n).rowDirection? =
      some u) :
    fanoAffineJointActivePoints g localCross n =
      Finset.univ.erase
        (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u)) := by
  ext x
  rw [Finset.mem_erase]
  simp only [fanoAffineJointActivePoints, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rw [Cross.affineRowLineActive_iff_ne_perpendicular_of_rowDirection
    (hrow := hrow)]
  constructor
  · intro hcoordinate
    refine ⟨?_, trivial⟩
    intro hx
    apply hcoordinate
    rw [hx]
    exact (fanoPlanePointCoordinateEquiv n).left_inv
      (perpendicularTwoVector u)
  · rintro ⟨hx, _⟩ hcoordinate
    apply hx
    calc
      x = fanoPlanePointCoordinateEquiv n
          (fanoPlanePointCoordinate n x) :=
        ((fanoPlanePointCoordinateEquiv n).right_inv x).symm
      _ = fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u) := by
        rw [hcoordinate]

/-- If the selected cross of a plane has a row direction, exactly two of the three points of the
plane are active. -/
theorem card_fanoAffineJointActivePoints_eq_two_of_rowDirection
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (u : NonzeroVector 2)
    (hrow : (fanoAffineJointSelectedPlaneCross g localCross n).rowDirection? =
      some u) :
    (fanoAffineJointActivePoints g localCross n).card = 2 := by
  rw [fanoAffineJointActivePoints_eq_erase_perpendicular
    g localCross n u hrow]
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
  rw [Finset.card_univ, card_fanoPlanePoint]

/-- If the selected cross of a plane has no row direction, no point of the plane is active. -/
theorem fanoAffineJointActivePoints_eq_empty_of_rowDirection_eq_none
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3)
    (hrow : (fanoAffineJointSelectedPlaneCross g localCross n).rowDirection? =
      none) :
    fanoAffineJointActivePoints g localCross n = ∅ := by
  ext x
  constructor
  · intro hx
    have hactive := (Finset.mem_filter.mp hx).2
    rcases hactive with ⟨u, hu, _⟩
    rw [hrow] at hu
    cases hu
  · intro hx
    simp at hx

/-- Dichotomy for a jointly selected plane cross: either it has no row direction and no active
point, or it has a row direction `u` and its active points are all points except the one
corresponding to the perpendicular of `u`. -/
theorem fanoAffineJointActivePoints_exact_pattern
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    (fanoAffineJointActivePoints g localCross n = ∅ ∧
        (fanoAffineJointSelectedPlaneCross g localCross n).rowDirection? = none) ∨
      ∃ u : NonzeroVector 2,
        (fanoAffineJointSelectedPlaneCross g localCross n).rowDirection? = some u ∧
        fanoAffineJointActivePoints g localCross n =
          Finset.univ.erase
            (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u)) := by
  cases hrow :
      (fanoAffineJointSelectedPlaneCross g localCross n).rowDirection? with
  | none =>
      left
      exact ⟨fanoAffineJointActivePoints_eq_empty_of_rowDirection_eq_none
        g localCross n hrow, rfl⟩
  | some u =>
      right
      exact ⟨u, rfl,
        fanoAffineJointActivePoints_eq_erase_perpendicular
          g localCross n u hrow⟩

end
end Grassmann.BilinearForms
