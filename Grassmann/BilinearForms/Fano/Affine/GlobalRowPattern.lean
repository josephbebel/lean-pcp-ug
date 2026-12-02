import Grassmann.BilinearForms.Fano.Affine.ActiveRowPattern
import Grassmann.BilinearForms.Fano.PlanePairLine

/-!
# Global row normals in affine Fano-plane coordinates

A row functional `a ≠ 0` on `F₂³` restricts, through the chosen frame of each Fano plane `n`, to
a vector of `F₂²` (`fanoPlaneRestrictedRowNormal n a`). The restriction is zero exactly when
`n = a`. On every other plane it is nonzero, and the perpendicular of the restricted normal is
the common point of the planes `n` and `a`. So if the selected cross of plane `n` has the
restriction of `a` as row direction, its active points are all points of `n` except that common
point (`fanoAffineJointActivePoints_eq_erase_commonPoint_of_restrictedRowDirection`). This is the
pattern that a global row direction `a` produces on the local crosses.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The restriction `aᵀ U ∈ F₂²` of the ambient row functional `a` to the frame `U` of the Fano
plane `n`. -/
def fanoPlaneRestrictedRowNormal (n a : NonzeroVector 3) : Fin 2 → F2 :=
  rowReadout a.1 (fanoPlaneFrameMatrix n)

/-- Pairing with the restricted normal equals the ambient pairing with `a` after lifting through
the Fano-plane frame. -/
theorem dotProduct_fanoPlaneRestrictedRowNormal
    (n a : NonzeroVector 3) (d : Fin 2 → F2) :
    dotProduct (fanoPlaneRestrictedRowNormal n a) d =
      dotProduct a.1 (fanoPlaneCoordinateEmbedding n d) := by
  unfold fanoPlaneRestrictedRowNormal
  rw [dotProduct_comm]
  rw [dotProduct_rowReadout_eq_dotProduct_columnReadout]
  change dotProduct a.1 (twoRowVectorLift (fanoPlaneFrame n) d) = _
  rw [twoRowVectorLift_fanoPlaneFrame]

/-- The restriction of `n` to its own plane `n^⊥` is zero. -/
theorem fanoPlaneRestrictedRowNormal_self (n : NonzeroVector 3) :
    fanoPlaneRestrictedRowNormal n n = 0 := by
  funext i
  let d : Fin 2 → F2 := Pi.single i 1
  have hpair := dotProduct_fanoPlaneRestrictedRowNormal n n d
  have hmem : fanoPlaneCoordinateEmbedding n d ∈ fanoPlane n :=
    (fanoPlaneCoordinateEquiv n d).property
  have hzero : dotProduct n.1 (fanoPlaneCoordinateEmbedding n d) = 0 :=
    (mem_fanoPlane_iff n _).mp hmem
  rw [hzero] at hpair
  fin_cases i <;> simpa [dotProduct, d, Fin.sum_univ_two] using hpair

/-- For `n ≠ a`, the restriction of `a` to the plane `n` is nonzero. -/
theorem fanoPlaneRestrictedRowNormal_ne_zero
    (n a : NonzeroVector 3) (hna : n ≠ a) :
    fanoPlaneRestrictedRowNormal n a ≠ 0 := by
  obtain ⟨y, hy⟩ := fanoPairFunctional_surjective hna (0, 1)
  have hny := congrArg Prod.fst hy
  have hay := congrArg Prod.snd hy
  change dotProduct n.1 y = 0 at hny
  change dotProduct a.1 y = 1 at hay
  let yPlane : fanoPlane n := ⟨y, (mem_fanoPlane_iff n y).mpr hny⟩
  let d : Fin 2 → F2 := (fanoPlaneCoordinateEquiv n).symm yPlane
  have hd : fanoPlaneCoordinateEmbedding n d = y := by
    change ((fanoPlaneCoordinateEquiv n) d : Fin 3 → F2) = y
    simp [d, yPlane]
  intro hzero
  have hpair : dotProduct (fanoPlaneRestrictedRowNormal n a) d = 1 := by
    rw [dotProduct_fanoPlaneRestrictedRowNormal, hd, hay]
  rw [hzero] at hpair
  simp [dotProduct] at hpair

/-- The restriction of `a` to the plane `n` is zero iff `n = a`. -/
theorem fanoPlaneRestrictedRowNormal_eq_zero_iff
    (n a : NonzeroVector 3) :
    fanoPlaneRestrictedRowNormal n a = 0 ↔ n = a := by
  constructor
  · intro hzero
    by_contra hna
    exact fanoPlaneRestrictedRowNormal_ne_zero n a hna hzero
  · rintro rfl
    exact fanoPlaneRestrictedRowNormal_self n

/-- For `n ≠ a`, the restriction of `a` to the plane `n` as a nonzero vector of `F₂²`. -/
def fanoPlaneRestrictedRowDirection
    (n a : NonzeroVector 3) (hna : n ≠ a) : NonzeroVector 2 :=
  ⟨fanoPlaneRestrictedRowNormal n a,
    fanoPlaneRestrictedRowNormal_ne_zero n a hna⟩

/-- The point of the plane `n` corresponding to a local direction `d` is the image of `d` under
the coordinate inclusion. -/
theorem fanoPlanePointCoordinateEquiv_val
    (n : NonzeroVector 3) (d : NonzeroVector 2) :
    (fanoPlanePointCoordinateEquiv n d).1.1 =
      fanoPlaneCoordinateEmbedding n d.1 := by
  rfl

/-- For `n ≠ a`, the perpendicular of the restriction of `a` to the plane `n` corresponds to the
common point of the planes `n` and `a`. -/
theorem fanoPlanePointCoordinateEquiv_perpendicular_restrictedRowDirection
    (n a : NonzeroVector 3) (hna : n ≠ a) :
    (fanoPlanePointCoordinateEquiv n
      (perpendicularTwoVector
        (fanoPlaneRestrictedRowDirection n a hna))).1 =
      fanoPlaneCommonPoint n a hna := by
  apply eq_fanoPlaneCommonPoint_of_mem n a _ hna
  · exact (fanoPlanePointCoordinateEquiv n
      (perpendicularTwoVector
        (fanoPlaneRestrictedRowDirection n a hna))).2
  · apply (mem_fanoPlane_iff a _).mpr
    rw [fanoPlanePointCoordinateEquiv_val]
    rw [← dotProduct_fanoPlaneRestrictedRowNormal]
    exact dotProduct_perpendicularTwoVector
      (fanoPlaneRestrictedRowDirection n a hna)

/-- If the selected cross of plane `n` has as row direction the restriction of an ambient normal
`a ≠ n`, its active points are all points of `n` except the common point of `n` and `a`. -/
theorem fanoAffineJointActivePoints_eq_erase_commonPoint_of_restrictedRowDirection
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n a : NonzeroVector 3) (hna : n ≠ a)
    (hrow : (fanoAffineJointSelectedPlaneCross g localCross n).rowDirection? =
      some (fanoPlaneRestrictedRowDirection n a hna)) :
    fanoAffineJointActivePoints g localCross n =
      Finset.univ.erase
        ⟨fanoPlaneCommonPoint n a hna,
          fanoPlaneCommonPoint_mem_left n a hna⟩ := by
  rw [fanoAffineJointActivePoints_eq_erase_perpendicular
    g localCross n (fanoPlaneRestrictedRowDirection n a hna) hrow]
  have hpoint :
      fanoPlanePointCoordinateEquiv n
          (perpendicularTwoVector
            (fanoPlaneRestrictedRowDirection n a hna)) =
        ⟨fanoPlaneCommonPoint n a hna,
          fanoPlaneCommonPoint_mem_left n a hna⟩ := by
    apply Subtype.ext
    exact fanoPlanePointCoordinateEquiv_perpendicular_restrictedRowDirection
      n a hna
  rw [hpoint]

end
end Grassmann.BilinearForms
