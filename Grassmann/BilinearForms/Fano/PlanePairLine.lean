import Grassmann.BilinearForms.Fano.PlaneIncidence

/-!
# The common affine line of two distinct Fano planes

Two distinct binary planes in three dimensions meet in the scalar line of one
canonical nonzero Fano point.  This file states that incidence theorem as an
explicit two-point equivalence, for reindexing affine patch disagreements.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

noncomputable instance (n m : NonzeroVector 3) :
    Fintype ↥(fanoPlane n ⊓ fanoPlane m) := by
  classical
  exact Subtype.fintype _

/-- The unique nonzero ambient point shared by two distinct Fano planes. -/
def fanoPlaneCommonPoint (n m : NonzeroVector 3) (hnm : n ≠ m) :
    NonzeroVector 3 :=
  ⟨Classical.choose (existsUnique_mem_fanoPlane_and_ne_zero n m hnm).exists,
    (Classical.choose_spec
      (existsUnique_mem_fanoPlane_and_ne_zero n m hnm).exists).1⟩

/-- The canonical common point lies in the first plane. -/
theorem fanoPlaneCommonPoint_mem_left (n m : NonzeroVector 3) (hnm : n ≠ m) :
    (fanoPlaneCommonPoint n m hnm).1 ∈ fanoPlane n := by
  exact (Classical.choose_spec
    (existsUnique_mem_fanoPlane_and_ne_zero n m hnm).exists).2.1

/-- The canonical common point lies in the second plane. -/
theorem fanoPlaneCommonPoint_mem_right (n m : NonzeroVector 3) (hnm : n ≠ m) :
    (fanoPlaneCommonPoint n m hnm).1 ∈ fanoPlane m := by
  exact (Classical.choose_spec
    (existsUnique_mem_fanoPlane_and_ne_zero n m hnm).exists).2.2

/-- Every nonzero point in both planes is their canonical common point. -/
theorem eq_fanoPlaneCommonPoint_of_mem
    (n m x : NonzeroVector 3) (hnm : n ≠ m)
    (hxn : x.1 ∈ fanoPlane n) (hxm : x.1 ∈ fanoPlane m) :
    x = fanoPlaneCommonPoint n m hnm := by
  apply Subtype.ext
  exact (existsUnique_mem_fanoPlane_and_ne_zero n m hnm).unique
    ⟨x.2, hxn, hxm⟩
    ⟨(fanoPlaneCommonPoint n m hnm).2,
      fanoPlaneCommonPoint_mem_left n m hnm,
      fanoPlaneCommonPoint_mem_right n m hnm⟩

/-- Scalar multiplication by the canonical common point identifies `F2`
with the full intersection line of two distinct Fano planes. -/
def fanoPlanePairLineEquiv (n m : NonzeroVector 3) (hnm : n ≠ m) :
    F2 ≃ ↥(fanoPlane n ⊓ fanoPlane m) where
  toFun b :=
    ⟨b • (fanoPlaneCommonPoint n m hnm).1,
      ⟨(fanoPlane n).smul_mem b (fanoPlaneCommonPoint_mem_left n m hnm),
        (fanoPlane m).smul_mem b (fanoPlaneCommonPoint_mem_right n m hnm)⟩⟩
  invFun y := if y.1 = 0 then 0 else 1
  left_inv b := by
    rcases f2_eq_zero_or_one b with rfl | rfl
    · simp
    · simp [(fanoPlaneCommonPoint n m hnm).2]
  right_inv y := by
    by_cases hy : y.1 = 0
    · apply Subtype.ext
      simp [hy]
    · let point : NonzeroVector 3 := ⟨y.1, hy⟩
      have hpoint : point = fanoPlaneCommonPoint n m hnm := by
        apply eq_fanoPlaneCommonPoint_of_mem n m point hnm
        · exact y.2.1
        · exact y.2.2
      apply Subtype.ext
      simp only [hy, ite_false, one_smul]
      exact (congrArg Subtype.val hpoint).symm

/-- The explicit coordinate formula for the pair-line equivalence. -/
@[simp] theorem fanoPlanePairLineEquiv_apply
    (n m : NonzeroVector 3) (hnm : n ≠ m) (b : F2) :
    (fanoPlanePairLineEquiv n m hnm b).1 =
      b • (fanoPlaneCommonPoint n m hnm).1 := by
  rfl

/-- The full intersection of two distinct Fano planes has exactly two ambient
points: zero and their canonical nonzero common point. -/
theorem card_fanoPlanePairLine (n m : NonzeroVector 3) (hnm : n ≠ m) :
    Fintype.card ↥(fanoPlane n ⊓ fanoPlane m) = 2 := by
  have hcard := Fintype.card_congr (fanoPlanePairLineEquiv n m hnm)
  rw [← hcard]
  norm_num

/-- Binary coordinate of an ambient point on a distinct-plane intersection:
zero has coordinate zero and the unique nonzero point has coordinate one. -/
def fanoPlanePairScalarCoordinate (y : Fin 3 → F2) : F2 :=
  if y = 0 then 0 else 1

/-- A common ambient point is recovered exactly from its binary scalar
coordinate and the canonical common point. -/
theorem eq_scalar_smul_fanoPlaneCommonPoint_of_mem
    (n m : NonzeroVector 3) (hnm : n ≠ m) (y : Fin 3 → F2)
    (hyn : y ∈ fanoPlane n) (hym : y ∈ fanoPlane m) :
    y = fanoPlanePairScalarCoordinate y • (fanoPlaneCommonPoint n m hnm).1 := by
  by_cases hy : y = 0
  · simp [fanoPlanePairScalarCoordinate, hy]
  · let point : NonzeroVector 3 := ⟨y, hy⟩
    have hpoint : point = fanoPlaneCommonPoint n m hnm :=
      eq_fanoPlaneCommonPoint_of_mem n m point hnm hyn hym
    simp only [fanoPlanePairScalarCoordinate, hy, ite_false, one_smul]
    exact congrArg Subtype.val hpoint

/-- The scalar-line point viewed in the first Fano plane. -/
def fanoPlanePairLinePointLeft
    (n m : NonzeroVector 3) (hnm : n ≠ m) (b : F2) : fanoPlane n :=
  ⟨b • (fanoPlaneCommonPoint n m hnm).1,
    (fanoPlane n).smul_mem b (fanoPlaneCommonPoint_mem_left n m hnm)⟩

/-- The scalar-line point viewed in the second Fano plane. -/
def fanoPlanePairLinePointRight
    (n m : NonzeroVector 3) (hnm : n ≠ m) (b : F2) : fanoPlane m :=
  ⟨b • (fanoPlaneCommonPoint n m hnm).1,
    (fanoPlane m).smul_mem b (fanoPlaneCommonPoint_mem_right n m hnm)⟩

end
end Grassmann.BilinearForms
