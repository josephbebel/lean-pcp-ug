import PCP.DHK.BLR.Plane.LocalLower

/-!
# Projective directions in the BLR parameter plane

Homogeneous folded words on `F²`, as they occur in the analysis of the Blum–Luby–Rubinfeld
(BLR) test, are determined by their values on projective directions. This file gives a
coordinate model for those directions, the finite slopes and the vertical direction, and the
decomposition of `F²` into the origin and the nonzero multiples of direction representatives
(`planeParamZeroOrDirectionUnitEquiv`).
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} [Field F]

/-- Projective directions in the BLR parameter plane: `some a` is the line of slope `a`, and
`none` is the vertical line. -/
abbrev PlaneDirection (F : Type*) := Option F

/-- The affine-slope direction representative `(1,a)`. -/
def slopePoint (a : F) : HadPlaneParam F :=
  fun i => if i = 0 then 1 else a

/-- The vertical direction representative `(0,1)`. -/
def verticalPoint : HadPlaneParam F :=
  fun i => if i = 0 then 0 else 1

/-- Canonical representative of a projective direction. -/
def PlaneDirection.point : PlaneDirection F → HadPlaneParam F
  | none => verticalPoint
  | some a => slopePoint a

@[simp]
theorem slopePoint_zero (a : F) : slopePoint a 0 = 1 := by
  simp [slopePoint]

@[simp]
theorem slopePoint_one (a : F) : slopePoint a 1 = a := by
  simp [slopePoint]

@[simp]
theorem verticalPoint_zero : (verticalPoint (F := F)) 0 = 0 := by
  simp [verticalPoint]

@[simp]
theorem verticalPoint_one : (verticalPoint (F := F)) 1 = 1 := by
  simp [verticalPoint]

theorem PlaneDirection.point_ne_zero (d : PlaneDirection F) :
    PlaneDirection.point d ≠ 0 := by
  cases d with
  | none =>
      intro h
      have h1 := congrFun h 1
      simp [PlaneDirection.point] at h1
  | some a =>
      intro h
      have h0 := congrFun h 0
      simp [PlaneDirection.point] at h0

omit [Field F] in
theorem planeParam_ext {x y : HadPlaneParam F}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem planeParam_eq_zero_of_coords_zero {x : HadPlaneParam F}
    (h0 : x 0 = 0) (h1 : x 1 = 0) : x = 0 :=
  planeParam_ext h0 h1

theorem planeParam_decompose_slope {x : HadPlaneParam F} (h0 : x 0 ≠ 0) :
    x = x 0 • slopePoint (x 1 / x 0) := by
  apply planeParam_ext
  · simp [slopePoint]
  · rw [Pi.smul_apply, slopePoint_one]
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm, h0]

theorem planeParam_decompose_vertical {x : HadPlaneParam F}
    (h0 : x 0 = 0) :
    x = x 1 • verticalPoint := by
  apply planeParam_ext
  · simp [h0, verticalPoint]
  · simp [verticalPoint]

/-- Decompose a plane parameter: `none` for the origin, otherwise a projective direction and the
nonzero scalar multiplying its representative. -/
def planeParamToZeroOrDirectionUnit
    (x : HadPlaneParam F) : Option (PlaneDirection F × Fˣ) := by
    classical
    by_cases h0 : x 0 = 0
    · by_cases h1 : x 1 = 0
      · exact none
      · exact some (none, Units.mk0 (x 1) h1)
    · exact some (some (x 1 / x 0), Units.mk0 (x 0) h0)

/-- Rebuild a plane parameter from a projective direction and a nonzero scalar. -/
def zeroOrDirectionUnitToPlaneParam :
    Option (PlaneDirection F × Fˣ) → HadPlaneParam F
  | none => 0
  | some (d, u) => (u : F) • PlaneDirection.point d

/--
Every point of the BLR parameter plane is either the origin or a nonzero scalar
times a canonical projective-direction representative.
-/
def planeParamZeroOrDirectionUnitEquiv :
    HadPlaneParam F ≃ Option (PlaneDirection F × Fˣ) where
  toFun := planeParamToZeroOrDirectionUnit
  invFun := zeroOrDirectionUnitToPlaneParam
  left_inv x := by
    classical
    by_cases h0 : x 0 = 0
    · by_cases h1 : x 1 = 0
      · unfold planeParamToZeroOrDirectionUnit zeroOrDirectionUnitToPlaneParam
        simp [h0, h1]
        exact (planeParam_eq_zero_of_coords_zero h0 h1).symm
      · unfold planeParamToZeroOrDirectionUnit zeroOrDirectionUnitToPlaneParam
        simp [h0, h1, PlaneDirection.point]
        change (x 1) • verticalPoint = x
        exact (planeParam_decompose_vertical h0).symm
    · unfold planeParamToZeroOrDirectionUnit zeroOrDirectionUnitToPlaneParam
      simp [h0, PlaneDirection.point]
      change (x 0) • slopePoint (x 1 / x 0) = x
      exact (planeParam_decompose_slope h0).symm
  right_inv x := by
    classical
    cases x with
    | none => simp [planeParamToZeroOrDirectionUnit, zeroOrDirectionUnitToPlaneParam]
    | some du =>
        rcases du with ⟨d, u⟩
        cases d with
        | none =>
            have hu : (u : F) ≠ 0 := u.ne_zero
            simp [planeParamToZeroOrDirectionUnit, zeroOrDirectionUnitToPlaneParam,
              PlaneDirection.point, verticalPoint, hu]
        | some a =>
            have hu : (u : F) ≠ 0 := u.ne_zero
            simp [planeParamToZeroOrDirectionUnit, zeroOrDirectionUnitToPlaneParam,
              PlaneDirection.point, slopePoint, hu]

end HadLintest

end

end PCP.DHK
