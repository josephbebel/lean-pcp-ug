import PCP.DHK.Filler.Orbit

/-!
# Coordinate section for homogeneous Hadamard fillers

This file builds the first-nonzero-coordinate orbit section used by homogeneous Hadamard
fillers. A nonzero vector `x : Fin m → F` is encoded by its normalized projective representative
`(x i)⁻¹ • x`, where `i` is the first nonzero coordinate, together with the unit scalar `x i`;
this gives an equivalence `F^m ≃ Option (CoordinateDirection F m × Fˣ)`
(`coordinateSectionEquiv`) compatible with scalar multiplication
(`coordinateHomogeneousOrbitSection`).
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F] [DecidableEq F]

/-- Coordinates where a vector is nonzero. -/
def nonzeroCoordFinset (x : HadAmbient F m) : Finset (Fin m) :=
  Finset.univ.filter fun i => x i ≠ 0

theorem nonzeroCoordFinset_mem {x : HadAmbient F m} {i : Fin m} :
    i ∈ nonzeroCoordFinset x ↔ x i ≠ 0 := by
  classical
  simp [nonzeroCoordFinset]

/-- A nonzero function on `Fin m` has a nonzero coordinate. -/
theorem exists_nonzero_coord_of_ne_zero {x : HadAmbient F m} (hx : x ≠ 0) :
    ∃ i : Fin m, x i ≠ 0 := by
  classical
  by_contra hnone
  apply hx
  funext i
  by_contra hi
  exact hnone ⟨i, hi⟩

theorem nonzeroCoordFinset_nonempty {x : HadAmbient F m} (hx : x ≠ 0) :
    (nonzeroCoordFinset x).Nonempty := by
  classical
  rcases exists_nonzero_coord_of_ne_zero hx with ⟨i, hi⟩
  exact ⟨i, nonzeroCoordFinset_mem.mpr hi⟩

/-- The first nonzero coordinate of a nonzero vector. -/
def firstNonzeroCoord (x : HadAmbient F m) (hx : x ≠ 0) : Fin m :=
  (nonzeroCoordFinset x).min' (nonzeroCoordFinset_nonempty hx)

theorem firstNonzeroCoord_nonzero (x : HadAmbient F m) (hx : x ≠ 0) :
    x (firstNonzeroCoord x hx) ≠ 0 := by
  classical
  exact nonzeroCoordFinset_mem.mp
    (Finset.min'_mem (nonzeroCoordFinset x) (nonzeroCoordFinset_nonempty hx))

theorem firstNonzeroCoord_le_of_nonzero
    (x : HadAmbient F m) (hx : x ≠ 0) {j : Fin m} (hj : x j ≠ 0) :
    firstNonzeroCoord x hx ≤ j := by
  classical
  exact Finset.min'_le (nonzeroCoordFinset x) j (nonzeroCoordFinset_mem.mpr hj)

theorem coord_eq_zero_of_lt_firstNonzeroCoord
    (x : HadAmbient F m) (hx : x ≠ 0) {j : Fin m}
    (hj : j < firstNonzeroCoord x hx) :
    x j = 0 := by
  classical
  by_contra hnonzero
  have hle := firstNonzeroCoord_le_of_nonzero x hx hnonzero
  exact not_lt_of_ge hle hj

/--
Normalized projective directions: the first nonzero coordinate is `1`, and
all earlier coordinates vanish.
-/
structure CoordinateDirection (F : Type*) (m : ℕ) [Zero F] [One F] where
  point : HadAmbient F m
  first : Fin m
  first_eq_one : point first = 1
  zero_of_lt_first : ∀ j : Fin m, j < first → point j = 0
deriving DecidableEq

namespace CoordinateDirection

instance [Fintype F] : Fintype (CoordinateDirection F m) := by
  classical
  let e : CoordinateDirection F m ≃
      {p : HadAmbient F m × Fin m //
        p.1 p.2 = 1 ∧ ∀ j : Fin m, j < p.2 → p.1 j = 0} :=
    { toFun := fun d => ⟨(d.point, d.first), d.first_eq_one, d.zero_of_lt_first⟩
      invFun := fun p =>
        { point := p.1.1
          first := p.1.2
          first_eq_one := p.2.1
          zero_of_lt_first := p.2.2 }
      left_inv := by
        intro d
        cases d
        rfl
      right_inv := by
        intro p
        cases p with
        | mk p hp =>
            cases p
            rfl }
  exact Fintype.ofEquiv _ e.symm

instance [Inhabited F] : Inhabited (Option (CoordinateDirection F m × Fˣ)) :=
  ⟨none⟩

omit [DecidableEq F] in
@[simp]
theorem point_first_ne_zero (d : CoordinateDirection F m) :
    d.point d.first ≠ 0 := by
  rw [d.first_eq_one]
  exact one_ne_zero

end CoordinateDirection

/-- Normalize a nonzero vector by dividing by its first nonzero coordinate. -/
def normalizedCoordinateDirection (x : HadAmbient F m) (hx : x ≠ 0) :
    CoordinateDirection F m where
  point := fun j => (x (firstNonzeroCoord x hx))⁻¹ * x j
  first := firstNonzeroCoord x hx
  first_eq_one := by
    rw [inv_mul_cancel₀ (firstNonzeroCoord_nonzero x hx)]
  zero_of_lt_first := by
    intro j hj
    rw [coord_eq_zero_of_lt_firstNonzeroCoord x hx hj]
    simp

@[simp]
theorem normalizedCoordinateDirection_point_first
    (x : HadAmbient F m) (hx : x ≠ 0) :
    (normalizedCoordinateDirection x hx).point
        (normalizedCoordinateDirection x hx).first = 1 := by
  exact (normalizedCoordinateDirection x hx).first_eq_one

/-- Encode `0` as `none` and a nonzero vector `x` as its normalized direction together with the
unit `x i`, `i` the first nonzero coordinate. -/
def coordinateSectionEncode (x : HadAmbient F m) :
    Option (CoordinateDirection F m × Fˣ) :=
  if hx : x = 0 then
    none
  else
    some
      (normalizedCoordinateDirection x hx,
        Units.mk0 (x (firstNonzeroCoord x hx)) (firstNonzeroCoord_nonzero x hx))

/-- Decode a normalized direction and scalar back to the ambient vector. -/
def coordinateSectionDecode :
    Option (CoordinateDirection F m × Fˣ) → HadAmbient F m
  | none => 0
  | some du => (du.2 : F) • du.1.point

@[simp]
theorem coordinateSectionEncode_zero :
    coordinateSectionEncode (F := F) (m := m) 0 = none := by
  simp [coordinateSectionEncode]

omit [DecidableEq F] in
@[simp]
theorem coordinateSectionDecode_none :
    coordinateSectionDecode (F := F) (m := m) none = 0 := by
  rfl

omit [DecidableEq F] in
@[simp]
theorem coordinateSectionDecode_some (d : CoordinateDirection F m) (u : Fˣ) :
    coordinateSectionDecode (some (d, u)) = (u : F) • d.point := by
  rfl

theorem coordinateSectionDecode_encode (x : HadAmbient F m) :
    coordinateSectionDecode (coordinateSectionEncode x) = x := by
  classical
  by_cases hx : x = 0
  · simp [coordinateSectionEncode, hx]
  · ext j
    have hfirst : x (firstNonzeroCoord x hx) ≠ 0 :=
      firstNonzeroCoord_nonzero x hx
    simp [coordinateSectionEncode, hx, coordinateSectionDecode, normalizedCoordinateDirection,
      Pi.smul_apply, smul_eq_mul, hfirst]

theorem firstNonzeroCoord_of_coordinateDirection_smul
    (d : CoordinateDirection F m) (u : Fˣ) :
    firstNonzeroCoord ((u : F) • d.point)
        (by
          intro hzero
          have hcoord := congrFun hzero d.first
          simp [Pi.smul_apply, smul_eq_mul, d.first_eq_one, u.ne_zero] at hcoord) =
      d.first := by
  classical
  let x : HadAmbient F m := (u : F) • d.point
  let hx : x ≠ 0 := by
    intro hzero
    have hcoord := congrFun hzero d.first
    simp [x, Pi.smul_apply, smul_eq_mul, d.first_eq_one, u.ne_zero] at hcoord
  change firstNonzeroCoord x hx = d.first
  apply le_antisymm
  · exact firstNonzeroCoord_le_of_nonzero x hx (j := d.first)
      (by simp [x, Pi.smul_apply, smul_eq_mul, d.first_eq_one, u.ne_zero])
  · by_contra hnot
    have hlt : firstNonzeroCoord x hx < d.first := not_le.mp hnot
    have hzero : x (firstNonzeroCoord x hx) = 0 := by
      have hz := d.zero_of_lt_first (firstNonzeroCoord x hx) hlt
      simp [x, Pi.smul_apply, smul_eq_mul, hz]
    exact (firstNonzeroCoord_nonzero x hx) hzero

theorem coordinateSectionEncode_decode :
    ∀ o : Option (CoordinateDirection F m × Fˣ),
      coordinateSectionEncode (coordinateSectionDecode o) = o
  | none => by
      simp
  | some du => by
      classical
      rcases du with ⟨d, u⟩
      have hx : ((u : F) • d.point : HadAmbient F m) ≠ 0 := by
        intro hzero
        have hcoord := congrFun hzero d.first
        simp [Pi.smul_apply, smul_eq_mul, d.first_eq_one, u.ne_zero] at hcoord
      have hfirst := firstNonzeroCoord_of_coordinateDirection_smul (F := F) (m := m) d u
      simp [coordinateSectionEncode, coordinateSectionDecode, hx, hfirst,
        normalizedCoordinateDirection, Pi.smul_apply, smul_eq_mul, d.first_eq_one]

/-- The equivalence between `F^m` and `Option (CoordinateDirection F m × Fˣ)`: zero, or a
normalized direction with a nonzero scalar. -/
def coordinateSectionEquiv :
    HadAmbient F m ≃ Option (CoordinateDirection F m × Fˣ) where
  toFun := coordinateSectionEncode
  invFun := coordinateSectionDecode
  left_inv := coordinateSectionDecode_encode
  right_inv := coordinateSectionEncode_decode

theorem coordinateSectionEncode_smul
    (a : Fˣ) (x : HadAmbient F m) :
    coordinateSectionEncode ((a : F) • x) =
      match coordinateSectionEncode x with
      | none => none
      | some du => some (du.1, a * du.2) := by
  classical
  by_cases hx : x = 0
  · simp [coordinateSectionEncode, hx]
  · cases ho : coordinateSectionEncode x with
    | none =>
        have hdec := coordinateSectionDecode_encode (F := F) (m := m) x
        rw [ho] at hdec
        simp at hdec
        exact False.elim (hx hdec.symm)
    | some du =>
        rcases du with ⟨d, u⟩
        have hx_decode : x = (u : F) • d.point := by
          have hdec := coordinateSectionDecode_encode (F := F) (m := m) x
          rw [ho] at hdec
          simpa [coordinateSectionDecode] using hdec.symm
        rw [hx_decode]
        have htarget : (a : F) • ((u : F) • d.point) =
            coordinateSectionDecode (F := F) (m := m) (some (d, a * u)) := by
          ext j
          simp [coordinateSectionDecode, Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [htarget]
        exact coordinateSectionEncode_decode (F := F) (m := m) (some (d, a * u))

/--
The first-nonzero-coordinate orbit section of `HadAmbient F m = Fin m → F`: the encoding
`coordinateSectionEquiv` sends `0` to `none` and commutes with multiplication by units.
-/
def coordinateHomogeneousOrbitSection :
    HomogeneousOrbitSection F (HadAmbient F m) (CoordinateDirection F m) where
  encode := coordinateSectionEquiv
  encode_zero := coordinateSectionEncode_zero
  encode_smul := by
    intro a x
    dsimp [coordinateSectionEquiv]
    convert coordinateSectionEncode_smul (F := F) (m := m) a x using 1
    · cases coordinateSectionEncode x <;> rfl

end HadLintest

end

end PCP.DHK
