import PCP.RazSafra.ThreeFlat.Bootstrap

/-!
# Coordinate charts on affine `k`-flats for Raz–Safra plane tables

Coordinates on an affine `k`-flat of `F^d`, for the plane tables of the Raz–Safra plane-vs-plane
test (RS97, "A Sub-Constant Error-Probability Low-Degree Test"). An affine `k`-flat
`U : RS97KFlat F d k` is a coset of a `k`-dimensional linear subspace (`CarrierAffFlat`, with
point set `U.carrier` and direction `U.dir`). It gets a chosen linear coordinate chart from
`F^k` and an affine point map `pointAt U : F^k → F^d`. Planes of `F^d` contained in `U`
correspond to planes of `F^k` (`containedPlaneEquivLocal`), together with their line
intersections, agreement on intersections and the uniform pair sampler. An ambient plane table
restricts to a plane table on `F^k` (`restrictTableToKFlat`, and the version
`rechartTableToKFlat` that re-expresses entries in the local charts).

These are used with `k = d - 1` for the hyperplane-slice induction on the dimension. The case
`k = 3`, together with the geometry of the three-flat spanned by two planes meeting in a line, is
developed separately in `PCP.RazSafra.ThreeFlat.Bootstrap`, with the same definitions and proofs.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)
open Grassmann.Affine Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {d k : ℕ}

/-- Affine `k`-flats in the RS97 ambient space `F^d`, as cosets of `k`-dimensional subspaces. -/
abbrev RS97KFlat (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d k : ℕ) :=
  CarrierAffFlat F (Fin d → F) k

namespace RS97KFlat


/-- A chosen linear coordinate chart from `F^k` to the direction of a k-flat. -/
noncomputable def coordLinearEquiv (U : RS97KFlat F d k) :
    (Fin k → F) ≃ₗ[F] U.dir.carrier :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun, U.dir.finrank_eq])

/-- The ambient point of a k-flat with local coordinate `a : F^k`. -/
def pointAt (U : RS97KFlat F d k) (a : Fin k → F) : Fin d → F :=
  CarrierAffFlat.rep U + (coordLinearEquiv U a : Fin d → F)

/-- The coordinate point map lands in the carrier of the k-flat. -/
theorem pointAt_mem_carrier (U : RS97KFlat F d k) (a : Fin k → F) :
    pointAt U a ∈ U.carrier :=
  CarrierAffFlat.add_dir_mem_carrier (CarrierAffFlat.mk_rep U) (coordLinearEquiv U a).2

/-- The coordinate point map is injective. -/
theorem pointAt_injective (U : RS97KFlat F d k) :
    Function.Injective (pointAt U) := by
  intro a b hab
  have hcoord :
      (coordLinearEquiv U a : Fin d → F) = (coordLinearEquiv U b : Fin d → F) := by
    ext i
    have hi := congrFun hab i
    simp [pointAt, Pi.add_apply] at hi
    linear_combination hi
  apply (coordLinearEquiv U).injective
  exact Subtype.ext hcoord

/-- Local coordinate of an ambient point known to lie in the k-flat. -/
def pointCoord (U : RS97KFlat F d k) (x : Fin d → F) (hx : x ∈ U.carrier) :
    Fin k → F :=
  (coordLinearEquiv U).symm ((CarrierAffFlat.dirEquivPointSet U).symm ⟨x, hx⟩)

/-- The coordinate of a carrier point evaluates back to that point. -/
theorem pointAt_pointCoord (U : RS97KFlat F d k) {x : Fin d → F}
    (hx : x ∈ U.carrier) :
    pointAt U (pointCoord U x hx) = x := by
  have hpoint :=
    congrArg Subtype.val
      ((CarrierAffFlat.dirEquivPointSet U).apply_symm_apply ⟨x, hx⟩)
  change
    CarrierAffFlat.rep U +
        ((coordLinearEquiv U)
          ((coordLinearEquiv U).symm ((CarrierAffFlat.dirEquivPointSet U).symm ⟨x, hx⟩)) :
            Fin d → F) =
      x
  rw [LinearEquiv.apply_symm_apply]
  exact hpoint

/-- Local coordinate of an ambient direction vector known to lie in the direction. -/
def directionCoord (U : RS97KFlat F d k) (v : Fin d → F)
    (hv : v ∈ U.dir.carrier) : Fin k → F :=
  (coordLinearEquiv U).symm ⟨v, hv⟩

@[simp]
theorem coordLinearEquiv_directionCoord (U : RS97KFlat F d k)
    {v : Fin d → F} (hv : v ∈ U.dir.carrier) :
    (coordLinearEquiv U (directionCoord U v hv) : Fin d → F) = v := by
  change ((coordLinearEquiv U) ((coordLinearEquiv U).symm ⟨v, hv⟩) : Fin d → F) = v
  rw [LinearEquiv.apply_symm_apply]

/-- The plane `P` is contained in the `k`-flat `U` if all its points are. -/
def ContainsPlane (U : RS97KFlat F d k) (P : RS97PlaneSet F d) : Prop :=
  ∀ x ∈ P.1, x ∈ U.carrier

theorem chart_pointAt_mem_plane (P : RS97PlaneSet F d) (st : Fin 2 → F) :
    (P.chart : AffPlane F d).pointAt st ∈ P.1 := by
  rw [← P.chart_points, AffPlane.mem_points]
  exact ⟨st, rfl⟩

theorem chart_base_mem_plane (P : RS97PlaneSet F d) :
    (P.chart : AffPlane F d).base ∈ P.1 := by
  rw [← P.chart_points, AffPlane.mem_points]
  refine ⟨0, ?_⟩
  ext i
  simp [AffPlane.pointAt]

/-- The first chart direction of a plane contained in a `k`-flat lies in the flat's direction. -/
theorem chart_dir1_mem_of_containsPlane {U : RS97KFlat F d k}
    {P : RS97PlaneSet F d} (hUP : ContainsPlane U P) :
    (P.chart : AffPlane F d).dir1 ∈ U.dir.carrier := by
  let p : AffPlane F d := P.chart
  have hbase : p.base ∈ U.carrier := hUP p.base (chart_base_mem_plane P)
  let st : Fin 2 → F := ![1, 0]
  have hpointPlane : p.pointAt st ∈ P.1 := chart_pointAt_mem_plane P st
  have hpoint : p.pointAt st ∈ U.carrier := hUP (p.pointAt st) hpointPlane
  have hquot :
      Submodule.Quotient.mk (p := U.dir.carrier) (p.pointAt st) =
        Submodule.Quotient.mk (p := U.dir.carrier) p.base :=
    hpoint.trans hbase.symm
  have hdiff := (Submodule.Quotient.eq (p := U.dir.carrier)).mp hquot
  have hsub : p.pointAt st - p.base = p.dir1 := by
    ext i
    simp [p, st, AffPlane.pointAt, Pi.sub_apply]
  rwa [hsub] at hdiff

theorem chart_dir2_mem_of_containsPlane {U : RS97KFlat F d k}
    {P : RS97PlaneSet F d} (hUP : ContainsPlane U P) :
    (P.chart : AffPlane F d).dir2 ∈ U.dir.carrier := by
  let p : AffPlane F d := P.chart
  have hbase : p.base ∈ U.carrier := hUP p.base (chart_base_mem_plane P)
  let st : Fin 2 → F := ![0, 1]
  have hpointPlane : p.pointAt st ∈ P.1 := chart_pointAt_mem_plane P st
  have hpoint : p.pointAt st ∈ U.carrier := hUP (p.pointAt st) hpointPlane
  have hquot :
      Submodule.Quotient.mk (p := U.dir.carrier) (p.pointAt st) =
        Submodule.Quotient.mk (p := U.dir.carrier) p.base :=
    hpoint.trans hbase.symm
  have hdiff := (Submodule.Quotient.eq (p := U.dir.carrier)).mp hquot
  have hsub : p.pointAt st - p.base = p.dir2 := by
    ext i
    simp [p, st, AffPlane.pointAt, Pi.sub_apply]
  rwa [hsub] at hdiff

theorem chart_base_mem_kFlat {U : RS97KFlat F d k}
    {P : RS97PlaneSet F d} (hUP : ContainsPlane U P) :
    (P.chart : AffPlane F d).base ∈ U.carrier :=
  hUP (P.chart : AffPlane F d).base (chart_base_mem_plane P)

/-- If a `k`-flat contains a plane, it contains the direction span of the plane's chart. -/
theorem chart_dirSpan_le_kFlat_of_containsPlane {U : RS97KFlat F d k}
    {P : RS97PlaneSet F d} (hUP : ContainsPlane U P) :
    (P.chart : AffPlane F d).dirSpan ≤ U.dir.carrier :=
  AffPlane.dirSpan_le_of_dir_mem (chart_dir1_mem_of_containsPlane hUP)
    (chart_dir2_mem_of_containsPlane hUP)

/--
The chart of a plane `P` contained in `U`, pulled back to the local coordinates `F^k` of `U`:
base point and directions are the local coordinates of those of `P.chart`.
-/
noncomputable def localChart (U : RS97KFlat F d k) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) : RS97Plane F k :=
  let p : AffPlane F d := P.chart
  let hbase : p.base ∈ U.carrier := chart_base_mem_kFlat hUP
  let hdir1 : p.dir1 ∈ U.dir.carrier := chart_dir1_mem_of_containsPlane hUP
  let hdir2 : p.dir2 ∈ U.dir.carrier := chart_dir2_mem_of_containsPlane hUP
  ⟨{ base := pointCoord U p.base hbase
     dir1 := directionCoord U p.dir1 hdir1
     dir2 := directionCoord U p.dir2 hdir2 }, by
    intro a b hcomb
    have hlocal :
        a • directionCoord U p.dir1 hdir1 + b • directionCoord U p.dir2 hdir2 = 0 := by
      ext j
      have hj := hcomb j
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hj
    have hambientVec :
        a • p.dir1 + b • p.dir2 = (0 : Fin d → F) := by
      have hmap :=
        congrArg (fun z : Fin k → F => (coordLinearEquiv U z : Fin d → F)) hlocal
      simpa [map_add, map_smul, Pi.add_apply, Pi.smul_apply] using hmap
    have hambient : ∀ i : Fin d, a * p.dir1 i + b * p.dir2 i = 0 := by
      intro i
      have hi := congrFun hambientVec i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    exact P.chart.property a b hambient⟩

@[simp]
theorem localChart_base (U : RS97KFlat F d k) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) :
    (localChart U P hUP : AffPlane F k).base =
      pointCoord U (P.chart : AffPlane F d).base (chart_base_mem_kFlat hUP) := by
  rfl

@[simp]
theorem localChart_dir1 (U : RS97KFlat F d k) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) :
    (localChart U P hUP : AffPlane F k).dir1 =
      directionCoord U (P.chart : AffPlane F d).dir1
        (chart_dir1_mem_of_containsPlane hUP) := by
  rfl

@[simp]
theorem localChart_dir2 (U : RS97KFlat F d k) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) :
    (localChart U P hUP : AffPlane F k).dir2 =
      directionCoord U (P.chart : AffPlane F d).dir2
        (chart_dir2_mem_of_containsPlane hUP) := by
  rfl

/-- The pulled-back chart maps to the original ambient chart pointwise. -/
theorem pointAt_localChart (U : RS97KFlat F d k) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) (st : Fin 2 → F) :
    pointAt U ((localChart U P hUP : AffPlane F k).pointAt st) =
      (P.chart : AffPlane F d).pointAt st := by
  let p : AffPlane F d := P.chart
  let hbase : p.base ∈ U.carrier := chart_base_mem_kFlat hUP
  let hdir1 : p.dir1 ∈ U.dir.carrier := chart_dir1_mem_of_containsPlane hUP
  let hdir2 : p.dir2 ∈ U.dir.carrier := chart_dir2_mem_of_containsPlane hUP
  have hbase_eval : pointAt U (pointCoord U p.base hbase) = p.base :=
    pointAt_pointCoord U hbase
  have hlocalPoint :
      (localChart U P hUP : AffPlane F k).pointAt st =
        pointCoord U p.base hbase + st 0 • directionCoord U p.dir1 hdir1 +
          st 1 • directionCoord U p.dir2 hdir2 := by
    ext j
    simp [p, AffPlane.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord :
      (coordLinearEquiv U ((localChart U P hUP : AffPlane F k).pointAt st) :
          Fin d → F) =
        (coordLinearEquiv U (pointCoord U p.base hbase) : Fin d → F) +
          st 0 • p.dir1 + st 1 • p.dir2 := by
    have hsub :
        coordLinearEquiv U ((localChart U P hUP : AffPlane F k).pointAt st) =
          coordLinearEquiv U (pointCoord U p.base hbase) +
            st 0 • coordLinearEquiv U (directionCoord U p.dir1 hdir1) +
              st 1 • coordLinearEquiv U (directionCoord U p.dir2 hdir2) := by
      rw [hlocalPoint]
      rw [map_add, map_add, map_smul, map_smul]
    have hambient := congrArg Subtype.val hsub
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hambient
  ext i
  have hbase_i := congrFun hbase_eval i
  have hcoord_i := congrFun hcoord i
  calc
    pointAt U ((localChart U P hUP : AffPlane F k).pointAt st) i =
        CarrierAffFlat.rep U i +
          (coordLinearEquiv U ((localChart U P hUP : AffPlane F k).pointAt st) :
            Fin d → F) i := rfl
    _ = CarrierAffFlat.rep U i +
        ((coordLinearEquiv U (pointCoord U p.base hbase) : Fin d → F) +
          st 0 • p.dir1 + st 1 • p.dir2) i := by
          rw [hcoord_i]
    _ = (P.chart : AffPlane F d).pointAt st i := by
          simp [pointAt, p, AffPlane.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbase_i ⊢
          linear_combination hbase_i

/-- Membership in the pulled-back local chart is equivalent to ambient chart membership. -/
theorem localChart_mem_iff (U : RS97KFlat F d k) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) (a : Fin k → F) :
    (localChart U P hUP : AffPlane F k).mem a ↔
      (P.chart : AffPlane F d).mem (pointAt U a) := by
  constructor
  · rintro ⟨st, hst⟩
    refine ⟨st, ?_⟩
    rw [← hst, pointAt_localChart U P hUP st]
  · rintro ⟨st, hst⟩
    refine ⟨st, ?_⟩
    apply pointAt_injective U
    rw [pointAt_localChart U P hUP st, hst]

/-- Pull back a contained ambient plane point-set to the local coordinates of a k-flat. -/
def pullbackPlanePoints (U : RS97KFlat F d k) (P : RS97PlaneSet F d) :
    Finset (Fin k → F) :=
  Finset.univ.filter (fun a : Fin k → F => pointAt U a ∈ P.1)

/-- A plane contained in the `k`-flat `U`, viewed as a plane of `F^k`. -/
noncomputable def localPlaneSet (U : RS97KFlat F d k) (P : RS97PlaneSet F d)
    (hUP : ContainsPlane U P) : RS97PlaneSet F k :=
  ⟨(localChart U P hUP : AffPlane F k).points, ⟨localChart U P hUP, rfl⟩⟩

/--
The local plane set has exactly the points whose `k`-flat coordinates map into the original
ambient plane.
-/
theorem localPlaneSet_points_eq_pullback (U : RS97KFlat F d k)
    (P : RS97PlaneSet F d) (hUP : ContainsPlane U P) :
    (localPlaneSet U P hUP).1 = pullbackPlanePoints U P := by
  classical
  ext a
  change a ∈ (localChart U P hUP : AffPlane F k).points ↔
    a ∈ Finset.univ.filter (fun a : Fin k → F => pointAt U a ∈ P.1)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ha
    rw [AffPlane.mem_points] at ha
    rcases ha with ⟨st, hst⟩
    rw [← hst, pointAt_localChart U P hUP st]
    exact chart_pointAt_mem_plane P st
  · intro ha
    rw [← P.chart_points, AffPlane.mem_points] at ha
    rcases ha with ⟨st, hst⟩
    rw [AffPlane.mem_points]
    refine ⟨st, ?_⟩
    apply pointAt_injective U
    rw [pointAt_localChart U P hUP st, hst]

/-! ### Pushing local planes forward to ambient planes -/

/-- Push a local plane in `F^k` forward to an ambient plane inside `U`. -/
noncomputable def pushforwardChart (U : RS97KFlat F d k) (q : RS97Plane F k) :
    RS97Plane F d :=
  ⟨{ base := pointAt U (q : AffPlane F k).base
     dir1 := (coordLinearEquiv U (q : AffPlane F k).dir1 : Fin d → F)
     dir2 := (coordLinearEquiv U (q : AffPlane F k).dir2 : Fin d → F) }, by
    intro a b hcomb
    have hambient :
        a • (coordLinearEquiv U (q : AffPlane F k).dir1) +
            b • (coordLinearEquiv U (q : AffPlane F k).dir2) = 0 := by
      apply Subtype.ext
      ext i
      have hi := hcomb i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    have hlocalSub :=
      congrArg (fun w : U.dir.carrier => (coordLinearEquiv U).symm w) hambient
    have hlocalVec :
        a • (q : AffPlane F k).dir1 + b • (q : AffPlane F k).dir2 =
          (0 : Fin k → F) := by
      simpa [map_add, map_smul] using hlocalSub
    have hlocal : ∀ i : Fin k,
        a * (q : AffPlane F k).dir1 i + b * (q : AffPlane F k).dir2 i = 0 := by
      intro i
      have hi := congrFun hlocalVec i
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hi
    exact q.property a b hlocal⟩

@[simp]
theorem pushforwardChart_base (U : RS97KFlat F d k) (q : RS97Plane F k) :
    (pushforwardChart U q : AffPlane F d).base =
      pointAt U (q : AffPlane F k).base := by
  rfl

@[simp]
theorem pushforwardChart_dir1 (U : RS97KFlat F d k) (q : RS97Plane F k) :
    (pushforwardChart U q : AffPlane F d).dir1 =
      (coordLinearEquiv U (q : AffPlane F k).dir1 : Fin d → F) := by
  rfl

@[simp]
theorem pushforwardChart_dir2 (U : RS97KFlat F d k) (q : RS97Plane F k) :
    (pushforwardChart U q : AffPlane F d).dir2 =
      (coordLinearEquiv U (q : AffPlane F k).dir2 : Fin d → F) := by
  rfl

/-- Pushing a local chart forward commutes with point evaluation. -/
theorem pushforwardChart_pointAt (U : RS97KFlat F d k) (q : RS97Plane F k)
    (st : Fin 2 → F) :
    (pushforwardChart U q : AffPlane F d).pointAt st =
      pointAt U ((q : AffPlane F k).pointAt st) := by
  have hlocal :
      (q : AffPlane F k).pointAt st =
        (q : AffPlane F k).base + st 0 • (q : AffPlane F k).dir1 +
          st 1 • (q : AffPlane F k).dir2 := by
    ext j
    simp [AffPlane.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord :
      (coordLinearEquiv U ((q : AffPlane F k).pointAt st) : Fin d → F) =
        (coordLinearEquiv U (q : AffPlane F k).base : Fin d → F) +
          st 0 • (coordLinearEquiv U (q : AffPlane F k).dir1 : Fin d → F) +
            st 1 • (coordLinearEquiv U (q : AffPlane F k).dir2 : Fin d → F) := by
    have hsub :
        coordLinearEquiv U ((q : AffPlane F k).pointAt st) =
          coordLinearEquiv U (q : AffPlane F k).base +
            st 0 • coordLinearEquiv U (q : AffPlane F k).dir1 +
              st 1 • coordLinearEquiv U (q : AffPlane F k).dir2 := by
      rw [hlocal]
      rw [map_add, map_add, map_smul, map_smul]
    exact congrArg Subtype.val hsub
  ext i
  have hcoord_i := congrFun hcoord i
  simp [pushforwardChart, pointAt, AffPlane.pointAt, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hcoord_i ⊢
  rw [hcoord_i]
  ring

/-- Push a local affine line in `F^k` forward to an ambient affine line inside `U`. -/
def pushforwardLine (U : RS97KFlat F d k) (ℓ : AffLine F k) : AffLine F d where
  base := pointAt U ℓ.base
  dir := (coordLinearEquiv U ℓ.dir : Fin d → F)

/-- Pushing a local line forward commutes with point evaluation. -/
theorem pushforwardLine_pointAt (U : RS97KFlat F d k) (ℓ : AffLine F k) (t : F) :
    (pushforwardLine U ℓ).pointAt t = pointAt U (ℓ.pointAt t) := by
  have hlocal : ℓ.pointAt t = ℓ.base + t • ℓ.dir := by
    ext j
    simp [AffLine.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord :
      (coordLinearEquiv U (ℓ.pointAt t) : Fin d → F) =
        (coordLinearEquiv U ℓ.base : Fin d → F) +
          t • (coordLinearEquiv U ℓ.dir : Fin d → F) := by
    have hsub :
        coordLinearEquiv U (ℓ.pointAt t) =
          coordLinearEquiv U ℓ.base + t • coordLinearEquiv U ℓ.dir := by
      rw [hlocal]
      rw [map_add, map_smul]
    exact congrArg Subtype.val hsub
  ext i
  have hcoord_i := congrFun hcoord i
  simp [pushforwardLine, pointAt, AffLine.pointAt, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hcoord_i ⊢
  rw [hcoord_i]
  ring

/-- Nondegenerate local lines push forward to nondegenerate ambient lines. -/
theorem pushforwardLine_nondegenerate (U : RS97KFlat F d k) {ℓ : AffLine F k}
    (hℓ : ℓ.Nondegenerate) :
    (pushforwardLine U ℓ).Nondegenerate := by
  by_contra hdeg
  rw [AffLine.Nondegenerate] at hℓ hdeg
  push Not at hdeg
  rcases hℓ with ⟨j, hj⟩
  have himageZero : (coordLinearEquiv U ℓ.dir : Fin d → F) = 0 := by
    ext i
    exact hdeg i
  have hsub : coordLinearEquiv U ℓ.dir = 0 := by
    apply Subtype.ext
    exact himageZero
  have hlocalZero : ℓ.dir = 0 := by
    apply (coordLinearEquiv U).injective
    simp [map_zero] at hsub ⊢
    exact hsub
  exact hj (congrFun hlocalZero j)

/-- Local line intersections push forward to ambient line intersections. -/
theorem lineIntersection_pushforwardChart (U : RS97KFlat F d k)
    {p q : RS97Plane F k} {ℓ : AffLine F k}
    (hline : (p : AffPlane F k).lineIntersection (q : AffPlane F k) ℓ) :
    (pushforwardChart U p : AffPlane F d).lineIntersection
      (pushforwardChart U q : AffPlane F d) (pushforwardLine U ℓ) := by
  refine ⟨pushforwardLine_nondegenerate U hline.1, ?_⟩
  intro x
  constructor
  · intro hx
    rcases hx with ⟨t, ht⟩
    have hlocalLine : ℓ.mem (ℓ.pointAt t) := ⟨t, rfl⟩
    have hlocalBoth := (hline.2 (ℓ.pointAt t)).mp hlocalLine
    constructor
    · rcases hlocalBoth.1 with ⟨st, hst⟩
      refine ⟨st, ?_⟩
      rw [pushforwardChart_pointAt, hst, ← pushforwardLine_pointAt, ht]
    · rcases hlocalBoth.2 with ⟨su, hsu⟩
      refine ⟨su, ?_⟩
      rw [pushforwardChart_pointAt, hsu, ← pushforwardLine_pointAt, ht]
  · intro hx
    rcases hx with ⟨hp, hq⟩
    rcases hp with ⟨st, hst⟩
    rcases hq with ⟨su, hsu⟩
    rw [pushforwardChart_pointAt] at hst hsu
    have hlocalEq : (p : AffPlane F k).pointAt st = (q : AffPlane F k).pointAt su :=
      pointAt_injective U (hst.trans hsu.symm)
    have hpLocal : (p : AffPlane F k).mem ((p : AffPlane F k).pointAt st) :=
      ⟨st, rfl⟩
    have hqLocal : (q : AffPlane F k).mem ((p : AffPlane F k).pointAt st) :=
      ⟨su, hlocalEq.symm⟩
    have hlineLocal := (hline.2 ((p : AffPlane F k).pointAt st)).mpr
      ⟨hpLocal, hqLocal⟩
    rcases hlineLocal with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [pushforwardLine_pointAt, ht]
    exact hst

/-- Local line-intersecting plane pairs push forward to ambient line-intersecting pairs. -/
theorem intersectByLine_pushforwardChart (U : RS97KFlat F d k)
    {p q : RS97Plane F k}
    (hinter : (p : AffPlane F k).intersectByLine (q : AffPlane F k)) :
    (pushforwardChart U p : AffPlane F d).intersectByLine
      (pushforwardChart U q : AffPlane F d) := by
  rcases hinter with ⟨ℓ, hℓ⟩
  exact ⟨pushforwardLine U ℓ, lineIntersection_pushforwardChart U hℓ⟩

/-- Agreement on local intersections pushes forward to agreement on ambient intersections. -/
theorem planesAgreeOnInter_pushforwardChart (U : RS97KFlat F d k)
    {p q : RS97Plane F k} {Tp Tq : MvPolynomial (Fin 2) F}
    (hagree : planesAgreeOnInter Tp Tq (p : AffPlane F k) (q : AffPlane F k)) :
    planesAgreeOnInter Tp Tq
      (pushforwardChart U p : AffPlane F d) (pushforwardChart U q : AffPlane F d) := by
  intro x st su hst hsu
  rw [pushforwardChart_pointAt] at hst hsu
  have hlocalEq : (p : AffPlane F k).pointAt st = (q : AffPlane F k).pointAt su :=
    pointAt_injective U (hst.trans hsu.symm)
  exact hagree ((p : AffPlane F k).pointAt st) st su rfl hlocalEq.symm

/-- Agreement on pushed-forward ambient charts pulls back to local charts. -/
theorem planesAgreeOnInter_of_pushforwardChart (U : RS97KFlat F d k)
    {p q : RS97Plane F k} {Tp Tq : MvPolynomial (Fin 2) F}
    (hagree :
      planesAgreeOnInter Tp Tq
        (pushforwardChart U p : AffPlane F d) (pushforwardChart U q : AffPlane F d)) :
    planesAgreeOnInter Tp Tq (p : AffPlane F k) (q : AffPlane F k) := by
  intro x st su hst hsu
  exact hagree (pointAt U x) st su
    (by rw [pushforwardChart_pointAt, hst])
    (by rw [pushforwardChart_pointAt, hsu])

/-- Push a plane of `F^k` forward to a plane of `F^d` inside `U`. -/
noncomputable def pushforwardPlaneSet (U : RS97KFlat F d k) (Q : RS97PlaneSet F k) :
    RS97PlaneSet F d :=
  ⟨(pushforwardChart U Q.chart : AffPlane F d).points, ⟨pushforwardChart U Q.chart, rfl⟩⟩

/--
Local plane-pair acceptance in a `k`-flat pushes forward to a line-intersection witness, with
agreement, for the pushed-forward charts `pushforwardChart U P.chart` and
`pushforwardChart U Q.chart`. These need not be the charts chosen for the ambient planes
`pushforwardPlaneSet U P`, `pushforwardPlaneSet U Q`, so this is not the ambient
`rs97PlaneSetPairAccepts`.
-/
theorem planePairAccepts_pushforwardChart (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {P Q : RS97PlaneSet F k}
    (haccept : rs97PlaneSetPairAccepts (fun R => T (pushforwardPlaneSet U R)) (P, Q)) :
    ∃ ℓ : AffLine F d,
      (pushforwardChart U P.chart : AffPlane F d).lineIntersection
        (pushforwardChart U Q.chart : AffPlane F d) ℓ ∧
        planesAgreeOnInter (T (pushforwardPlaneSet U P)) (T (pushforwardPlaneSet U Q))
          (pushforwardChart U P.chart : AffPlane F d)
          (pushforwardChart U Q.chart : AffPlane F d) := by
  rcases haccept with ⟨ℓ, hline, hagree⟩
  exact ⟨pushforwardLine U ℓ, lineIntersection_pushforwardChart U hline,
    planesAgreeOnInter_pushforwardChart U hagree⟩

/-- Pull an ambient line contained in a k-flat back to local `F^k` coordinates. -/
def pullbackLine (U : RS97KFlat F d k) (ℓ : AffLine F d)
    (hbase : ℓ.pointAt 0 ∈ U.carrier) (hdir : ℓ.dir ∈ U.dir.carrier) :
    AffLine F k where
  base := pointCoord U (ℓ.pointAt 0) hbase
  dir := directionCoord U ℓ.dir hdir

/-- The pulled-back line maps pointwise to the original ambient line. -/
theorem pullbackLine_pointAt (U : RS97KFlat F d k) (ℓ : AffLine F d)
    (hbase : ℓ.pointAt 0 ∈ U.carrier) (hdir : ℓ.dir ∈ U.dir.carrier) (t : F) :
    pointAt U ((pullbackLine U ℓ hbase hdir).pointAt t) = ℓ.pointAt t := by
  have hbase_eval : pointAt U (pointCoord U (ℓ.pointAt 0) hbase) = ℓ.pointAt 0 :=
    pointAt_pointCoord U hbase
  have hlocal :
      (pullbackLine U ℓ hbase hdir).pointAt t =
        pointCoord U (ℓ.pointAt 0) hbase + t • directionCoord U ℓ.dir hdir := by
    ext j
    simp [pullbackLine, AffLine.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord :
      (coordLinearEquiv U ((pullbackLine U ℓ hbase hdir).pointAt t) : Fin d → F) =
        (coordLinearEquiv U (pointCoord U (ℓ.pointAt 0) hbase) : Fin d → F) +
          t • ℓ.dir := by
    have hmap :
        coordLinearEquiv U ((pullbackLine U ℓ hbase hdir).pointAt t) =
          coordLinearEquiv U (pointCoord U (ℓ.pointAt 0) hbase) +
            t • coordLinearEquiv U (directionCoord U ℓ.dir hdir) := by
      rw [hlocal]
      rw [map_add, map_smul]
    have hambient := congrArg Subtype.val hmap
    simpa [Pi.add_apply, Pi.smul_apply] using hambient
  ext i
  have hbase_i := congrFun hbase_eval i
  have hcoord_i := congrFun hcoord i
  simp [pointAt, AffLine.pointAt, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbase_i hcoord_i ⊢
  rw [hcoord_i]
  linear_combination hbase_i

/-- Two points of a line inside a k-flat put its direction in the k-flat direction. -/
theorem line_dir_mem_kFlat_of_pointAt_zero_one (U : RS97KFlat F d k)
    (ℓ : AffLine F d) (hzero : ℓ.pointAt 0 ∈ U.carrier)
    (hone : ℓ.pointAt 1 ∈ U.carrier) :
    ℓ.dir ∈ U.dir.carrier := by
  have hquot :
      Submodule.Quotient.mk (p := U.dir.carrier) (ℓ.pointAt 1) =
        Submodule.Quotient.mk (p := U.dir.carrier) (ℓ.pointAt 0) :=
    hone.trans hzero.symm
  have hdiff := (Submodule.Quotient.eq (p := U.dir.carrier)).mp hquot
  convert hdiff using 1
  ext i
  simp [AffLine.pointAt, Pi.sub_apply]

/-- Nondegenerate ambient lines pull back to nondegenerate local lines. -/
theorem pullbackLine_nondegenerate (U : RS97KFlat F d k) {ℓ : AffLine F d}
    (hbase : ℓ.pointAt 0 ∈ U.carrier) (hdir : ℓ.dir ∈ U.dir.carrier)
    (hℓ : ℓ.Nondegenerate) :
    (pullbackLine U ℓ hbase hdir).Nondegenerate := by
  by_contra hdeg
  rw [AffLine.Nondegenerate] at hℓ hdeg
  push Not at hdeg
  have hlocalZero : directionCoord U ℓ.dir hdir = 0 := by
    ext j
    exact hdeg j
  have hambientZero : ℓ.dir = 0 := by
    have hmap :=
      congrArg (fun z : Fin k → F => (coordLinearEquiv U z : Fin d → F)) hlocalZero
    simpa using hmap
  rcases hℓ with ⟨i, hi⟩
  exact hi (congrFun hambientZero i)

/-- A point on an ambient intersection line lies in the containing k-flat. -/
theorem line_point_mem_kFlat_of_left_containsPlane
    {U : RS97KFlat F d k} {P Q : RS97PlaneSet F d}
    (hUP : ContainsPlane U P) {ℓ : AffLine F d}
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ)
    (t : F) :
    ℓ.pointAt t ∈ U.carrier := by
  have hℓmem : ℓ.mem (ℓ.pointAt t) := ⟨t, rfl⟩
  have hp : (P.chart : AffPlane F d).mem (ℓ.pointAt t) :=
    ((hline.2 (ℓ.pointAt t)).mp hℓmem).1
  have hpSet : ℓ.pointAt t ∈ P.1 := by
    rw [← P.chart_points, AffPlane.mem_points]
    exact hp
  exact hUP (ℓ.pointAt t) hpSet

/-- Ambient line intersections of contained planes pull back to local line intersections. -/
theorem lineIntersection_localChart_of_containsPlane
    {U : RS97KFlat F d k} {P Q : RS97PlaneSet F d}
    (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q) {ℓ : AffLine F d}
    (hline : (P.chart : AffPlane F d).lineIntersection (Q.chart : AffPlane F d) ℓ) :
    (localChart U P hUP : AffPlane F k).lineIntersection
      (localChart U Q hUQ : AffPlane F k)
      (pullbackLine U ℓ
        (line_point_mem_kFlat_of_left_containsPlane hUP hline 0)
        (line_dir_mem_kFlat_of_pointAt_zero_one U ℓ
          (line_point_mem_kFlat_of_left_containsPlane hUP hline 0)
          (line_point_mem_kFlat_of_left_containsPlane hUP hline 1))) := by
  let hzero : ℓ.pointAt 0 ∈ U.carrier :=
    line_point_mem_kFlat_of_left_containsPlane hUP hline 0
  let hdir : ℓ.dir ∈ U.dir.carrier :=
    line_dir_mem_kFlat_of_pointAt_zero_one U ℓ hzero
      (line_point_mem_kFlat_of_left_containsPlane hUP hline 1)
  let m : AffLine F k := pullbackLine U ℓ hzero hdir
  change (localChart U P hUP : AffPlane F k).lineIntersection
      (localChart U Q hUQ : AffPlane F k) m
  refine ⟨pullbackLine_nondegenerate U hzero hdir hline.1, ?_⟩
  intro a
  constructor
  · intro ha
    rcases ha with ⟨t, ht⟩
    have hamb : pointAt U a = ℓ.pointAt t := by
      rw [← ht]
      exact pullbackLine_pointAt U ℓ hzero hdir t
    have hℓmem : ℓ.mem (pointAt U a) := ⟨t, hamb.symm⟩
    have hpq := (hline.2 (pointAt U a)).mp hℓmem
    exact ⟨(localChart_mem_iff U P hUP a).mpr hpq.1,
      (localChart_mem_iff U Q hUQ a).mpr hpq.2⟩
  · intro hpq
    have hp : (P.chart : AffPlane F d).mem (pointAt U a) :=
      (localChart_mem_iff U P hUP a).mp hpq.1
    have hq : (Q.chart : AffPlane F d).mem (pointAt U a) :=
      (localChart_mem_iff U Q hUQ a).mp hpq.2
    rcases (hline.2 (pointAt U a)).mpr ⟨hp, hq⟩ with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply pointAt_injective U
    rw [pullbackLine_pointAt U ℓ hzero hdir t, ht]

/-- Plane-chart membership is invariant under equality of finite point sets. -/
theorem AffPlane.mem_iff_of_points_eq {p q : AffPlane F d}
    (hpts : p.points = q.points) (x : Fin d → F) :
    p.mem x ↔ q.mem x := by
  rw [← AffPlane.mem_points p x, hpts, AffPlane.mem_points q x]

/-- Line-intersection witnesses are invariant under replacing plane charts with equal point sets. -/
theorem AffPlane.lineIntersection_of_points_eq
    {p p' q q' : AffPlane F d} {ℓ : AffLine F d}
    (hp : p'.points = p.points) (hq : q'.points = q.points)
    (hline : p.lineIntersection q ℓ) :
    p'.lineIntersection q' ℓ := by
  refine ⟨hline.1, ?_⟩
  intro x
  rw [hline.2 x]
  constructor
  · intro hpq
    exact ⟨(AffPlane.mem_iff_of_points_eq hp x).mpr hpq.1,
      (AffPlane.mem_iff_of_points_eq hq x).mpr hpq.2⟩
  · intro hpq
    exact ⟨(AffPlane.mem_iff_of_points_eq hp x).mp hpq.1,
      (AffPlane.mem_iff_of_points_eq hq x).mp hpq.2⟩

/-- Agreement on an ambient contained-plane intersection pulls back to local coordinates. -/
theorem planesAgreeOnInter_localChart_of_containsPlane
    {U : RS97KFlat F d k} {P Q : RS97PlaneSet F d}
    (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q)
    {TP TQ : MvPolynomial (Fin 2) F}
    (hagree :
      planesAgreeOnInter TP TQ (P.chart : AffPlane F d) (Q.chart : AffPlane F d)) :
    planesAgreeOnInter TP TQ
      (localChart U P hUP : AffPlane F k) (localChart U Q hUQ : AffPlane F k) := by
  intro a st su hst hsu
  have hp :
      (P.chart : AffPlane F d).pointAt st = pointAt U a := by
    rw [← pointAt_localChart U P hUP st, hst]
  have hq :
      (Q.chart : AffPlane F d).pointAt su = pointAt U a := by
    rw [← pointAt_localChart U Q hUQ su, hsu]
  exact hagree (pointAt U a) st su hp hq

/--
Ambient pair acceptance for two planes contained in a `k`-flat pulls back to acceptance for the
local charts `localChart` constructed from that `k`-flat (not for an arbitrary
`RS97PlaneSet.chart` representative).
-/
theorem localChartPairAccepts_of_ambientPairAccepts
    {U : RS97KFlat F d k} {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F}
    {P Q : RS97PlaneSet F d} (hUP : ContainsPlane U P) (hUQ : ContainsPlane U Q)
    (haccept : rs97PlaneSetPairAccepts T (P, Q)) :
    ∃ ℓlocal : AffLine F k,
      (localChart U P hUP : AffPlane F k).lineIntersection
        (localChart U Q hUQ : AffPlane F k) ℓlocal ∧
      planesAgreeOnInter (T P) (T Q)
        (localChart U P hUP : AffPlane F k) (localChart U Q hUQ : AffPlane F k) := by
  rcases haccept with ⟨ℓ, hline, hagree⟩
  refine ⟨pullbackLine U ℓ
      (line_point_mem_kFlat_of_left_containsPlane hUP hline 0)
      (line_dir_mem_kFlat_of_pointAt_zero_one U ℓ
        (line_point_mem_kFlat_of_left_containsPlane hUP hline 0)
        (line_point_mem_kFlat_of_left_containsPlane hUP hline 1)), ?_, ?_⟩
  · exact lineIntersection_localChart_of_containsPlane hUP hUQ hline
  · exact planesAgreeOnInter_localChart_of_containsPlane hUP hUQ hagree

/-- Every pushed-forward local plane is contained in its ambient k-flat. -/
theorem containsPlane_pushforwardPlaneSet (U : RS97KFlat F d k) (Q : RS97PlaneSet F k) :
    ContainsPlane U (pushforwardPlaneSet U Q) := by
  intro x hx
  rw [pushforwardPlaneSet, AffPlane.mem_points] at hx
  rcases hx with ⟨st, rfl⟩
  rw [pushforwardChart_pointAt]
  exact pointAt_mem_carrier U ((Q.chart : AffPlane F k).pointAt st)

/-- Pulling back a pushed-forward local plane recovers its original local point set. -/
theorem pullbackPlanePoints_pushforwardPlaneSet (U : RS97KFlat F d k)
    (Q : RS97PlaneSet F k) :
    pullbackPlanePoints U (pushforwardPlaneSet U Q) = Q.1 := by
  classical
  ext a
  change a ∈ Finset.univ.filter
      (fun a : Fin k → F => pointAt U a ∈ (pushforwardPlaneSet U Q).1) ↔
    a ∈ Q.1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ha
    rw [pushforwardPlaneSet, AffPlane.mem_points] at ha
    rcases ha with ⟨st, hst⟩
    rw [pushforwardChart_pointAt] at hst
    have hlocal : (Q.chart : AffPlane F k).pointAt st = a :=
      pointAt_injective U hst
    rw [← Q.chart_points, AffPlane.mem_points]
    exact ⟨st, hlocal⟩
  · intro ha
    rw [← Q.chart_points, AffPlane.mem_points] at ha
    rcases ha with ⟨st, hst⟩
    rw [pushforwardPlaneSet, AffPlane.mem_points]
    refine ⟨st, ?_⟩
    rw [pushforwardChart_pointAt, hst]

/--
If a local plane has exactly the coordinate pullback of a contained ambient
plane, then pushing that local plane forward recovers the ambient plane.
-/
theorem pushforwardPlaneSet_eq_of_pullbackPlanePoints_eq (U : RS97KFlat F d k)
    (Q : RS97PlaneSet F k) (P : RS97PlaneSet F d) (hUP : ContainsPlane U P)
    (hQ : Q.1 = pullbackPlanePoints U P) :
    pushforwardPlaneSet U Q = P := by
  classical
  apply Subtype.ext
  ext x
  constructor
  · intro hx
    rw [pushforwardPlaneSet, AffPlane.mem_points] at hx
    rcases hx with ⟨st, hst⟩
    rw [pushforwardChart_pointAt] at hst
    have hQpoint : (Q.chart : AffPlane F k).pointAt st ∈ Q.1 :=
      chart_pointAt_mem_plane Q st
    have hpull : (Q.chart : AffPlane F k).pointAt st ∈ pullbackPlanePoints U P := by
      rwa [← hQ]
    rw [pullbackPlanePoints, Finset.mem_filter] at hpull
    exact hst ▸ hpull.2
  · intro hx
    have hxU : x ∈ U.carrier := hUP x hx
    let a : Fin k → F := pointCoord U x hxU
    have haQ : a ∈ Q.1 := by
      rw [hQ, pullbackPlanePoints, Finset.mem_filter]
      exact ⟨Finset.mem_univ a, by
        rw [pointAt_pointCoord U hxU]
        exact hx⟩
    have haChart : a ∈ (Q.chart : AffPlane F k).points := by
      rw [Q.chart_points]
      exact haQ
    rw [AffPlane.mem_points] at haChart
    rcases haChart with ⟨st, hst⟩
    rw [pushforwardPlaneSet, AffPlane.mem_points]
    refine ⟨st, ?_⟩
    rw [pushforwardChart_pointAt, hst, pointAt_pointCoord U hxU]

/-- Pulling back a contained ambient plane and pushing it forward recovers the plane. -/
theorem pushforwardPlaneSet_localPlaneSet (U : RS97KFlat F d k)
    (P : RS97PlaneSet F d) (hUP : ContainsPlane U P) :
    pushforwardPlaneSet U (localPlaneSet U P hUP) = P :=
  pushforwardPlaneSet_eq_of_pullbackPlanePoints_eq U (localPlaneSet U P hUP) P hUP
    (localPlaneSet_points_eq_pullback U P hUP)

/-- Pushing forward a plane of `F^k` and pulling it back recovers the plane. -/
theorem localPlaneSet_pushforwardPlaneSet (U : RS97KFlat F d k)
    (Q : RS97PlaneSet F k) :
    localPlaneSet U (pushforwardPlaneSet U Q) (containsPlane_pushforwardPlaneSet U Q) = Q := by
  apply Subtype.ext
  rw [localPlaneSet_points_eq_pullback, pullbackPlanePoints_pushforwardPlaneSet]

/-- The planes of `F^d` contained in a fixed `k`-flat `U`. -/
def ContainedPlaneSet (U : RS97KFlat F d k) : Type _ :=
  {P : RS97PlaneSet F d // ContainsPlane U P}

instance containedPlaneSetFintype (U : RS97KFlat F d k) : Fintype (ContainedPlaneSet U) := by
  classical
  unfold ContainedPlaneSet
  infer_instance

/--
Planes contained in a fixed ambient `k`-flat are equivalent to planes of the `k`-flat's local
coordinates `F^k`.
-/
noncomputable def containedPlaneEquivLocal (U : RS97KFlat F d k) :
    ContainedPlaneSet U ≃ RS97PlaneSet F k where
  toFun P := localPlaneSet U P.1 P.2
  invFun Q := ⟨pushforwardPlaneSet U Q, containsPlane_pushforwardPlaneSet U Q⟩
  left_inv P := by
    apply Subtype.ext
    exact pushforwardPlaneSet_localPlaneSet U P.1 P.2
  right_inv Q := localPlaneSet_pushforwardPlaneSet U Q

/-- Uniform averages over contained ambient planes are local `F^k` averages. -/
theorem avg_containedPlane_eq_local (U : RS97KFlat F d k)
    (f : ContainedPlaneSet U → ℝ) :
    Probability.avg f =
      Probability.avg (fun Q : RS97PlaneSet F k =>
        f ⟨pushforwardPlaneSet U Q, containsPlane_pushforwardPlaneSet U Q⟩) := by
  classical
  unfold Probability.avg
  rw [Fintype.card_congr (containedPlaneEquivLocal U)]
  congr 1
  calc
    ∑ x : ContainedPlaneSet U, f x =
        ∑ Q : RS97PlaneSet F k, f ((containedPlaneEquivLocal U).symm Q) := by
          rw [← Equiv.sum_comp (containedPlaneEquivLocal U).symm f]
    _ = ∑ Q : RS97PlaneSet F k,
        f ⟨pushforwardPlaneSet U Q, containsPlane_pushforwardPlaneSet U Q⟩ := by
          apply Finset.sum_congr rfl
          intro Q _hQ
          rfl

/-- Ordered pairs of planes contained in a fixed `k`-flat. -/
abbrev ContainedPlanePair (U : RS97KFlat F d k) : Type _ :=
  ContainedPlaneSet U × ContainedPlaneSet U

/--
Ordered contained-plane pairs in a fixed ambient k-flat are equivalent to
ordered local plane pairs in `F^k`.
-/
noncomputable def containedPlanePairEquivLocal (U : RS97KFlat F d k) :
    ContainedPlanePair U ≃ (RS97PlaneSet F k × RS97PlaneSet F k) :=
  Equiv.prodCongr (containedPlaneEquivLocal U) (containedPlaneEquivLocal U)

/-- Uniform averages over contained ambient plane pairs are local `F^k` pair averages. -/
theorem avg_containedPlanePair_eq_local (U : RS97KFlat F d k)
    (f : ContainedPlanePair U → ℝ) :
    Probability.avg f =
      Probability.avg (fun pq : RS97PlaneSet F k × RS97PlaneSet F k =>
        f (⟨pushforwardPlaneSet U pq.1, containsPlane_pushforwardPlaneSet U pq.1⟩,
          ⟨pushforwardPlaneSet U pq.2, containsPlane_pushforwardPlaneSet U pq.2⟩)) := by
  classical
  unfold Probability.avg
  rw [Fintype.card_congr (containedPlanePairEquivLocal U)]
  congr 1
  calc
    ∑ x : ContainedPlanePair U, f x =
        ∑ pq : RS97PlaneSet F k × RS97PlaneSet F k,
          f ((containedPlanePairEquivLocal U).symm pq) := by
          rw [← Equiv.sum_comp (containedPlanePairEquivLocal U).symm f]
    _ = ∑ pq : RS97PlaneSet F k × RS97PlaneSet F k,
        f (⟨pushforwardPlaneSet U pq.1, containsPlane_pushforwardPlaneSet U pq.1⟩,
          ⟨pushforwardPlaneSet U pq.2, containsPlane_pushforwardPlaneSet U pq.2⟩) := by
          apply Finset.sum_congr rfl
          intro pq _hpq
          cases pq
          rfl

/-- Event probabilities over contained ambient plane pairs are local pair probabilities. -/
theorem eventProb_containedPlanePair_eq_local (U : RS97KFlat F d k)
    (E : ContainedPlanePair U → Prop) :
    eventProb E =
      eventProb (fun pq : RS97PlaneSet F k × RS97PlaneSet F k =>
        E (⟨pushforwardPlaneSet U pq.1, containsPlane_pushforwardPlaneSet U pq.1⟩,
          ⟨pushforwardPlaneSet U pq.2, containsPlane_pushforwardPlaneSet U pq.2⟩)) := by
  classical
  unfold eventProb
  exact avg_containedPlanePair_eq_local U
    (fun pq : ContainedPlanePair U => if E pq then (1 : ℝ) else 0)

/-- Conditional finite probability is invariant under reindexing by an equivalence. -/
theorem conditionalEventProb_equiv_symm {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (space event : Ω → Prop) :
    conditionalEventProb space event =
      conditionalEventProb
        (fun ω' : Ω' => space (e.symm ω'))
        (fun ω' : Ω' => event (e.symm ω')) := by
  classical
  unfold conditionalEventProb
  have hnum :
      (Finset.univ.filter (fun x : Ω => space x ∧ event x)).card =
        (Finset.univ.filter
          (fun y : Ω' => space (e.symm y) ∧ event (e.symm y))).card := by
    rw [← Fintype.card_subtype (fun x : Ω => space x ∧ event x)]
    rw [← Fintype.card_subtype
      (fun y : Ω' => space (e.symm y) ∧ event (e.symm y))]
    apply Fintype.card_congr
    exact {
      toFun := fun x => ⟨e x.1, by simpa using x.2⟩
      invFun := fun y => ⟨e.symm y.1, y.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp
      right_inv := by
        intro y
        apply Subtype.ext
        simp
    }
  have hden :
      (Finset.univ.filter (fun x : Ω => space x)).card =
        (Finset.univ.filter (fun y : Ω' => space (e.symm y))).card := by
    rw [← Fintype.card_subtype (fun x : Ω => space x)]
    rw [← Fintype.card_subtype (fun y : Ω' => space (e.symm y))]
    apply Fintype.card_congr
    exact {
      toFun := fun x => ⟨e x.1, by simpa using x.2⟩
      invFun := fun y => ⟨e.symm y.1, y.2⟩
      left_inv := by
        intro x
        apply Subtype.ext
        simp
      right_inv := by
        intro y
        apply Subtype.ext
        simp
    }
  rw [hnum, hden]

/--
Conditional probability over a predicate space is uniform probability over the corresponding
finite subtype. No `Nonempty` assumption is needed: when the subtype is empty both sides are `0`
by the division-by-zero convention.
-/
theorem eventProb_subtype_eq_conditionalEventProb_noNonempty
    {Ω : Type*} [Fintype Ω] (space event : Ω → Prop) [DecidablePred space] :
    Probability.eventProb (fun x : {x : Ω // space x} => event x.1) =
      conditionalEventProb space event := by
  classical
  let A : Finset Ω := Finset.univ.filter (fun x : Ω => space x ∧ event x)
  let Asub : Finset {x : Ω // space x} :=
    Finset.univ.filter (fun x : {x : Ω // space x} => event x.1)
  let S : Finset Ω := Finset.univ.filter space
  have hSubprob : Probability.eventProb (fun x : {x : Ω // space x} => event x.1) =
      (Asub.card : ℝ) / (Fintype.card {x : Ω // space x} : ℝ) := by
    have heq : (fun x : {x : Ω // space x} => event x.1) =
        fun x : {x : Ω // space x} => x ∈ Asub := by
      funext x
      simp [Asub]
    rw [heq]
    exact Probability.eventProb_mem_finset Asub
  have hcardA : A.card = Asub.card := by
    unfold A Asub
    rw [← Fintype.card_subtype (fun x : Ω => space x ∧ event x)]
    rw [← Fintype.card_subtype (fun x : {x : Ω // space x} => event x.1)]
    apply Fintype.card_congr
    exact
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, by simpa using x.2.2⟩
        invFun := fun x => ⟨x.1.1, by exact ⟨x.1.2, x.2⟩⟩
        left_inv := by intro x; cases x; rfl
        right_inv := by intro x; cases x; rfl }
  have hcardS : S.card = Fintype.card {x : Ω // space x} := by
    unfold S
    rw [Fintype.card_subtype]
  rw [hSubprob]
  unfold conditionalEventProb
  have hcardAR : (A.card : ℝ) = (Asub.card : ℝ) := by exact_mod_cast hcardA
  have hcardSR : (S.card : ℝ) = (Fintype.card {x : Ω // space x} : ℝ) := by
    exact_mod_cast hcardS
  have hnum :
      ((Finset.univ.filter (fun x : Ω => space x ∧ event x)).card : ℝ) =
        (Asub.card : ℝ) := by
    simpa [A] using hcardAR
  have hden :
      ((Finset.univ.filter space).card : ℝ) =
        (Fintype.card {x : Ω // space x} : ℝ) := by
    simpa [S] using hcardSR
  rw [← hnum, ← hden]
  congr 1
  · exact_mod_cast congrArg Finset.card (by
      ext x
      constructor <;> intro hx <;>
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx)
  · exact_mod_cast congrArg Finset.card (by
      ext x
      constructor <;> intro hx <;>
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx)

/-- Conditional probability is monotone in the event under a fixed conditioning space. -/
theorem conditionalEventProb_mono_event {Ω : Type*} [Fintype Ω]
    {space event event' : Ω → Prop}
    (hmono : ∀ x : Ω, space x → event x → event' x) :
    conditionalEventProb space event ≤ conditionalEventProb space event' := by
  classical
  unfold conditionalEventProb
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, hmono x hx.1 hx.2⟩)

/--
Conditional probabilities over ordered contained-plane pairs are exactly local
conditional probabilities in the k-flat coordinates.
-/
theorem conditionalEventProb_containedPlanePair_eq_local (U : RS97KFlat F d k)
    (space event : ContainedPlanePair U → Prop) :
    conditionalEventProb space event =
      conditionalEventProb
        (fun pq : RS97PlaneSet F k × RS97PlaneSet F k =>
          space ((containedPlanePairEquivLocal U).symm pq))
        (fun pq : RS97PlaneSet F k × RS97PlaneSet F k =>
          event ((containedPlanePairEquivLocal U).symm pq)) :=
  conditionalEventProb_equiv_symm (containedPlanePairEquivLocal U) space event

/-- Restrict an ambient RS97 plane table to `F^k` through a `k`-flat: a plane `Q` of `F^k` gets
the entry of its push-forward. -/
def restrictTableToKFlat (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) :
    RS97PlaneSet F k → MvPolynomial (Fin 2) F :=
  fun Q => T (pushforwardPlaneSet U Q)

/--
A degree-`≤ r` ambient polynomial whose restriction to the chart of `P` is the table entry `T P`
(chosen by `Classical.choose`). It is used to re-express a table entry in another chart of the
same plane.
-/
noncomputable def ambientPlaneSetLocalExtension
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : RS97PlaneSet F d) :
    RS97Encoding F d r :=
  Classical.choose (RS97PlaneSet.exists_restrictsTo hTdeg P)

theorem ambientPlaneSetLocalExtension_restrictsTo
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) (P : RS97PlaneSet F d) :
    P.restrictsTo T (ambientPlaneSetLocalExtension hTdeg P) :=
  Classical.choose_spec (RS97PlaneSet.exists_restrictsTo hTdeg P)

/--
Restrict an ambient plane table to a `k`-flat, re-expressing each entry in the chart
`pushforwardChart U Q.chart` of the pushed-forward plane, via the local extension
`ambientPlaneSetLocalExtension`.

This is the restriction used for comparing pair samplers. `restrictTableToKFlat` keeps the
polynomial `T P`, which is parametrized by the chart chosen for the ambient plane `P`; that chart
may differ from the pushed-forward chart of `Q.chart`.
-/
noncomputable def rechartTableToKFlat (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (r : ℕ)
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    RS97PlaneSet F k → MvPolynomial (Fin 2) F :=
  fun Q =>
    restrictToPlanePolynomial
      ((ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U Q) :
          RS97Encoding F d r) : MvPolynomial (Fin d) F)
      (pushforwardChart U Q.chart : AffPlane F d)

/-- The `k`-flat restriction `rechartTableToKFlat` preserves the plane-degree bound. -/
theorem rechartTableToKFlat_degreeLE (U : RS97KFlat F d k)
    {T : RS97PlaneSet F d → MvPolynomial (Fin 2) F} {r : ℕ}
    (hTdeg : RS97PlaneSetTableDegreeLE T r) :
    RS97PlaneSetTableDegreeLE (rechartTableToKFlat U T r hTdeg) r := by
  intro Q
  exact (restrictToPlanePolynomial_totalDegree_le
    ((ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U Q) :
        RS97Encoding F d r) : MvPolynomial (Fin d) F)
    (pushforwardChart U Q.chart : AffPlane F d)).trans
      (ambientPlaneSetLocalExtension hTdeg (pushforwardPlaneSet U Q)).property

/-- The plane of `F^k` corresponding to a plane contained in `U`. -/
noncomputable def containedLocalPlane (U : RS97KFlat F d k)
    (P : ContainedPlaneSet U) : RS97PlaneSet F k :=
  localPlaneSet U P.1 P.2

/-- The line-intersection sampler condition on pairs of planes contained in `U`, computed on
the local charts in `F^k`. -/
def containedCoordinatePairSpace (U : RS97KFlat F d k)
    (pq : ContainedPlanePair U) : Prop :=
  ((containedLocalPlane U pq.1).chart : AffPlane F k).intersectByLine
    ((containedLocalPlane U pq.2).chart : AffPlane F k)

instance containedCoordinateLinePairFintype (U : RS97KFlat F d k) :
    Fintype {pq : ContainedPlanePair U // containedCoordinatePairSpace U pq} := by
  classical
  infer_instance

/-- Plane-pair acceptance for planes contained in `U`, computed on the local planes with the
restricted table `restrictTableToKFlat U T`. -/
def containedCoordinatePairAccepts (U : RS97KFlat F d k)
    (T : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (pq : ContainedPlanePair U) : Prop :=
  rs97PlaneSetPairAccepts (restrictTableToKFlat U T)
    (containedLocalPlane U pq.1, containedLocalPlane U pq.2)

/-- Ambient line-intersection of contained planes implies local coordinate line-intersection. -/
theorem containedCoordinatePairSpace_of_ambient_intersectByLine
    {U : RS97KFlat F d k} {P Q : ContainedPlaneSet U}
    (hinter : (P.1.chart : AffPlane F d).intersectByLine (Q.1.chart : AffPlane F d)) :
    containedCoordinatePairSpace U (P, Q) := by
  rcases hinter with ⟨ℓ, hline⟩
  let ℓlocal : AffLine F k := pullbackLine U ℓ
      (line_point_mem_kFlat_of_left_containsPlane P.2 hline 0)
      (line_dir_mem_kFlat_of_pointAt_zero_one U ℓ
        (line_point_mem_kFlat_of_left_containsPlane P.2 hline 0)
        (line_point_mem_kFlat_of_left_containsPlane P.2 hline 1))
  have hlocal :
      (localChart U P.1 P.2 : AffPlane F k).lineIntersection
        (localChart U Q.1 Q.2 : AffPlane F k) ℓlocal :=
    lineIntersection_localChart_of_containsPlane P.2 Q.2 hline
  refine ⟨ℓlocal, ?_⟩
  refine AffPlane.lineIntersection_of_points_eq
    (p := (localChart U P.1 P.2 : AffPlane F k))
    (p' := ((containedLocalPlane U P).chart : AffPlane F k))
    (q := (localChart U Q.1 Q.2 : AffPlane F k))
    (q' := ((containedLocalPlane U Q).chart : AffPlane F k)) ?_ ?_ hlocal
  · rw [RS97PlaneSet.chart_points]
    rfl
  · rw [RS97PlaneSet.chart_points]
    rfl

/-- The pushed-forward chart of a contained local plane has the original ambient point set. -/
theorem pushforwardChart_containedLocalPlane_points_eq
    (U : RS97KFlat F d k) (P : ContainedPlaneSet U) :
    (pushforwardChart U (containedLocalPlane U P).chart : AffPlane F d).points = P.1.1 := by
  have hpush := congrArg Subtype.val (pushforwardPlaneSet_localPlaneSet U P.1 P.2)
  exact hpush

/--
Local line-intersection of two contained planes pushes forward to ambient line-intersection of the
original planes.
-/
theorem ambient_intersectByLine_of_containedCoordinatePairSpace
    {U : RS97KFlat F d k} {P Q : ContainedPlaneSet U}
    (hspace : containedCoordinatePairSpace U (P, Q)) :
    (P.1.chart : AffPlane F d).intersectByLine (Q.1.chart : AffPlane F d) := by
  rcases hspace with ⟨ℓlocal, hlineLocal⟩
  rcases intersectByLine_pushforwardChart U ⟨ℓlocal, hlineLocal⟩ with
    ⟨ℓambient, hlineAmbient⟩
  refine ⟨ℓambient, ?_⟩
  refine AffPlane.lineIntersection_of_points_eq
    (p := (pushforwardChart U (containedLocalPlane U P).chart : AffPlane F d))
    (p' := (P.1.chart : AffPlane F d))
    (q := (pushforwardChart U (containedLocalPlane U Q).chart : AffPlane F d))
    (q' := (Q.1.chart : AffPlane F d)) ?_ ?_ hlineAmbient
  · rw [RS97PlaneSet.chart_points]
    exact (pushforwardChart_containedLocalPlane_points_eq U P).symm
  · rw [RS97PlaneSet.chart_points]
    exact (pushforwardChart_containedLocalPlane_points_eq U Q).symm

/--
For planes contained in a fixed `k`-flat, the local line-intersection condition is equivalent to
the ambient RS97 line-intersection condition.
-/
theorem containedCoordinatePairSpace_iff_ambient_intersectByLine
    (U : RS97KFlat F d k) (P Q : ContainedPlaneSet U) :
    containedCoordinatePairSpace U (P, Q) ↔
      (P.1.chart : AffPlane F d).intersectByLine (Q.1.chart : AffPlane F d) := by
  constructor
  · exact ambient_intersectByLine_of_containedCoordinatePairSpace
  · exact containedCoordinatePairSpace_of_ambient_intersectByLine


/-- Affine `k`-flats exist in `F^d` whenever `k ≤ d`. -/
theorem rs97KFlat_nonempty {k : ℕ} (hkd : k ≤ d) :
    Nonempty (RS97KFlat F d k) := by
  classical
  let f : (Fin k → F) →ₗ[F] (Fin d → F) :=
    { toFun := fun v i => if h : (i : ℕ) < k then v ⟨i, h⟩ else 0
      map_add' := by
        intro v w
        funext i
        by_cases h : (i : ℕ) < k <;> simp [h]
      map_smul' := by
        intro c v
        funext i
        by_cases h : (i : ℕ) < k <;> simp [h] }
  have hinj : Function.Injective f := by
    intro v w hvw
    funext j
    have hj := congrFun hvw ⟨(j : ℕ), lt_of_lt_of_le j.2 hkd⟩
    simpa [f, j.2] using hj
  refine ⟨⟨⟨LinearMap.range f, ?_⟩, Submodule.Quotient.mk 0⟩⟩
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]


end RS97KFlat

end

end
end PCP.RazSafra
