import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import PCP.MRLowDegree.DimensionInduction.Pointwise.FixedCore
import PCP.MRLowDegree.Section6.NondegenerateQuotient
import PCP.MRLowDegree.SpacePoint.Randomization.Charts
import PCP.MRLowDegree.SpacePoint.FlatIndexed.Base

/-!
# A base model on a two-flat from one subspace-vs-point chart

This file constructs the dimension-two base model `PlowDimFixedCorePatchedTwoFlatBaseModel`
(for the induction in the proof of Lemma 9.1 of Moshkovitz–Raz, *Sub-constant error low degree
test of almost-linear size*) on a two-flat that is the fixed-core coordinate plane inside one
chart `(z, y₁, y₂)` of the subspace-vs-point ("SpacePoint") test with independent directions.
The witness is the trivariate local polynomial that the deterministic oracle assigns to the
chart, pulled back to the fixed-core coordinate plane
(`plowDimFixedCorePatchedTwoFlatBaseModel_of_spacePointChart`).  The geometric input is
`fixedCoreSpacePointTwoFlat_liftPlanePointSample_subspace_geometry`: a nondegenerate sample of
the plane, lifted to the ambient space, spans the same subspace as the chart.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Lifting a represented two-dimensional plane sample through a represented flat
commutes with evaluating the bivariate query coordinate.
-/
theorem SubfieldAffineFlat.point_plowDimPlanePointQuery_liftPlanePointSample
    (s : SubfieldAffineFlat K F 2 m)
    (sample : PlowDimPlanePointSample K F 2) (u : Fin 2 → F) :
    s.point (plowDimPlanePointQuery (K := K) (F := F) (m := 2) sample u) =
      plowDimPlanePointQuery (K := K) (F := F) (m := m)
        (s.liftPlanePointSample sample) u := by
  ext j
  simp [plowDimPlanePointQuery, spacePointLinearCombination,
    spacePointCoordinatePlaneParam, spacePointBaseCoord,
    spacePointPlaneDirOne, spacePointPlaneDirTwo,
    SubfieldAffineFlat.point, SubfieldAffineFlat.directionVector,
    subfieldCoordinateCombination, SubfieldAffineFlat.liftDirection,
    embeddedDirection, Fin.sum_univ_two, mul_add, mul_comm, mul_left_comm]
  ring

omit [Algebra K F] [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
A direction pair that is not bad is linearly independent over the subfield.
-/
theorem linearIndependent_pair_of_not_manifoldDirectionPairBad
    (sample : PlowDimPlanePointSample K F m)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) :
    LinearIndependent K
      (fun i : Fin 2 => if i = 0 then sample.2.1 else sample.2.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum i
  have hy₁_ne : sample.2.1 ≠ 0 := by
    intro hzero
    exact hgood (Or.inl hzero)
  have hy₂_not : sample.2.2 ∉ (K ∙ sample.2.1) := by
    intro hmem
    exact hgood (Or.inr hmem)
  rw [Fin.sum_univ_two] at hsum
  simp only [↓reduceIte] at hsum
  by_cases hcoeff₂ : coeff 1 = 0
  · have hvec : coeff 0 • sample.2.1 = 0 := by
      simpa [hcoeff₂] using hsum
    have hcoeff₀ : coeff 0 = 0 := by
      exact (smul_eq_zero.mp hvec).resolve_right hy₁_ne
    fin_cases i <;> assumption
  · have hy₂_span : sample.2.2 ∈ (K ∙ sample.2.1) := by
      rw [Submodule.mem_span_singleton]
      refine ⟨- (coeff 1)⁻¹ * coeff 0, ?_⟩
      ext j
      have hrel := congrFun hsum j
      simp at hrel
      have hrel' : - (coeff 0 * sample.2.1 j) = coeff 1 * sample.2.2 j := by
        rw [neg_eq_iff_add_eq_zero]
        simpa [add_comm, add_left_comm, add_assoc] using hrel
      apply mul_left_cancel₀ hcoeff₂
      calc
        coeff 1 * (((- (coeff 1)⁻¹ * coeff 0) • sample.2.1) j) =
            - (coeff 0 * sample.2.1 j) := by
          simp [mul_assoc]
          field_simp [hcoeff₂]
        _ = coeff 1 * sample.2.2 j := hrel'
    exact False.elim (hy₂_not hy₂_span)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The two direction vectors of a chart with independent directions remain linearly independent
after embedding in the large field.
-/
theorem spacePointIndependent_directionPair
    {z : ManifoldAmbient F m} {y₁ y₂ : ManifoldDirection K m}
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂) :
    LinearIndependent F
      (fun i : Fin 2 =>
        if i = 0 then embeddedDirection (F := F) y₁
        else embeddedDirection (F := F) y₂) := by
  classical
  rw [spacePointIndependent, Fintype.linearIndependent_iff] at hind
  rw [Fintype.linearIndependent_iff]
  intro coeff hsum i
  let coeff3 : Fin 3 → F := fun j =>
    if j = 0 then 0 else if j = 1 then coeff 0 else coeff 1
  have hsum3 :
      ∑ j : Fin 3, coeff3 j •
          spacePointGenerator (K := K) (F := F) z y₁ y₂ j = 0 := by
    rw [Fin.sum_univ_three]
    rw [Fin.sum_univ_two] at hsum
    ext t
    simp [coeff3, spacePointGenerator, Pi.add_apply, Pi.smul_apply] at hsum ⊢
    exact congrFun hsum t
  have hcoeff := hind coeff3 hsum3
  fin_cases i
  · simpa [coeff3] using hcoeff 1
  · simpa [coeff3] using hcoeff 2

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The bivariate polynomial on the fixed-core coordinate plane of the chart `(z, y₁, y₂)`: the
oracle's trivariate local polynomial on the chart, pulled back along the coordinate plane
through the fixed-core parameter of `c`.
-/
def fixedCoreSpacePointTwoFlatWitness
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) :
    MvPolynomial (Fin 2) F :=
  spacePointCoordinatePlanePullback (F := F)
    (planePointCoreParam (F := F) c)
    (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
    (A.toLowDegreeManifoldLDTOracle (z, y₁, y₂))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The witness `fixedCoreSpacePointTwoFlatWitness` has total degree at most `d0`. -/
theorem fixedCoreSpacePointTwoFlatWitness_totalDegree_le
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) :
    (fixedCoreSpacePointTwoFlatWitness
      (K := K) (F := F) (m := m) (d0 := d0) A c z y₁ y₂).totalDegree ≤ d0 := by
  exact
    DeterministicSpacePointOracle.coordinatePlanePullback_totalDegree_le
      (K := K) (F := F) (m := m) (d0 := d0) A (z, y₁, y₂)
      (planePointCoreParam (F := F) c)
      (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The represented flat directions are exactly the tangent directions of the
fixed-core coordinate two-flat inside the SpacePoint chart.
-/
theorem fixedCoreSpacePointTwoFlat_directionVector_eq
    (s : SubfieldAffineFlat K F 2 m)
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (hflat :
      ∀ u : Fin 2 → F,
        s.point u =
          spacePointLinearCombination (K := K) (F := F) z y₁ y₂
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u))
    (a : Fin 2 → F) :
    s.directionVector a =
      a 0 • embeddedDirection (F := F) y₁ +
        a 1 • embeddedDirection (F := F) y₂ := by
  calc
    s.directionVector a = s.point a - s.point 0 := by
      ext j
      simp [SubfieldAffineFlat.point, SubfieldAffineFlat.directionVector,
        subfieldCoordinateCombination]
    _ =
        spacePointLinearCombination (K := K) (F := F) z y₁ y₂
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) a) -
          spacePointLinearCombination (K := K) (F := F) z y₁ y₂
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) 0) := by
      rw [hflat a, hflat 0]
    _ = a 0 • embeddedDirection (F := F) y₁ +
        a 1 • embeddedDirection (F := F) y₂ := by
      ext j
      simp [spacePointLinearCombination, spacePointCoordinatePlaneParam,
        planePointCoreParam, spacePointPlaneDirOne, spacePointPlaneDirTwo,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      ring

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Lifted coordinate directions are the corresponding linear combinations
of the two SpacePoint chart directions. -/
theorem fixedCoreSpacePointTwoFlat_liftDirection_eq
    (s : SubfieldAffineFlat K F 2 m)
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (hflat :
      ∀ u : Fin 2 → F,
        s.point u =
          spacePointLinearCombination (K := K) (F := F) z y₁ y₂
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u))
    (v : ManifoldDirection K 2) :
    embeddedDirection (F := F) (s.liftDirection v) =
      algebraMap K F (v 0) • embeddedDirection (F := F) y₁ +
        algebraMap K F (v 1) • embeddedDirection (F := F) y₂ := by
  rw [show embeddedDirection (F := F) (s.liftDirection v) =
      s.directionVector (fun i => algebraMap K F (v i)) by
    exact SubfieldAffineFlat.embeddedSubfieldVector_liftDirection s v]
  exact fixedCoreSpacePointTwoFlat_directionVector_eq
    (K := K) (F := F) s c z y₁ y₂ hflat (fun i => algebraMap K F (v i))

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
For a coordinate-plane sample whose direction pair is not bad, the two lifted directions span
the same direction plane over the large field as the two chart directions.
-/
theorem fixedCoreSpacePointTwoFlat_liftedDirectionSpan_eq
    (s : SubfieldAffineFlat K F 2 m)
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (hflat :
      ∀ u : Fin 2 → F,
        s.point u =
          spacePointLinearCombination (K := K) (F := F) z y₁ y₂
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u))
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (sample : PlowDimPlanePointSample K F 2)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample) :
    Submodule.span F (Set.range
        (fun i : Fin 2 => if i = 0 then
          embeddedDirection (F := F) (s.liftDirection sample.2.1)
        else embeddedDirection (F := F) (s.liftDirection sample.2.2))) =
      Submodule.span F (Set.range
        (fun i : Fin 2 => if i = 0 then
          embeddedDirection (F := F) y₁
        else embeddedDirection (F := F) y₂)) := by
  classical
  let liftDirs : Fin 2 → ManifoldAmbient F m := fun i => if i = 0 then
    embeddedDirection (F := F) (s.liftDirection sample.2.1)
  else embeddedDirection (F := F) (s.liftDirection sample.2.2)
  let stableDirs : Fin 2 → ManifoldAmbient F m := fun i => if i = 0 then
    embeddedDirection (F := F) y₁
  else embeddedDirection (F := F) y₂
  have hgood_lift :
      ¬ manifoldDirectionPairBad (K := K) (F := F) (m := m)
        (s.liftPlanePointSample sample) := by
    intro hbad
    exact hgood ((SubfieldAffineFlat.manifoldDirectionPairBad_liftPlanePointSample_iff
      (K := K) (F := F) s sample).1 hbad)
  have hLiftK : LinearIndependent K
      (fun i : Fin 2 => if i = 0 then
        (s.liftPlanePointSample sample).2.1
      else (s.liftPlanePointSample sample).2.2) :=
    linearIndependent_pair_of_not_manifoldDirectionPairBad
      (K := K) (F := F) (m := m) (s.liftPlanePointSample sample) hgood_lift
  have hLiftF : LinearIndependent F liftDirs := by
    have h := linearIndependent_embeddedSubfieldVector_of_linearIndependent
      (K := K) (F := F)
      (y := fun i : Fin 2 => if i = 0 then
        (s.liftPlanePointSample sample).2.1
      else (s.liftPlanePointSample sample).2.2) hLiftK
    convert h using 1
    funext i j
    by_cases hi : i = 0 <;>
      simp [liftDirs, hi, embeddedDirection, embeddedSubfieldVector]
  have hStableF : LinearIndependent F stableDirs := by
    simpa [stableDirs] using
      (spacePointIndependent_directionPair (K := K) (F := F) (m := m) hind)
  have hle : Submodule.span F (Set.range liftDirs) ≤
      Submodule.span F (Set.range stableDirs) := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · have hy₁_mem : embeddedDirection (F := F) y₁ ∈
          Submodule.span F (Set.range stableDirs) :=
        Submodule.subset_span ⟨0, by simp [stableDirs]⟩
      have hy₂_mem : embeddedDirection (F := F) y₂ ∈
          Submodule.span F (Set.range stableDirs) :=
        Submodule.subset_span ⟨1, by simp [stableDirs]⟩
      change embeddedDirection (F := F) (s.liftDirection sample.2.1) ∈
        Submodule.span F (Set.range stableDirs)
      rw [fixedCoreSpacePointTwoFlat_liftDirection_eq
        (K := K) (F := F) s c z y₁ y₂ hflat sample.2.1]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ hy₁_mem)
        (Submodule.smul_mem _ _ hy₂_mem)
    · have hy₁_mem : embeddedDirection (F := F) y₁ ∈
          Submodule.span F (Set.range stableDirs) :=
        Submodule.subset_span ⟨0, by simp [stableDirs]⟩
      have hy₂_mem : embeddedDirection (F := F) y₂ ∈
          Submodule.span F (Set.range stableDirs) :=
        Submodule.subset_span ⟨1, by simp [stableDirs]⟩
      change embeddedDirection (F := F) (s.liftDirection sample.2.2) ∈
        Submodule.span F (Set.range stableDirs)
      rw [fixedCoreSpacePointTwoFlat_liftDirection_eq
        (K := K) (F := F) s c z y₁ y₂ hflat sample.2.2]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ hy₁_mem)
        (Submodule.smul_mem _ _ hy₂_mem)
  have hfin : Module.finrank F (Submodule.span F (Set.range liftDirs)) =
      Module.finrank F (Submodule.span F (Set.range stableDirs)) := by
    rw [finrank_span_eq_card hLiftF, finrank_span_eq_card hStableF]
  have heq := Submodule.eq_of_le_of_finrank_eq hle hfin
  simpa [liftDirs, stableDirs] using heq

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Change of coordinates on the fixed-core two-flat.  If `s` is the fixed-core coordinate plane of
a chart `(z, y₁, y₂)` with independent directions, then every sample of `s` whose direction pair
is not bad lifts to a sample whose recovered view is not dependent and spans the same subspace
as the chart `(z, y₁, y₂)`.
-/
theorem fixedCoreSpacePointTwoFlat_liftPlanePointSample_subspace_geometry
    (s : SubfieldAffineFlat K F 2 m)
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (hflat :
      ∀ u : Fin 2 → F,
        s.point u =
          spacePointLinearCombination (K := K) (F := F) z y₁ y₂
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u))
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (sample : PlowDimPlanePointSample K F 2)
    (hgood : ¬ manifoldDirectionPairBad (K := K) (F := F) (m := 2) sample) :
    ¬ plowDimFixedCoreRecoveredDependent
        (K := K) (F := F) (m := m) c (s.liftPlanePointSample sample) ∧
      spacePointSubspaceOfView (K := K) (F := F) (m := m)
          (plowDimSection6FixedCoreRecoveredView
            (K := K) (F := F) (m := m) c (s.liftPlanePointSample sample)) =
        spacePointSubspaceOfView (K := K) (F := F) (m := m) (z, y₁, y₂) := by
  classical
  let lifted := s.liftPlanePointSample sample
  let recView :=
    plowDimSection6FixedCoreRecoveredView (K := K) (F := F) (m := m) c lifted
  let stableView : ManifoldLDTView K F m := (z, y₁, y₂)
  let liftDirs : Fin 2 → ManifoldAmbient F m := fun i => if i = 0 then
    embeddedDirection (F := F) lifted.2.1
  else embeddedDirection (F := F) lifted.2.2
  let stableDirs : Fin 2 → ManifoldAmbient F m := fun i => if i = 0 then
    embeddedDirection (F := F) y₁
  else embeddedDirection (F := F) y₂
  have hdirSpan : Submodule.span F (Set.range liftDirs) =
      Submodule.span F (Set.range stableDirs) := by
    simpa [liftDirs, stableDirs, lifted] using
      fixedCoreSpacePointTwoFlat_liftedDirectionSpan_eq
        (K := K) (F := F) (m := m) s c z y₁ y₂ hflat hind sample hgood
  have hLiftSpan_le_rec : Submodule.span F (Set.range liftDirs) ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · change embeddedDirection (F := F) lifted.2.1 ∈
        spacePointSpanOfVectors (K := K) (F := F) recView.1 recView.2.1 recView.2.2
      unfold spacePointSpanOfVectors
      exact Submodule.subset_span (by simp [recView, plowDimSection6FixedCoreRecoveredView])
    · change embeddedDirection (F := F) lifted.2.2 ∈
        spacePointSpanOfVectors (K := K) (F := F) recView.1 recView.2.1 recView.2.2
      unfold spacePointSpanOfVectors
      exact Submodule.subset_span (by simp [recView, plowDimSection6FixedCoreRecoveredView])
  have hStableSpan_le_stable : Submodule.span F (Set.range stableDirs) ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    fin_cases i
    · change embeddedDirection (F := F) y₁ ∈
        spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂
      unfold spacePointSpanOfVectors
      exact Submodule.subset_span (by simp)
    · change embeddedDirection (F := F) y₂ ∈
        spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂
      unfold spacePointSpanOfVectors
      exact Submodule.subset_span (by simp)
  have hLiftSpan_le_stable : Submodule.span F (Set.range liftDirs) ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    rw [hdirSpan]
    exact hStableSpan_le_stable
  have hy₁_rec : embeddedDirection (F := F) y₁ ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    apply hLiftSpan_le_rec
    rw [hdirSpan]
    exact Submodule.subset_span ⟨0, by simp [stableDirs]⟩
  have hy₂_rec : embeddedDirection (F := F) y₂ ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    apply hLiftSpan_le_rec
    rw [hdirSpan]
    exact Submodule.subset_span ⟨1, by simp [stableDirs]⟩
  have hlift₁_stable : embeddedDirection (F := F) lifted.2.1 ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    apply hLiftSpan_le_stable
    exact Submodule.subset_span ⟨0, by simp [liftDirs]⟩
  have hlift₂_stable : embeddedDirection (F := F) lifted.2.2 ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    apply hLiftSpan_le_stable
    exact Submodule.subset_span ⟨1, by simp [liftDirs]⟩
  have hx_stable :
      lifted.1 ∈ spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    change s.point sample.1 ∈ spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂
    rw [hflat sample.1]
    exact spacePointLinearCombination_mem_span (K := K) (F := F) z y₁ y₂ _
  have hrecBase_stable :
      recView.1 ∈ spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    change planePointBasePointFromQuery (K := K) (F := F)
        lifted.1 c lifted.2.1 lifted.2.2 ∈
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView
    unfold planePointBasePointFromQuery
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _
        (Submodule.sub_mem _ hx_stable (Submodule.smul_mem _ _ hlift₁_stable))
        (Submodule.smul_mem _ _ hlift₂_stable))
  have hrec_le_stable :
      spacePointSpanOfView (K := K) (F := F) (m := m) recView ≤
        spacePointSpanOfView (K := K) (F := F) (m := m) stableView := by
    change spacePointSpanOfVectors (K := K) (F := F) recView.1 recView.2.1 recView.2.2 ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView
    unfold spacePointSpanOfVectors
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hrecBase_stable
    · exact hlift₁_stable
    · exact hlift₂_stable
  have hx_rec : lifted.1 ∈ spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    rw [← spacePointLinearCombination_planePointBasePointFromQuery
      (K := K) (F := F) (m := m) lifted.1 c lifted.2.1 lifted.2.2]
    exact spacePointLinearCombination_mem_span (K := K) (F := F)
      recView.1 recView.2.1 recView.2.2 (planePointCoreParam (F := F) c)
  have hc0z_eq : (c.1 : F) • z =
      lifted.1 - ((c.2.1 + sample.1 0) • embeddedDirection (F := F) y₁ +
        (c.2.2 + sample.1 1) • embeddedDirection (F := F) y₂) := by
    change (c.1 : F) • z =
      s.point sample.1 - ((c.2.1 + sample.1 0) • embeddedDirection (F := F) y₁ +
        (c.2.2 + sample.1 1) • embeddedDirection (F := F) y₂)
    rw [hflat sample.1]
    ext j
    simp [spacePointLinearCombination, spacePointCoordinatePlaneParam,
      planePointCoreParam, spacePointPlaneDirOne, spacePointPlaneDirTwo,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  have hc0z_rec :
      (c.1 : F) • z ∈ spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    rw [hc0z_eq]
    exact Submodule.sub_mem _ hx_rec
      (Submodule.add_mem _
        (Submodule.smul_mem _ _ hy₁_rec)
        (Submodule.smul_mem _ _ hy₂_rec))
  have hz_rec : z ∈ spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    have hscaled := Submodule.smul_mem
      (spacePointSpanOfView (K := K) (F := F) (m := m) recView)
      ((c.1 : F)⁻¹) hc0z_rec
    simpa [smul_smul, c.1.ne_zero] using hscaled
  have hstable_le_rec :
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView ≤
        spacePointSpanOfView (K := K) (F := F) (m := m) recView := by
    change spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂ ≤
      spacePointSpanOfView (K := K) (F := F) (m := m) recView
    unfold spacePointSpanOfVectors
    rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hz_rec
    · exact hy₁_rec
    · exact hy₂_rec
  have hspan : spacePointSpanOfView (K := K) (F := F) (m := m) recView =
      spacePointSpanOfView (K := K) (F := F) (m := m) stableView :=
    le_antisymm hrec_le_stable hstable_le_rec
  have hsub : spacePointSubspaceOfView (K := K) (F := F) (m := m) recView =
      spacePointSubspaceOfView (K := K) (F := F) (m := m) stableView :=
    spacePointSubspaceOfView_eq_of_span_eq (K := K) (F := F) (m := m) hspan
  have hrec_ind : spacePointIndependent (K := K) (F := F)
      recView.1 recView.2.1 recView.2.2 := by
    rw [spacePointIndependent, linearIndependent_iff_card_eq_finrank_span]
    have hfinStable : Module.finrank F (Submodule.span F
        (Set.range (spacePointGenerator (K := K) (F := F) z y₁ y₂))) = 3 := by
      simpa [Fintype.card_fin] using
        (finrank_span_eq_card (R := F)
          (b := spacePointGenerator (K := K) (F := F) z y₁ y₂) hind)
    have hfinRec : Module.finrank F (Submodule.span F
        (Set.range (spacePointGenerator (K := K) (F := F)
          recView.1 recView.2.1 recView.2.2))) = 3 := by
      rw [← spacePointSpanOfVectors_eq_generator_span]
      change Module.finrank F (spacePointSpanOfView (K := K) (F := F) (m := m) recView) = 3
      rw [hspan]
      change Module.finrank F (spacePointSpanOfVectors (K := K) (F := F) z y₁ y₂) = 3
      rw [spacePointSpanOfVectors_eq_generator_span]
      exact hfinStable
    simpa [Set.finrank, Fintype.card_fin] using hfinRec.symm
  refine ⟨?_, ?_⟩
  · intro hdep
    exact hdep hrec_ind
  · simpa [recView, stableView, lifted] using hsub

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The base model on a two-flat `s` that coincides pointwise with the fixed-core coordinate plane
of a chart `(z, y₁, y₂)` with independent directions, assuming `d0 < |F|`.  The witness is
`fixedCoreSpacePointTwoFlatWitness`; agreement is proved only on samples with independent
directions, as `PlowDimFixedCorePatchedTwoFlatBaseModel` requires.
-/
def plowDimFixedCorePatchedTwoFlatBaseModel_of_spacePointChart
    (s : SubfieldAffineFlat K F 2 m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    (hfield : ((d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hind : spacePointIndependent (K := K) (F := F) z y₁ y₂)
    (hflat :
      ∀ u : Fin 2 → F,
        s.point u =
          spacePointLinearCombination (K := K) (F := F) z y₁ y₂
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)) :
    PlowDimFixedCorePatchedTwoFlatBaseModel
      (K := K) (F := F) (m := m) (d0 := d0) s B A c where
  witness :=
    fixedCoreSpacePointTwoFlatWitness
      (K := K) (F := F) (m := m) (d0 := d0) A c z y₁ y₂
  degree_le :=
    fixedCoreSpacePointTwoFlatWitness_totalDegree_le
      (K := K) (F := F) (m := m) (d0 := d0) A c z y₁ y₂
  field_size := hfield
  local_eval := by
    intro sample hgood u
    classical
    let lifted := s.liftPlanePointSample sample
    have hgeom :=
      fixedCoreSpacePointTwoFlat_liftPlanePointSample_subspace_geometry
        (K := K) (F := F) (m := m) s c z y₁ y₂ hflat hind sample hgood
    have hnondep :
        ¬ plowDimFixedCoreRecoveredDependent
            (K := K) (F := F) (m := m) c lifted := hgeom.1
    have hsub :
        spacePointSubspaceOfView (K := K) (F := F) (m := m)
            (plowDimSection6FixedCoreRecoveredView
              (K := K) (F := F) (m := m) c lifted) =
          spacePointSubspaceOfView (K := K) (F := F) (m := m) (z, y₁, y₂) :=
      hgeom.2
    have hcore_query :
        spacePointLinearCombination (K := K) (F := F)
            (plowDimSection6FixedCoreRecoveredBase
              (K := K) (F := F) (m := m) c lifted)
            lifted.2.1 lifted.2.2
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u) =
          s.point (plowDimPlanePointQuery
            (K := K) (F := F) (m := 2) sample u) := by
      calc
        spacePointLinearCombination (K := K) (F := F)
            (plowDimSection6FixedCoreRecoveredBase
              (K := K) (F := F) (m := m) c lifted)
            lifted.2.1 lifted.2.2
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u) =
          plowDimSection6FixedCorePlanePoint
            (K := K) (F := F) (m := m) c
            (plowDimSection6FixedCoreRecoveredBase
              (K := K) (F := F) (m := m) c lifted)
            lifted.2.1 lifted.2.2
            (plowDimSection6FixedCoreShiftCoord (F := F) c u) := by
            rw [plowDimSection6FixedCorePlanePoint_shift_eq_corePlanePoint]
        _ = plowDimPlanePointQuery (K := K) (F := F) (m := m) lifted u := by
            rw [plowDimSection6FixedCorePlanePoint_shift_eq_samplePlanePoint]
            rfl
        _ = s.point (plowDimPlanePointQuery
              (K := K) (F := F) (m := 2) sample u) := by
            rw [← SubfieldAffineFlat.point_plowDimPlanePointQuery_liftPlanePointSample]
    have hpoint :
        spacePointLinearCombination (K := K) (F := F) z y₁ y₂
            (spacePointCoordinatePlaneParam (F := F)
              (planePointCoreParam (F := F) c)
              (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
              (plowDimPlanePointQuery
                (K := K) (F := F) (m := 2) sample u)) =
          s.point (plowDimPlanePointQuery
            (K := K) (F := F) (m := 2) sample u) := by
      exact (hflat (plowDimPlanePointQuery
        (K := K) (F := F) (m := 2) sample u)).symm
    have hleft :
        MvPolynomial.eval u
            (fixedCorePatchedTwoFlatLocalPolynomial
              (K := K) (F := F) (d0 := d0) s B A c sample) =
          A.value
            (spacePointSubspaceOfView (K := K) (F := F) (m := m)
              (plowDimSection6FixedCoreRecoveredView
                (K := K) (F := F) (m := m) c lifted))
            ⟨spacePointLinearCombination (K := K) (F := F)
                (plowDimSection6FixedCoreRecoveredBase
                  (K := K) (F := F) (m := m) c lifted)
                lifted.2.1 lifted.2.2
                (spacePointCoordinatePlaneParam (F := F)
                  (planePointCoreParam (F := F) c)
                  (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u),
              spacePointLinearCombination_mem_span (K := K) (F := F)
                (plowDimSection6FixedCoreRecoveredBase
                  (K := K) (F := F) (m := m) c lifted)
                lifted.2.1 lifted.2.2
                (spacePointCoordinatePlaneParam (F := F)
                  (planePointCoreParam (F := F) c)
                  (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)⟩ := by
      have hnondep_raw :
          ¬ spacePointDependent (K := K) (F := F)
            (planePointBasePointFromQuery (K := K) (F := F) (m := m)
              lifted.1 c lifted.2.1 lifted.2.2)
            lifted.2.1 lifted.2.2 := by
        simpa [plowDimFixedCoreRecoveredDependent] using hnondep
      rw [fixedCorePatchedTwoFlatLocalPolynomial]
      rw [show
          deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c lifted =
            deterministicPlanePointOracleOfSpacePointAtCore
              (K := K) (F := F) (m := m) (d0 := d0) A c lifted by
        simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hnondep_raw]]
      exact deterministicPlanePointOracleOfSpacePointAtCore_eval
        (K := K) (F := F) (m := m) (d0 := d0) A c lifted u
    have hright :
        MvPolynomial.eval u
            (plowDimPlanePointGlobalRestriction
              (K := K) (F := F) (m := 2)
              (fixedCoreSpacePointTwoFlatWitness
                (K := K) (F := F) (m := m) (d0 := d0) A c z y₁ y₂) sample) =
          A.value (spacePointSubspaceOfView (K := K) (F := F) (m := m) (z, y₁, y₂))
            ⟨spacePointLinearCombination (K := K) (F := F) z y₁ y₂
                (spacePointCoordinatePlaneParam (F := F)
                  (planePointCoreParam (F := F) c)
                  (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
                  (plowDimPlanePointQuery
                    (K := K) (F := F) (m := 2) sample u)),
              spacePointLinearCombination_mem_span (K := K) (F := F) z y₁ y₂
                (spacePointCoordinatePlaneParam (F := F)
                  (planePointCoreParam (F := F) c)
                  (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
                  (plowDimPlanePointQuery
                    (K := K) (F := F) (m := 2) sample u))⟩ := by
      rw [eval_plowDimPlanePointGlobalRestriction_at]
      rw [fixedCoreSpacePointTwoFlatWitness]
      rw [DeterministicSpacePointOracle.eval_coordinatePlanePullback]
    rw [hleft, hright]
    have hxRecovered :
        s.point (plowDimPlanePointQuery
            (K := K) (F := F) (m := 2) sample u) ∈
          (spacePointSubspaceOfView (K := K) (F := F) (m := m)
            (plowDimSection6FixedCoreRecoveredView
              (K := K) (F := F) (m := m) c lifted)).1 := by
      rw [← hcore_query]
      exact spacePointLinearCombination_mem_span (K := K) (F := F)
        (plowDimSection6FixedCoreRecoveredBase
          (K := K) (F := F) (m := m) c lifted)
        lifted.2.1 lifted.2.2
        (spacePointCoordinatePlaneParam (F := F)
          (planePointCoreParam (F := F) c)
          (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)
    have hxStable :
        s.point (plowDimPlanePointQuery
            (K := K) (F := F) (m := 2) sample u) ∈
          (spacePointSubspaceOfView (K := K) (F := F) (m := m) (z, y₁, y₂)).1 := by
      rw [← hpoint]
      exact spacePointLinearCombination_mem_span (K := K) (F := F) z y₁ y₂
        (spacePointCoordinatePlaneParam (F := F)
          (planePointCoreParam (F := F) c)
          (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
          (plowDimPlanePointQuery
            (K := K) (F := F) (m := 2) sample u))
    have hvalue :=
      DeterministicSpacePointOracle.value_eq_of_subspace_eq
        (K := K) (F := F) (m := m) (d0 := d0) A
        (S := spacePointSubspaceOfView (K := K) (F := F) (m := m)
          (plowDimSection6FixedCoreRecoveredView
            (K := K) (F := F) (m := m) c lifted))
        (T := spacePointSubspaceOfView (K := K) (F := F) (m := m) (z, y₁, y₂))
        hsub hxRecovered hxStable
    simpa [hcore_query, hpoint] using hvalue

end

end
end PCP.MRLowDegree
