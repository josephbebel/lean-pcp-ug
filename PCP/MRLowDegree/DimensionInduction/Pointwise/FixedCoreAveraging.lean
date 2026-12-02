import PCP.MRLowDegree.DimensionInduction.Pointwise.FixedCore
import PCP.MRLowDegree.Section6.NondegenerateQuotient

/-!
# Averaging the fixed-core pointwise acceptance

This file proves the reindexing part of the pointwise selection step (Lemma 6.3 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*) for the fixed-core
plane sampler.  For a fixed bivariate point `u`, moving the base point of a represented plane
sample to the point queried at `u` is a bijection of samples, and pointwise acceptance at `u`
becomes base-point acceptance after this shift
(`plowDimFixedCorePointwiseAccept_iff_shifted_base_accept`).  Hence the average pointwise
acceptance equals the consistency of the patched fixed-core plane tester
(`plowDimFixedCorePointwiseAccept_avg_eq_consistency`), and the numerical inputs
`PlowDimFixedCorePointwiseSelectionContracts` yield `MRLemma9PointwiseSelectionData`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Shift a represented plane sample so that the coordinate `u` becomes the base point. -/
def plowDimFixedCorePointwiseShift
    (sample : PlowDimPlanePointSample K F m) (u : Fin 2 → F) :
    PlowDimPlanePointSample K F m :=
  (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u,
    sample.2.1, sample.2.2)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Move the base point of a sample back by `u 0 • y₁ + u 1 • y₂`; the inverse of
`plowDimFixedCorePointwiseShift`. -/
def plowDimFixedCorePointwiseUnshift
    (u : Fin 2 → F) (sample : PlowDimPlanePointSample K F m) :
    PlowDimPlanePointSample K F m :=
  (sample.1 - u 0 • embeddedDirection (F := F) sample.2.1 -
      u 1 • embeddedDirection (F := F) sample.2.2,
    sample.2.1, sample.2.2)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Shifting by a fixed bivariate coordinate is a finite equivalence of samples. -/
def plowDimFixedCorePointwiseShiftEquiv (u : Fin 2 → F) :
    PlowDimPlanePointSample K F m ≃ PlowDimPlanePointSample K F m where
  toFun sample := plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u
  invFun sample := plowDimFixedCorePointwiseUnshift (K := K) (F := F) (m := m) u sample
  left_inv := by
    intro sample
    rcases sample with ⟨x, y₁, y₂⟩
    apply Prod.ext
    · ext i
      simp [plowDimFixedCorePointwiseShift, plowDimFixedCorePointwiseUnshift,
        plowDimPlanePointQuery, spacePointLinearCombination,
        spacePointCoordinatePlaneParam, spacePointBaseCoord, spacePointPlaneDirOne,
        spacePointPlaneDirTwo, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      ring
    · rfl
  right_inv := by
    intro sample
    rcases sample with ⟨x, y₁, y₂⟩
    apply Prod.ext
    · ext i
      simp [plowDimFixedCorePointwiseShift, plowDimFixedCorePointwiseUnshift,
        plowDimPlanePointQuery, spacePointLinearCombination,
        spacePointCoordinatePlaneParam, spacePointBaseCoord, spacePointPlaneDirOne,
        spacePointPlaneDirTwo, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      ring
    · rfl

omit [DecidableEq F] [Fintype Fˣ] in
/-- Uniform probabilities are invariant under the fixed pointwise base shift. -/
theorem eventProb_plowDimFixedCorePointwiseShift_eq
    (E : PlowDimPlanePointSample K F m → Prop) (u : Fin 2 → F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      E (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)) =
        eventProb E := by
  classical
  unfold eventProb Probability.avg
  congr 1
  exact Fintype.sum_equiv
    (plowDimFixedCorePointwiseShiftEquiv (K := K) (F := F) (m := m) u)
    (fun sample : PlowDimPlanePointSample K F m =>
      if E (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) then
        (1 : ℝ)
      else
        0)
    (fun sample : PlowDimPlanePointSample K F m => if E sample then (1 : ℝ) else 0)
    (fun _sample => rfl)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
After the base of a represented plane sample is shifted to a coordinate point, the recovered
fixed-core base point changes only by a combination of the two sampled directions.
-/
theorem planePointBasePointFromQuery_pointwiseShift
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (u : Fin 2 → F) :
    planePointBasePointFromQuery (K := K) (F := F) (m := m)
        (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u)
        c sample.2.1 sample.2.2 =
      planePointBasePointFromQuery (K := K) (F := F) (m := m)
          sample.1 c sample.2.1 sample.2.2 +
        ((c.1 : F)⁻¹ * u 0) • embeddedDirection (F := F) sample.2.1 +
        ((c.1 : F)⁻¹ * u 1) • embeddedDirection (F := F) sample.2.2 := by
  rcases sample with ⟨x, y₁, y₂⟩
  ext i
  simp [plowDimPlanePointQuery, planePointBasePointFromQuery,
    spacePointLinearCombination, spacePointCoordinatePlaneParam,
    spacePointBaseCoord, spacePointPlaneDirOne, spacePointPlaneDirTwo,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  field_simp [c.1.ne_zero]
  ring

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Recovered dependency is invariant under pointwise base shifts. -/
theorem plowDimFixedCoreRecoveredDependent_pointwiseShift_iff
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (u : Fin 2 → F) :
    plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c
        (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) ↔
      plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample := by
  rw [plowDimFixedCorePointwiseShift, plowDimFixedCoreRecoveredDependent,
    plowDimFixedCoreRecoveredDependent, planePointBasePointFromQuery_pointwiseShift]
  change
    ¬ spacePointIndependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) (m := m)
            sample.1 c sample.2.1 sample.2.2 +
          ((c.1 : F)⁻¹ * u 0) • embeddedDirection (F := F) sample.2.1 +
          ((c.1 : F)⁻¹ * u 1) • embeddedDirection (F := F) sample.2.2)
        sample.2.1 sample.2.2 ↔
      ¬ spacePointIndependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) (m := m)
          sample.1 c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2
  exact not_congr
    (spacePointIndependent_base_add_direction_combo_iff
      (K := K) (F := F)
      (planePointBasePointFromQuery (K := K) (F := F) (m := m)
        sample.1 c sample.2.1 sample.2.2)
      sample.2.1 sample.2.2
      ((c.1 : F)⁻¹ * u 0) ((c.1 : F)⁻¹ * u 1))

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The recovered subspace is unchanged by pointwise base shifting. -/
theorem spacePointSubspaceOfView_recovered_pointwiseShift_eq
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (u : Fin 2 → F) :
    spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c
          (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)) =
      spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c sample) := by
  apply Subtype.ext
  change
    spacePointSpanOfVectors (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) (m := m)
          (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u)
          c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2 =
      spacePointSpanOfVectors (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) (m := m)
          sample.1 c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2
  rw [planePointBasePointFromQuery_pointwiseShift]
  exact
    spacePointSpanOfVectors_base_add_direction_combo_eq
      (K := K) (F := F) (m := m)
      (planePointBasePointFromQuery (K := K) (F := F) (m := m)
        sample.1 c sample.2.1 sample.2.2)
      sample.2.1 sample.2.2
      ((c.1 : F)⁻¹ * u 0) ((c.1 : F)⁻¹ * u 1)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The unpatched fixed-core plane oracle has the same value at coordinate `u` as
the shifted sample has at its base coordinate.
-/
theorem deterministicPlanePointOracleOfSpacePointAtCore_eval_pointwiseShift
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (u : Fin 2 → F) :
    MvPolynomial.eval u
        (deterministicPlanePointOracleOfSpacePointAtCore
          (K := K) (F := F) (m := m) (d0 := d0) A c sample) =
      MvPolynomial.eval (plowDimPlanePointParam F)
        (deterministicPlanePointOracleOfSpacePointAtCore
          (K := K) (F := F) (m := m) (d0 := d0) A c
          (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)) := by
  let shifted :=
    plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u
  let q := plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u
  have horig :=
    deterministicPlanePointOracleOfSpacePointAtCore_eval
      (K := K) (F := F) (m := m) (d0 := d0) A c sample u
  have hshift :=
    deterministicPlanePointOracleOfSpacePointAtCore_eval
      (K := K) (F := F) (m := m) (d0 := d0) A c shifted
      (plowDimPlanePointParam F)
  have hpoint_orig :
      spacePointLinearCombination (K := K) (F := F)
          (plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c sample)
          sample.2.1 sample.2.2
          (spacePointCoordinatePlaneParam (F := F)
            (planePointCoreParam (F := F) c)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u) =
        q := by
    rw [← plowDimSection6FixedCorePlanePoint_shift_eq_corePlanePoint
      (K := K) (F := F) (m := m) c sample u]
    rw [plowDimSection6FixedCorePlanePoint_shift_eq_samplePlanePoint
      (K := K) (F := F) (m := m) c sample u]
    rfl
  have hpoint_shift :
      spacePointLinearCombination (K := K) (F := F)
          (plowDimSection6FixedCoreRecoveredBase
            (K := K) (F := F) (m := m) c shifted)
          shifted.2.1 shifted.2.2
          (spacePointCoordinatePlaneParam (F := F)
            (planePointCoreParam (F := F) c)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
            (plowDimPlanePointParam F)) =
        q := by
    dsimp [shifted, q, plowDimFixedCorePointwiseShift]
    rw [show
        spacePointCoordinatePlaneParam (F := F)
            (planePointCoreParam (F := F) c)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
            (plowDimPlanePointParam F) =
          planePointCoreParam (F := F) c by
        funext i
        fin_cases i <;>
          simp [spacePointCoordinatePlaneParam, plowDimPlanePointParam,
            spacePointPlaneDirOne, spacePointPlaneDirTwo, planePointCoreParam]]
    exact spacePointLinearCombination_planePointBasePointFromQuery
      (K := K) (F := F) (m := m)
      (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u)
      c sample.2.1 sample.2.2
  have hsub :
      spacePointSubspaceOfView (K := K) (F := F) (m := m)
          (plowDimSection6FixedCoreRecoveredView
            (K := K) (F := F) (m := m) c shifted) =
        spacePointSubspaceOfView (K := K) (F := F) (m := m)
          (plowDimSection6FixedCoreRecoveredView
            (K := K) (F := F) (m := m) c sample) := by
    dsimp [shifted]
    exact spacePointSubspaceOfView_recovered_pointwiseShift_eq
      (K := K) (F := F) (m := m) c sample u
  have hxOrig :
      q ∈ (spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c sample)).1 := by
    rw [← hpoint_orig]
    exact spacePointLinearCombination_mem_span
      (K := K) (F := F)
      (plowDimSection6FixedCoreRecoveredBase
        (K := K) (F := F) (m := m) c sample)
      sample.2.1 sample.2.2
      (spacePointCoordinatePlaneParam (F := F)
        (planePointCoreParam (F := F) c)
        (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F) u)
  have hxShift :
      q ∈ (spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c shifted)).1 := by
    rw [← hpoint_shift]
    exact spacePointLinearCombination_mem_span
      (K := K) (F := F)
      (plowDimSection6FixedCoreRecoveredBase
        (K := K) (F := F) (m := m) c shifted)
      shifted.2.1 shifted.2.2
      (spacePointCoordinatePlaneParam (F := F)
        (planePointCoreParam (F := F) c)
        (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
        (plowDimPlanePointParam F))
  have hvalue :=
    DeterministicSpacePointOracle.value_eq_of_subspace_eq
      (K := K) (F := F) (m := m) (d0 := d0) A
      (S := spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c sample))
      (T := spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (plowDimSection6FixedCoreRecoveredView
          (K := K) (F := F) (m := m) c shifted))
      (x := q) hsub.symm hxOrig hxShift
  rw [horig, hshift]
  simpa [hpoint_orig, hpoint_shift] using hvalue

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
If the recovered chart is independent, the patched fixed-core plane oracle at coordinate `u`
agrees with the shifted sample's patched oracle at its base coordinate.
-/
theorem deterministicPlanePointOracleOfSpacePointAtCorePatched_eval_pointwiseShift_of_not_dependent
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (u : Fin 2 → F)
    (hdep :
      ¬ plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample) :
    MvPolynomial.eval u
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample) =
      MvPolynomial.eval (plowDimPlanePointParam F)
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c
          (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u)) := by
  have hshift :
      ¬ plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c
        (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) := by
    simpa [plowDimFixedCoreRecoveredDependent_pointwiseShift_iff
      (K := K) (F := F) (m := m) c sample u] using hdep
  have hdep_raw :
      ¬ spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) (m := m)
          sample.1 c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2 := by
    simpa [plowDimFixedCoreRecoveredDependent] using hdep
  have hshift_raw :
      ¬ spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) (m := m)
          (plowDimFixedCorePointwiseShift
            (K := K) (F := F) (m := m) sample u).1
          c
          (plowDimFixedCorePointwiseShift
            (K := K) (F := F) (m := m) sample u).2.1
          (plowDimFixedCorePointwiseShift
            (K := K) (F := F) (m := m) sample u).2.2)
        (plowDimFixedCorePointwiseShift
          (K := K) (F := F) (m := m) sample u).2.1
        (plowDimFixedCorePointwiseShift
          (K := K) (F := F) (m := m) sample u).2.2 := by
    simpa [plowDimFixedCoreRecoveredDependent] using hshift
  simp [deterministicPlanePointOracleOfSpacePointAtCorePatched,
    hdep_raw, hshift_raw,
    deterministicPlanePointOracleOfSpacePointAtCore_eval_pointwiseShift
      (K := K) (F := F) (m := m) (d0 := d0) A c sample u]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Pointwise fixed-core acceptance at coordinate `u` is exactly ordinary
base-point plane acceptance after shifting the represented sample to `u`.
-/
theorem plowDimFixedCorePointwiseAccept_iff_shifted_base_accept
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (u : Fin 2 → F) :
    plowDimFixedCorePointwiseAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample u ↔
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c)
        (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) := by
  classical
  by_cases hdep :
    plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample
  · have hshift :
        plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c
          (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) := by
      simpa [plowDimFixedCoreRecoveredDependent_pointwiseShift_iff
        (K := K) (F := F) (m := m) c sample u] using hdep
    constructor
    · intro _h
      right
      have hshift_raw :
          spacePointDependent (K := K) (F := F)
            (planePointBasePointFromQuery (K := K) (F := F) (m := m)
              (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u)
              c sample.2.1 sample.2.2)
            sample.2.1 sample.2.2 := by
        simpa [plowDimFixedCoreRecoveredDependent, plowDimFixedCorePointwiseShift] using hshift
      simp [deterministicPlanePointOracleOfSpacePointAtCorePatched,
        plowDimFixedCorePointwiseShift, hshift_raw]
    · intro _h
      exact Or.inl hdep
  · have heval :=
      deterministicPlanePointOracleOfSpacePointAtCorePatched_eval_pointwiseShift_of_not_dependent
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample u hdep
    constructor
    · intro h
      rcases h with hdep' | hvalue
      · exact False.elim (hdep hdep')
      · right
        simpa [plowDimFixedCorePointwiseShift, heval] using hvalue
    · intro h
      rcases h with hbad | hvalue
      · have hshift_dep :
          plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c
            (plowDimFixedCorePointwiseShift (K := K) (F := F) (m := m) sample u) := by
          exact manifoldDirectionPairBad_imp_spacePointDependent
            (K := K) (F := F) (m := m)
            ((planePointBasePointFromQuery
              (K := K) (F := F) (m := m)
              (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u)
              c sample.2.1 sample.2.2),
              sample.2.1, sample.2.2) (by
                change manifoldDirectionPairBad
                  (K := K) (F := F) (m := m)
                  (plowDimPlanePointQuery (K := K) (F := F) (m := m) sample u, sample.2)
                exact hbad)
        have hdep' :
          plowDimFixedCoreRecoveredDependent (K := K) (F := F) (m := m) c sample := by
          simpa [plowDimFixedCoreRecoveredDependent_pointwiseShift_iff
            (K := K) (F := F) (m := m) c sample u] using hshift_dep
        exact False.elim (hdep hdep')
      · right
        simpa [plowDimFixedCorePointwiseShift, heval] using hvalue

omit [DecidableEq F] [Fintype Fˣ] in
/--
For each fixed bivariate coordinate `u`, the probability of pointwise acceptance at `u` equals the
consistency of the patched fixed-core plane tester.
-/
theorem eventProb_plowDimFixedCorePointwiseAccept_eq_consistency
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (u : Fin 2 → F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimFixedCorePointwiseAccept
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample u) =
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c).consistency := by
  classical
  let BaseAccept : PlowDimPlanePointSample K F m → Prop := fun sample =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := m) (d0 := d0) B A c) sample
  have hpred :
      (fun sample : PlowDimPlanePointSample K F m =>
        plowDimFixedCorePointwiseAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample u) =
        (fun sample : PlowDimPlanePointSample K F m =>
          BaseAccept
            (plowDimFixedCorePointwiseShift
              (K := K) (F := F) (m := m) sample u)) := by
    funext sample
    exact propext
      (plowDimFixedCorePointwiseAccept_iff_shifted_base_accept
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample u)
  rw [hpred]
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        BaseAccept
          (plowDimFixedCorePointwiseShift
            (K := K) (F := F) (m := m) sample u))
        = eventProb BaseAccept :=
          eventProb_plowDimFixedCorePointwiseShift_eq
            (K := K) (F := F) (m := m) BaseAccept u
    _ = (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0) B A c).consistency := by
          rfl

omit [DecidableEq F] [Fintype Fˣ] in
/--
The average over samples of the pointwise acceptance probability equals the consistency of the
patched fixed-core plane tester `plowDimLemma9FixedCorePatchedSurface`.
-/
theorem plowDimFixedCorePointwiseAccept_avg_eq_consistency
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      eventProb (fun u : Fin 2 → F =>
        plowDimFixedCorePointwiseAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample u)) =
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c).consistency := by
  classical
  let E : PlowDimPlanePointSample K F m × (Fin 2 → F) → Prop := fun pair =>
    plowDimFixedCorePointwiseAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c pair.1 pair.2
  calc
    Probability.avg (fun sample : PlowDimPlanePointSample K F m =>
      eventProb (fun u : Fin 2 → F =>
        plowDimFixedCorePointwiseAccept
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample u))
        = eventProb E := by
          rw [eventProb_prod_eq_avg_right]
    _ = Probability.avg (fun u : Fin 2 → F =>
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            E (sample, u))) := by
          rw [eventProb_prod_eq_avg_left]
    _ = Probability.avg (fun _u : Fin 2 → F =>
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := m) (d0 := d0) B A c).consistency) := by
          apply Probability.avg_eq_of_const
          intro u
          exact eventProb_plowDimFixedCorePointwiseAccept_eq_consistency
            (K := K) (F := F) (m := m) (d0 := d0) B A c u
    _ = (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0) B A c).consistency := by
          unfold Probability.avg
          simp [Finset.sum_const, nsmul_eq_mul]

/--
The selection data `MRLemma9PointwiseSelectionData` for the fixed-core plane sampler, used in the
Claim 1-to-Claim 2 step of the proof of Lemma 9.1.  Acceptance, explanation and density are the
fixed-core pointwise ones; the average-acceptance identity is
`plowDimFixedCorePointwiseAccept_avg_eq_consistency`, and coverage, variance and the numerical
constraints come from the given `PlowDimFixedCorePointwiseSelectionContracts`.
-/
def PlowDimFixedCorePointwiseSelectionContracts.toSelectionData
    (contracts :
      PlowDimFixedCorePointwiseSelectionContracts K F m d0 B A c) :
    MRLemma9PointwiseSelectionData K F
      (PlowDimPlanePointSample K F m) (Fin 2 → F)
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c) d0 where
  Accept :=
    plowDimFixedCorePointwiseAccept
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  Explains :=
    plowDimPlanePointFixedCoreExplains
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  density :=
    plowDimFixedCorePointwiseDensity
      (K := K) (F := F) (m := m) B c
  delta := contracts.delta
  eps := contracts.eps
  eta := contracts.eta
  eps_nonneg := contracts.eps_pos.le
  eta_nonneg := contracts.eta_nonneg
  delta_twoeps_le_loss := contracts.delta_twoeps_le_loss
  acceptance_avg_eq :=
    plowDimFixedCorePointwiseAccept_avg_eq_consistency
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  pointwise_full := contracts.pointwise_full
  explains_density := by
    intro Good P sample _hP hExplains
    exact
      plowDimFixedCorePointwiseAcceptMass_le_density_of_explains
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample hExplains
  deviation_budget := contracts.deviation_budget
  deviation := by
    intro Good P _hP
    have hdev :=
      plowDimFixedCorePointwiseDensity_deviation_le_of_variance
        (K := K) (F := F) (m := m) B c P
        contracts.eps_pos (contracts.variance P)
    have hquot :
        contracts.eta * contracts.eps ^ (2 : ℕ) /
            contracts.eps ^ (2 : ℕ) = contracts.eta := by
      field_simp [ne_of_gt contracts.eps_pos]
    exact hdev.trans_eq hquot

end

end
end PCP.MRLowDegree
