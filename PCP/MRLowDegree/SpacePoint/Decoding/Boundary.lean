import PCP.MRLowDegree.SpacePoint.Subspace
import Codes.ListDecoding.LocalDecoding
import PCP.MRLowDegree.SpacePoint.PlaneRestriction
import PCP.MRLowDegree.SpacePoint.Decoding.ConsolidationPrereqs
import PCP.MRLowDegree.Theorem21.Surface
import PCP.MRLowDegree.Section9.SurfaceInduction
import PCP.MRLowDegree.Section5.LineEventVariance

/-!
# Lemmas 9.1 and 10.1--10.2 for the deterministic space-vs-point test

This file states the plane-vs-point decoding theorem of Moshkovitz--Raz (MR), "Sub-Constant
Error Low Degree Test of Almost Linear Size", Lemma 9.1 (the Raz--Safra dimension induction),
in the form needed for the deterministic SpacePoint test, and derives the sampler comparison of
Lemma 10.1 and the list and sampler data of Lemma 10.2 from it.  The finite patched-word and
outside-heavy-list consequences are proved in `PCP.MRLowDegree.SpacePoint.Decoding.Patching`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller Probability Codes Codes.ReedMuller


noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the decoding loss is already at least `1`, the decoder conclusion is
immediate from `eventProb ≤ 1` by choosing the zero polynomial.
-/
theorem exists_decoder_of_one_le_error
    {Ω : Type*} [Fintype Ω]
    (B : ManifoldAmbient F m → F) (Accept : Ω → Prop)
    {D : ℕ} {err : ℝ} (herr : 1 ≤ err) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ D ∧ eventProb Accept - err ≤ lowDegreeAgreementProb B P := by
  refine ⟨0, by simp, ?_⟩
  have hprob : eventProb Accept ≤ 1 := eventProb_le_one Accept
  have hagree_nonneg :
      0 ≤ lowDegreeAgreementProb B (0 : MvPolynomial (Fin m) F) :=
    eventProb_nonneg _
  linarith

omit [DecidableEq F] [Fintype Fˣ] in
/--
If the displayed decoding residual is already nonpositive, the decoder
conclusion is immediate from the zero polynomial, so the MR/Raz--Safra
induction and list-production arguments are needed only when the residual is
positive.
-/
theorem exists_decoder_of_eventProb_le_error
    {Ω : Type*} [Fintype Ω]
    (B : ManifoldAmbient F m → F) (Accept : Ω → Prop)
    {D : ℕ} {err : ℝ} (herr : eventProb Accept ≤ err) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ D ∧ eventProb Accept - err ≤ lowDegreeAgreementProb B P := by
  refine ⟨0, by simp, ?_⟩
  have hagree_nonneg :
      0 ≤ lowDegreeAgreementProb B (0 : MvPolynomial (Fin m) F) :=
    eventProb_nonneg _
  linarith

/-- The represented plane sample `(x, y₁, y₂)` (base point and two directions) used in MR
Lemma 9.1. -/
abbrev PlowDimPlanePointSample
    (K F : Type*) [Field K] [Field F] (m : ℕ) :=
  ManifoldAmbient F m × ManifoldDirection K m × ManifoldDirection K m

/-- A represented plane oracle with bivariate degree `≤ d0` answers. -/
structure PlowDimPlanePointOracle
    (K F : Type*) [Field K] [Field F] (m d0 : ℕ) where
  poly : PlowDimPlanePointSample K F m → MvPolynomial (Fin 2) F
  degree_le : ∀ sample, (poly sample).totalDegree ≤ d0

namespace PlowDimPlanePointOracle

instance : CoeFun (PlowDimPlanePointOracle K F m d0)
    (fun _ => PlowDimPlanePointSample K F m → MvPolynomial (Fin 2) F) where
  coe A := A.poly

end PlowDimPlanePointOracle

/-- In the plane-vs-point tester, the queried point is the plane base point. -/
def plowDimPlanePointParam (F : Type*) [Zero F] : Fin 2 → F :=
  fun _ => 0

/-- The coordinate of the queried point in a SpacePoint chart. -/
def spacePointBaseCoord (F : Type*) [Zero F] [One F] : Fin 3 → F :=
  fun i => if i = 0 then 1 else 0

/-- The first direction coordinate used by the plane through the queried point. -/
def spacePointPlaneDirOne (F : Type*) [Zero F] [One F] : Fin 3 → F :=
  fun i => if i = 1 then 1 else 0

/-- The second direction coordinate used by the plane through the queried point. -/
def spacePointPlaneDirTwo (F : Type*) [Zero F] [One F] : Fin 3 → F :=
  fun i => if i = 2 then 1 else 0

omit [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The zero point in the standard coordinate plane is the chart base point. -/
theorem spacePointCoordinatePlaneParam_base_zero :
    spacePointCoordinatePlaneParam (F := F)
        (spacePointBaseCoord F) (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
        (plowDimPlanePointParam F) =
      spacePointBaseCoord F := by
  funext i
  fin_cases i <;>
    simp [spacePointCoordinatePlaneParam, plowDimPlanePointParam,
      spacePointBaseCoord, spacePointPlaneDirOne, spacePointPlaneDirTwo]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
theorem spacePointLinearCombination_baseCoord
    (x : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m) :
    spacePointLinearCombination (K := K) (F := F) x y₁ y₂
        (spacePointBaseCoord F) = x := by
  ext i
  simp [spacePointLinearCombination, spacePointBaseCoord]

/--
The plane oracle obtained from a deterministic SpacePoint oracle by
restricting the local trivariate polynomial to the affine plane through the
queried point and the two sampled directions.
-/
def deterministicPlanePointOracleOfSpacePoint
    (A : DeterministicSpacePointOracle K F m d0) :
    PlowDimPlanePointOracle K F m d0 where
  poly sample :=
    spacePointCoordinatePlanePullback (F := F)
      (spacePointBaseCoord F) (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
      (A.toLowDegreeManifoldLDTOracle sample)
  degree_le sample :=
    DeterministicSpacePointOracle.coordinatePlanePullback_totalDegree_le
      (K := K) (F := F) (m := m) (d0 := d0) A sample
      (spacePointBaseCoord F) (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The restricted plane oracle evaluates at the plane base point to the
subspace-indexed SpacePoint value of that queried point.
-/
theorem deterministicPlanePointOracleOfSpacePoint_eval_base
    (A : DeterministicSpacePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F m) :
    MvPolynomial.eval (plowDimPlanePointParam F)
        (deterministicPlanePointOracleOfSpacePoint
          (K := K) (F := F) (m := m) (d0 := d0) A sample) =
      A.value (spacePointSubspaceOfView (K := K) (F := F) (m := m) sample)
        ⟨sample.1, by
          rw [← spacePointLinearCombination_baseCoord
            (K := K) (F := F) sample.1 sample.2.1 sample.2.2]
          exact spacePointLinearCombination_mem_span
            (K := K) (F := F) sample.1 sample.2.1 sample.2.2
            (spacePointBaseCoord F)⟩ := by
  classical
  let combo : ManifoldAmbient F m :=
    spacePointLinearCombination (K := K) (F := F) sample.1 sample.2.1 sample.2.2
      (spacePointBaseCoord F)
  have hcombo : combo = sample.1 := by
    dsimp [combo]
    exact spacePointLinearCombination_baseCoord
      (K := K) (F := F) sample.1 sample.2.1 sample.2.2
  have hbase :
      MvPolynomial.eval (plowDimPlanePointParam F)
          (deterministicPlanePointOracleOfSpacePoint
            (K := K) (F := F) (m := m) (d0 := d0) A sample) =
        A.value (spacePointSubspaceOfView (K := K) (F := F) (m := m) sample)
          ⟨combo, by
            dsimp [combo]
            exact spacePointLinearCombination_mem_span
              (K := K) (F := F) sample.1 sample.2.1 sample.2.2
              (spacePointBaseCoord F)⟩ := by
    rw [deterministicPlanePointOracleOfSpacePoint,
      DeterministicSpacePointOracle.eval_coordinatePlanePullback,
      spacePointCoordinatePlaneParam_base_zero]
  rw [hbase]
  congr 1
  exact Subtype.ext hcombo

/--
The represented plane sample with the fixed nonzero parameter `t₀ = 1`,
`t₁ = t₂ = 0`.
-/
def planePointBaseNonzeroSample
    (sample : PlowDimPlanePointSample K F m) :
    ManifoldLDTNonzeroSample K F m :=
  ((1 : Fˣ), sample.1, sample.2.1, sample.2.2, 0, 0)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem manifoldNonzeroQuery_planePointBaseNonzeroSample
    (sample : PlowDimPlanePointSample K F m) :
    manifoldNonzeroQuery (K := K) (F := F) (m := m)
        (planePointBaseNonzeroSample (K := K) (F := F) (m := m) sample) =
      sample.1 := by
  ext i
  simp [planePointBaseNonzeroSample, manifoldNonzeroQuery, manifoldNonzeroToFull,
    manifoldQuery, ManifoldLDTRest.z, ManifoldLDTRest.y₁, ManifoldLDTRest.y₂,
    ManifoldLDTRest.t₁, ManifoldLDTRest.t₂, Pi.add_apply]

omit [Algebra K F] [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem manifoldNonzeroView_planePointBaseNonzeroSample
    (sample : PlowDimPlanePointSample K F m) :
    manifoldNonzeroView (K := K) (F := F) (m := m)
        (planePointBaseNonzeroSample (K := K) (F := F) (m := m) sample) =
      sample := by
  rfl

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
If the two sampled directions are already degenerate, then the corresponding
SpacePoint triple is dependent, independently of the base point.
-/
theorem manifoldDirectionPairBad_imp_spacePointDependent
    (sample : PlowDimPlanePointSample K F m)
    (hbad : manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) :
    spacePointDependent (K := K) (F := F) sample.1 sample.2.1 sample.2.2 := by
  classical
  intro hind
  rw [spacePointIndependent] at hind
  rw [Fintype.linearIndependent_iff] at hind
  rcases hbad with hy₁_zero | hy₂_mem
  · let c : Fin 3 → F := fun i => if i = 1 then 1 else 0
    have hsum : ∑ i : Fin 3,
        c i • spacePointGenerator (K := K) (F := F) sample.1 sample.2.1 sample.2.2 i =
          0 := by
      ext j
      rw [Fin.sum_univ_three]
      simp [c, spacePointGenerator, embeddedDirection, hy₁_zero]
    have hc := hind c hsum 1
    norm_num [c] at hc
  · rw [Submodule.mem_span_singleton] at hy₂_mem
    rcases hy₂_mem with ⟨a, hy₂⟩
    let c : Fin 3 → F :=
      fun i => if i = 1 then -(algebraMap K F a) else if i = 2 then 1 else 0
    have hsum : ∑ i : Fin 3,
        c i • spacePointGenerator (K := K) (F := F) sample.1 sample.2.1 sample.2.2 i =
          0 := by
      ext j
      have hy₂j : a * sample.2.1 j = sample.2.2 j := congr_fun hy₂ j
      have hmap :
          (algebraMap K F a) * (algebraMap K F (sample.2.1 j)) =
            algebraMap K F (sample.2.2 j) := by
        simpa [map_mul] using congrArg (fun z : K => algebraMap K F z) hy₂j
      rw [Fin.sum_univ_three]
      simp [c, spacePointGenerator, embeddedDirection, Algebra.smul_def]
      rw [← hmap]
      ring
    have hc := hind c hsum 2
    simp [c] at hc

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem spacePointSubspaceOfSample_planePointBaseNonzeroSample
    (sample : PlowDimPlanePointSample K F m) :
    spacePointSubspaceOfSample (K := K) (F := F) (m := m)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m)
          (planePointBaseNonzeroSample (K := K) (F := F) (m := m) sample)) =
      spacePointSubspaceOfView (K := K) (F := F) (m := m) sample := by
  rfl

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem manifoldQuery_planePointBaseNonzeroSample
    (sample : PlowDimPlanePointSample K F m) :
    manifoldQuery (K := K) (F := F)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m)
          (planePointBaseNonzeroSample (K := K) (F := F) (m := m) sample)) =
      sample.1 := by
  exact manifoldNonzeroQuery_planePointBaseNonzeroSample
    (K := K) (F := F) (m := m) sample

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The nonzero manifold sample, rewritten as the plane-vs-point sample whose
base point is the queried point.
-/
def nonzeroToPlanePointSample
    (R : ManifoldLDTNonzeroSample K F m) :
    PlowDimPlanePointSample K F m :=
  (manifoldNonzeroQuery (K := K) (F := F) (m := m) R, R.2.y₁, R.2.y₂)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
For `t₀ ≠ 0`, replacing the SpacePoint base `z` by the queried point
`t₀ z + t₁ y₁ + t₂ y₂` does not change the generated three-dimensional
linear span.
-/
theorem spacePointSpanOfVectors_nonzeroQuery_eq
    (R : ManifoldLDTNonzeroSample K F m) :
    spacePointSpanOfVectors (K := K) (F := F)
        (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) R.2.y₁ R.2.y₂ =
      spacePointSpanOfVectors (K := K) (F := F) R.2.z R.2.y₁ R.2.y₂ := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact manifoldQuery_mem_spacePointSpan
        (K := K) (F := F) (m := m)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m) R)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · refine Submodule.span_le.mpr ?_
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · have hquery :
          manifoldNonzeroQuery (K := K) (F := F) (m := m) R =
            (R.1 : F) • R.2.z + R.2.t₁ • embeddedDirection (F := F) R.2.y₁ +
              R.2.t₂ • embeddedDirection (F := F) R.2.y₂ := by
        rfl
      have hquery_mem :
          manifoldNonzeroQuery (K := K) (F := F) (m := m) R ∈
            spacePointSpanOfVectors (K := K) (F := F)
              (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) R.2.y₁ R.2.y₂ :=
        Submodule.subset_span (by simp)
      have hy₁_mem :
          embeddedDirection (F := F) R.2.y₁ ∈
            spacePointSpanOfVectors (K := K) (F := F)
              (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) R.2.y₁ R.2.y₂ :=
        Submodule.subset_span (by simp)
      have hy₂_mem :
          embeddedDirection (F := F) R.2.y₂ ∈
            spacePointSpanOfVectors (K := K) (F := F)
              (manifoldNonzeroQuery (K := K) (F := F) (m := m) R) R.2.y₁ R.2.y₂ :=
        Submodule.subset_span (by simp)
      have hlin :
          (R.1 : F)⁻¹ •
              ((manifoldNonzeroQuery (K := K) (F := F) (m := m) R -
                    R.2.t₁ • embeddedDirection (F := F) R.2.y₁) -
                  R.2.t₂ • embeddedDirection (F := F) R.2.y₂) =
            R.2.z := by
        ext i
        simp [hquery, ManifoldLDTRest.z,
          ManifoldLDTRest.y₁, ManifoldLDTRest.y₂, ManifoldLDTRest.t₁,
          ManifoldLDTRest.t₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
        field_simp [R.1.ne_zero]
        ring
      rw [← hlin]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _
          (Submodule.sub_mem _ hquery_mem (Submodule.smul_mem _ _ hy₁_mem))
          (Submodule.smul_mem _ _ hy₂_mem))
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem spacePointSubspaceOfView_nonzeroToPlanePointSample
    (R : ManifoldLDTNonzeroSample K F m) :
    spacePointSubspaceOfView (K := K) (F := F) (m := m)
        (nonzeroToPlanePointSample (K := K) (F := F) (m := m) R) =
      spacePointSubspaceOfSample (K := K) (F := F) (m := m)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m) R) := by
  apply Subtype.ext
  exact spacePointSpanOfVectors_nonzeroQuery_eq
    (K := K) (F := F) (m := m) R

/--
The plane-vs-point acceptance predicate in represented coordinates.
The tester accepts automatically when the two sampled directions are
dependent; otherwise it checks the local bivariate answer at the base point.
-/
def plowDimPlanePointAccepts
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  manifoldDirectionPairBad (K := K) (F := F) (m := m) sample ∨
    MvPolynomial.eval (plowDimPlanePointParam F) (A sample) = B sample.1

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Pointwise Lemma 10.1 comparison at the fixed base parameter: whenever the
constructed plane oracle accepts a represented plane sample, the corresponding
deterministic SpacePoint nonzero sample accepts.
-/
theorem plowDimPlanePointAccepts_deterministicPlanePointOracle_imp_baseNonzeroAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F m) :
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePoint
          (K := K) (F := F) (m := m) (d0 := d0) A) sample →
      deterministicSpacePointNonzeroAccepts
        (K := K) (F := F) (m := m) B A
        (planePointBaseNonzeroSample (K := K) (F := F) (m := m) sample) := by
  classical
  intro h
  rcases h with hbad | hvalue
  · unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts
    left
    exact manifoldDirectionPairBad_imp_spacePointDependent
      (K := K) (F := F) (m := m) sample hbad
  · unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts
    right
    have hbase :=
      deterministicPlanePointOracleOfSpacePoint_eval_base
        (K := K) (F := F) (m := m) (d0 := d0) A sample
    rw [hbase] at hvalue
    simpa [deterministicSpacePointAccepts, deterministicSpacePointNonzeroAccepts,
      planePointBaseNonzeroSample, manifoldNonzeroToFull, manifoldQuery,
      ManifoldLDTRest.z, ManifoldLDTRest.y₁, ManifoldLDTRest.y₂,
      ManifoldLDTRest.t₁, ManifoldLDTRest.t₂,
      spacePointSubspaceOfSample, spacePointSubspaceOfView, spacePointSpan,
      spacePointSpanOfView] using hvalue

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Pointwise Lemma 10.1 comparison for independent direction triples: a successful nonzero
SpacePoint sample gives a successful plane-vs-point sample after changing
the sampled base point to the queried point.  Dependent triples are handled
separately by the degenerate-span probability estimate.
-/
theorem deterministicSpacePointNonzeroAccepts_imp_planePointAccepts_of_independent
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (R : ManifoldLDTNonzeroSample K F m)
    (hind :
      spacePointIndependent (K := K) (F := F)
        R.2.z R.2.y₁ R.2.y₂) :
    deterministicSpacePointNonzeroAccepts
        (K := K) (F := F) (m := m) B A R →
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePoint
          (K := K) (F := F) (m := m) (d0 := d0) A)
        (nonzeroToPlanePointSample (K := K) (F := F) (m := m) R) := by
  classical
  intro h
  unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts at h
  rcases h with hdep | hvalue
  · exact False.elim (hdep hind)
  · right
    have hbase :=
      deterministicPlanePointOracleOfSpacePoint_eval_base
        (K := K) (F := F) (m := m) (d0 := d0) A
        (nonzeroToPlanePointSample (K := K) (F := F) (m := m) R)
    rw [hbase]
    convert hvalue using 2
    · exact spacePointSubspaceOfView_nonzeroToPlanePointSample
        (K := K) (F := F) (m := m) R
    · rw [Subtype.heq_iff_coe_eq (by
        intro x
        rw [spacePointSubspaceOfView_nonzeroToPlanePointSample
          (K := K) (F := F) (m := m) R])]
      rfl
    · rfl

/-- Fixed nonzero Figure-8 parameter for the plane-point Lemma 10.1 comparison. -/
abbrev PlanePointFixedCore (F : Type*) [Field F] := Fˣ × F × F

/-- Trivariate coordinate in the SpacePoint chart corresponding to a fixed nonzero core. -/
def planePointCoreParam (c : PlanePointFixedCore F) : ManifoldParam F :=
  fun i =>
    if i = 0 then (c.1 : F)
    else if i = 1 then c.2.1
    else c.2.2

/--
Recover the original SpacePoint chart base point from the queried point and a
fixed nonzero core.
-/
def planePointBasePointFromQuery
    (x : ManifoldAmbient F m) (c : PlanePointFixedCore F)
    (y₁ y₂ : ManifoldDirection K m) : ManifoldAmbient F m :=
  ((c.1 : F)⁻¹) •
    (x - c.2.1 • embeddedDirection (F := F) y₁ -
      c.2.2 • embeddedDirection (F := F) y₂)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- The fixed-core base point has queried coordinate `x`. -/
theorem spacePointLinearCombination_planePointBasePointFromQuery
    (x : ManifoldAmbient F m) (c : PlanePointFixedCore F)
    (y₁ y₂ : ManifoldDirection K m) :
    spacePointLinearCombination (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) x c y₁ y₂) y₁ y₂
        (planePointCoreParam (F := F) c) =
      x := by
  ext i
  simp [spacePointLinearCombination, planePointBasePointFromQuery,
    planePointCoreParam, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  field_simp [c.1.ne_zero]
  ring

/-- Convert a fixed-core plane-point sample into the corresponding nonzero sampler. -/
def planePointCoreToNonzeroSample
    (c : PlanePointFixedCore F) (sample : PlowDimPlanePointSample K F m) :
    ManifoldLDTNonzeroSample K F m :=
  (c.1,
    (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2,
      sample.2.1, sample.2.2, c.2.1, c.2.2))

/-- Extract fixed-core plane-point coordinates from a nonzero sample. -/
def nonzeroToPlanePointCoreSample
    (R : ManifoldLDTNonzeroSample K F m) :
    PlanePointFixedCore F × PlowDimPlanePointSample K F m :=
  ((R.1, R.2.t₁, R.2.t₂),
    (manifoldNonzeroQuery (K := K) (F := F) (m := m) R, R.2.y₁, R.2.y₂))

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem planePointCoreToNonzeroSample_query
    (c : PlanePointFixedCore F) (sample : PlowDimPlanePointSample K F m) :
    manifoldNonzeroQuery (K := K) (F := F) (m := m)
        (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample) =
      sample.1 := by
  ext i
  simp [planePointCoreToNonzeroSample, planePointBasePointFromQuery,
    manifoldNonzeroQuery, manifoldNonzeroToFull, manifoldQuery,
    ManifoldLDTRest.z, ManifoldLDTRest.y₁, ManifoldLDTRest.y₂,
    ManifoldLDTRest.t₁, ManifoldLDTRest.t₂, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply]
  field_simp [c.1.ne_zero]
  ring

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem nonzeroToPlanePointCoreSample_toNonzero
    (R : ManifoldLDTNonzeroSample K F m) :
    planePointCoreToNonzeroSample (K := K) (F := F) (m := m)
        (nonzeroToPlanePointCoreSample (K := K) (F := F) (m := m) R).1
        (nonzeroToPlanePointCoreSample (K := K) (F := F) (m := m) R).2 =
      R := by
  cases R with
  | mk t rest =>
    rcases rest with ⟨z, y₁, y₂, t₁, t₂⟩
    ext i <;>
      simp [nonzeroToPlanePointCoreSample, planePointCoreToNonzeroSample,
        planePointBasePointFromQuery, manifoldNonzeroQuery, manifoldNonzeroToFull,
        manifoldQuery, ManifoldLDTRest.z, ManifoldLDTRest.y₁,
        ManifoldLDTRest.y₂, ManifoldLDTRest.t₁, ManifoldLDTRest.t₂,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    field_simp [t.ne_zero]
    ring

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem planePointCoreToNonzeroSample_toCore
    (sample : PlanePointFixedCore F × PlowDimPlanePointSample K F m) :
    nonzeroToPlanePointCoreSample (K := K) (F := F) (m := m)
        (planePointCoreToNonzeroSample (K := K) (F := F) (m := m)
          sample.1 sample.2) =
      sample := by
  rcases sample with ⟨c, x, y₁, y₂⟩
  apply Prod.ext
  · cases c
    rfl
  · apply Prod.ext
    · ext i
      simp [nonzeroToPlanePointCoreSample, planePointCoreToNonzeroSample,
        planePointBasePointFromQuery, manifoldNonzeroQuery, manifoldNonzeroToFull,
        manifoldQuery, ManifoldLDTRest.z, ManifoldLDTRest.y₁,
        ManifoldLDTRest.y₂, ManifoldLDTRest.t₁, ManifoldLDTRest.t₂,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      field_simp [c.1.ne_zero]
      ring
    · rfl

/-- Fixed-core plane-point coordinates are equivalent to the nonzero sampler. -/
def planePointCoreEquivNonzero :
    (PlanePointFixedCore F × PlowDimPlanePointSample K F m) ≃
      ManifoldLDTNonzeroSample K F m where
  toFun sample :=
    planePointCoreToNonzeroSample (K := K) (F := F) (m := m) sample.1 sample.2
  invFun := nonzeroToPlanePointCoreSample (K := K) (F := F) (m := m)
  left_inv := planePointCoreToNonzeroSample_toCore (K := K) (F := F) (m := m)
  right_inv := nonzeroToPlanePointCoreSample_toNonzero (K := K) (F := F) (m := m)

/--
The deterministic SpacePoint oracle restricted to the plane through the
queried point determined by a fixed nonzero core.
-/
def deterministicPlanePointOracleOfSpacePointAtCore
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    PlowDimPlanePointOracle K F m d0 where
  poly sample :=
    spacePointCoordinatePlanePullback (F := F)
      (planePointCoreParam (F := F) c)
      (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
      (A.toLowDegreeManifoldLDTOracle
        (planePointBasePointFromQuery (K := K) (F := F) sample.1 c
          sample.2.1 sample.2.2,
          sample.2.1, sample.2.2))
  degree_le sample :=
    DeterministicSpacePointOracle.coordinatePlanePullback_totalDegree_le
      (K := K) (F := F) (m := m) (d0 := d0) A
      (planePointBasePointFromQuery (K := K) (F := F) sample.1 c
        sample.2.1 sample.2.2,
        sample.2.1, sample.2.2)
      (planePointCoreParam (F := F) c)
      (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Evaluation of the fixed-core plane restriction at the plane base is exactly
the deterministic SpacePoint value at the corresponding nonzero sample query.
-/
theorem deterministicPlanePointOracleOfSpacePointAtCore_eval_base
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) :
    MvPolynomial.eval (plowDimPlanePointParam F)
        (deterministicPlanePointOracleOfSpacePointAtCore
          (K := K) (F := F) (m := m) (d0 := d0) A c sample) =
      A.value (spacePointSubspaceOfSample (K := K) (F := F) (m := m)
          (manifoldNonzeroToFull (K := K) (F := F) (m := m)
            (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample)))
        ⟨manifoldQuery (K := K) (F := F)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m)
              (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample)),
          manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m)
              (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample))⟩ := by
  classical
  let view : ManifoldLDTView K F m :=
    (planePointBasePointFromQuery (K := K) (F := F) sample.1 c
      sample.2.1 sample.2.2,
      sample.2.1, sample.2.2)
  have heval :
      MvPolynomial.eval (plowDimPlanePointParam F)
          (deterministicPlanePointOracleOfSpacePointAtCore
            (K := K) (F := F) (m := m) (d0 := d0) A c sample) =
        A.value (spacePointSubspaceOfView (K := K) (F := F) (m := m) view)
          ⟨spacePointLinearCombination (K := K) (F := F)
              view.1 view.2.1 view.2.2 (planePointCoreParam (F := F) c),
            spacePointLinearCombination_mem_span (K := K) (F := F)
              view.1 view.2.1 view.2.2 (planePointCoreParam (F := F) c)⟩ := by
    dsimp [deterministicPlanePointOracleOfSpacePointAtCore, view]
    rw [eval_spacePointCoordinatePlanePullback]
    have hparam :
        spacePointCoordinatePlaneParam (F := F)
            (planePointCoreParam (F := F) c)
            (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
            (plowDimPlanePointParam F) =
          planePointCoreParam (F := F) c := by
      funext i
      fin_cases i <;>
        simp [spacePointCoordinatePlaneParam, planePointCoreParam,
          plowDimPlanePointParam, spacePointPlaneDirOne, spacePointPlaneDirTwo]
    rw [hparam]
    exact DeterministicSpacePointOracle.eval_toLowDegreeManifoldLDTOracle
      (K := K) (F := F) (m := m) A view (planePointCoreParam (F := F) c)
  rw [heval]
  convert rfl using 2
  · rfl
  · rw [Subtype.heq_iff_coe_eq (by
      intro x
      rfl)]
    change manifoldQuery (K := K) (F := F)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m)
          (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample)) =
      spacePointLinearCombination (K := K) (F := F)
        view.1 view.2.1 view.2.2 (planePointCoreParam (F := F) c)
    rw [spacePointLinearCombination_planePointBasePointFromQuery]
    simpa [manifoldNonzeroQuery] using
      planePointCoreToNonzeroSample_query (K := K) (F := F) (m := m) c sample

/--
Patch the fixed-core plane oracle on automatically accepted dependent
SpacePoint samples.  This is the finite bookkeeping needed for MR
Lemma 10.1: the paper's SpacePoint tester accepts dependent triples
automatically, while Lemma 9.1's plane tester only sees a plane polynomial.
-/
def deterministicPlanePointOracleOfSpacePointAtCorePatched
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    PlowDimPlanePointOracle K F m d0 where
  poly sample := by
    classical
    exact if spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2 then
      MvPolynomial.C (B sample.1)
    else
      deterministicPlanePointOracleOfSpacePointAtCore
        (K := K) (F := F) (m := m) (d0 := d0) A c sample
  degree_le sample := by
    classical
    by_cases hdep :
      spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2
    · simp [hdep]
    · simpa [hdep] using
        (deterministicPlanePointOracleOfSpacePointAtCore
          (K := K) (F := F) (m := m) (d0 := d0) A c).degree_le sample

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Pointwise fixed-core Lemma 10.1 comparison.  After patching the plane oracle on
the automatically accepted dependent samples, every accepting nonzero SpacePoint sample maps
to an accepting plane-vs-point sample.
-/
theorem deterministicSpacePointNonzeroAccepts_imp_plowDimPlanePointAccepts_corePatched
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) :
    deterministicSpacePointNonzeroAccepts
        (K := K) (F := F) (m := m) B A
        (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample) →
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample := by
  classical
  intro h
  right
  by_cases hdep :
    spacePointDependent (K := K) (F := F)
      (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
      sample.2.1 sample.2.2
  · simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep]
  · unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts at h
    rcases h with hauto | hvalue
    · exact False.elim (hdep hauto)
    · rw [show
          deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c sample =
            deterministicPlanePointOracleOfSpacePointAtCore
              (K := K) (F := F) (m := m) (d0 := d0) A c sample by
          simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep]]
      rw [deterministicPlanePointOracleOfSpacePointAtCore_eval_base]
      rw [← planePointCoreToNonzeroSample_query
        (K := K) (F := F) (m := m) c sample]
      exact hvalue

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Reverse fixed-core comparison.  The patched plane oracle is exactly the
deterministic SpacePoint accept predicate after the fixed-core change of
variables: the patch covers the automatically accepted dependent SpacePoint samples, while
on independent samples the unpatched oracle evaluates the deterministic subspace oracle at the
same queried point.
-/
theorem plowDimPlanePointAccepts_corePatched_imp_deterministicSpacePointNonzeroAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) :
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample →
      deterministicSpacePointNonzeroAccepts
        (K := K) (F := F) (m := m) B A
        (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample) := by
  classical
  intro h
  unfold deterministicSpacePointNonzeroAccepts deterministicSpacePointAccepts
  rcases h with hbad | hvalue
  · left
    exact manifoldDirectionPairBad_imp_spacePointDependent
      (K := K) (F := F) (m := m)
      (planePointBasePointFromQuery (K := K) (F := F) sample.1 c
        sample.2.1 sample.2.2,
        sample.2.1, sample.2.2)
      (by
        simpa [manifoldDirectionPairBad] using hbad)
  · by_cases hdep :
      spacePointDependent (K := K) (F := F)
        (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
        sample.2.1 sample.2.2
    · exact Or.inl hdep
    · right
      rw [show
            deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c sample =
              deterministicPlanePointOracleOfSpacePointAtCore
                (K := K) (F := F) (m := m) (d0 := d0) A c sample by
            simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep]] at hvalue
      rw [deterministicPlanePointOracleOfSpacePointAtCore_eval_base] at hvalue
      have hquery :
          manifoldQuery (K := K) (F := F)
              (manifoldNonzeroToFull (K := K) (F := F) (m := m)
                (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample)) =
            sample.1 := by
        simpa [manifoldNonzeroQuery] using
          planePointCoreToNonzeroSample_query
            (K := K) (F := F) (m := m) c sample
      conv_rhs => rw [hquery]
      exact hvalue

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Pointwise equivalence form of the fixed-core Lemma 10.1 comparison.
-/
theorem plowDimPlanePointAccepts_corePatched_iff_deterministicSpacePointNonzeroAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m) :
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ↔
      deterministicSpacePointNonzeroAccepts
        (K := K) (F := F) (m := m) B A
        (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample) :=
  ⟨plowDimPlanePointAccepts_corePatched_imp_deterministicSpacePointNonzeroAccepts
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample,
    deterministicSpacePointNonzeroAccepts_imp_plowDimPlanePointAccepts_corePatched
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample⟩

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Fixed-core equivalence with the outside-heavy-list predicate included.  This
is the pointwise list-decoding comparison: the accept event is equivalent and the
queried point transported by the core equivalence is exactly the plane base
point.
-/
theorem plowDimPlanePointAcceptsOutsideList_corePatched_iff_nonzeroAcceptsOutsideList
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (candidates : Finset (MvPolynomial (Fin m) F))
    (sample : PlowDimPlanePointSample K F m) :
    (plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ∧
      outsideLowDegreeList
        (fun sample : PlowDimPlanePointSample K F m => sample.1)
        B candidates sample) ↔
      (deterministicSpacePointNonzeroAccepts
          (K := K) (F := F) (m := m) B A
          (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample) ∧
        outsideLowDegreeList
          (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates
          (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample)) := by
  have hquery :
      manifoldNonzeroQuery (K := K) (F := F) (m := m)
          (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample) =
        sample.1 :=
    planePointCoreToNonzeroSample_query
      (K := K) (F := F) (m := m) c sample
  constructor
  · intro h
    exact ⟨
      (plowDimPlanePointAccepts_corePatched_iff_deterministicSpacePointNonzeroAccepts
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample).1 h.1,
      by
        simpa [outsideLowDegreeList, hquery] using h.2⟩
  · intro h
    exact ⟨
      (plowDimPlanePointAccepts_corePatched_iff_deterministicSpacePointNonzeroAccepts
        (K := K) (F := F) (m := m) (d0 := d0) B A c sample).2 h.1,
      by
        simpa [outsideLowDegreeList, hquery] using h.2⟩

omit [DecidableEq F] in
/--
Probability-level fixed-core comparison for Lemma 10.1.  Averaging over the
fixed nonzero core and then choosing a best core reduces nonzero SpacePoint
acceptance to one patched plane-vs-point instance.
-/
theorem eventProb_nonzeroAccepts_eq_avg_patchedPlanePointAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
      deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) =
      Probability.avg (fun c : PlanePointFixedCore F =>
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)) := by
  classical
  have : Nonempty (PlanePointFixedCore F) := ⟨((1 : Fˣ), (0, 0))⟩
  let score : PlanePointFixedCore F → ℝ := fun c =>
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)
  let lifted : PlanePointFixedCore F × PlowDimPlanePointSample K F m → Prop :=
    fun pair =>
      deterministicSpacePointNonzeroAccepts
        (K := K) (F := F) (m := m) B A
        (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) pair.1 pair.2)
  have hequiv :
      eventProb lifted =
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) := by
    exact eventProb_equiv
      (planePointCoreEquivNonzero (K := K) (F := F) (m := m))
      lifted
      (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R)
      (by intro pair; rfl)
  have hlifted :
      eventProb lifted = Probability.avg score := by
    rw [eventProb_prod_eq_avg_right]
    apply congrArg Probability.avg
    funext c
    apply le_antisymm
    · exact eventProb_mono (fun sample hsample =>
        (plowDimPlanePointAccepts_corePatched_iff_deterministicSpacePointNonzeroAccepts
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample).2 hsample)
    · exact eventProb_mono (fun sample hsample =>
        (plowDimPlanePointAccepts_corePatched_iff_deterministicSpacePointNonzeroAccepts
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample).1 hsample)
  rw [← hequiv]
  exact hlifted

omit [DecidableEq F] in
/--
Outside-list form of the fixed-core probability identity.  The fixed-core
change of variables preserves the queried point, so the same equivalence
used for acceptance also transports the `outsideLowDegreeList` event.
-/
theorem eventProb_nonzeroAcceptsOutsideList_eq_avg_patchedPlanePointAcceptsOutsideList
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
      deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
        outsideLowDegreeList
          (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R) =
      Probability.avg (fun c : PlanePointFixedCore F =>
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ∧
            outsideLowDegreeList
              (fun sample : PlowDimPlanePointSample K F m => sample.1)
              B candidates sample)) := by
  classical
  have : Nonempty (PlanePointFixedCore F) := ⟨((1 : Fˣ), (0, 0))⟩
  let score : PlanePointFixedCore F → ℝ := fun c =>
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ∧
        outsideLowDegreeList
          (fun sample : PlowDimPlanePointSample K F m => sample.1)
          B candidates sample)
  let lifted : PlanePointFixedCore F × PlowDimPlanePointSample K F m → Prop :=
    fun pair =>
      deterministicSpacePointNonzeroAccepts
          (K := K) (F := F) (m := m) B A
          (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) pair.1 pair.2) ∧
        outsideLowDegreeList
          (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates
          (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) pair.1 pair.2)
  have hequiv :
      eventProb lifted =
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
          deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
            outsideLowDegreeList
              (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R) := by
    exact eventProb_equiv
      (planePointCoreEquivNonzero (K := K) (F := F) (m := m))
      lifted
      (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R)
      (by intro pair; rfl)
  have hlifted :
      eventProb lifted = Probability.avg score := by
    rw [eventProb_prod_eq_avg_right]
    apply congrArg Probability.avg
    funext c
    apply le_antisymm
    · exact eventProb_mono (fun sample hsample =>
        (plowDimPlanePointAcceptsOutsideList_corePatched_iff_nonzeroAcceptsOutsideList
          (K := K) (F := F) (m := m) (d0 := d0) B A c candidates sample).2 hsample)
    · exact eventProb_mono (fun sample hsample =>
        (plowDimPlanePointAcceptsOutsideList_corePatched_iff_nonzeroAcceptsOutsideList
          (K := K) (F := F) (m := m) (d0 := d0) B A c candidates sample).1 hsample)
  rw [← hequiv]
  exact hlifted

omit [DecidableEq F] in
/--
Best-core outside-list consequence of the exact fixed-core averaging identity.
This is the list-decoding analogue of
`exists_core_eventProb_nonzeroAccepts_le_patchedPlanePointAccepts`.
-/
theorem exists_core_eventProb_nonzeroAcceptsOutsideList_le_patchedPlanePointAcceptsOutsideList
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    ∃ c : PlanePointFixedCore F,
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ∧
            outsideLowDegreeList
              (fun sample : PlowDimPlanePointSample K F m => sample.1)
              B candidates sample) := by
  classical
  have : Nonempty (PlanePointFixedCore F) := ⟨((1 : Fˣ), (0, 0))⟩
  let score : PlanePointFixedCore F → ℝ := fun c =>
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ∧
        outsideLowDegreeList
          (fun sample : PlowDimPlanePointSample K F m => sample.1)
          B candidates sample)
  have htarget :
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
          outsideLowDegreeList
            (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R) ≤
        Probability.avg score := by
    rw [eventProb_nonzeroAcceptsOutsideList_eq_avg_patchedPlanePointAcceptsOutsideList
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates]
  rcases exists_le_score_of_le_avg score htarget with ⟨c, hc⟩
  exact ⟨c, hc⟩

omit [DecidableEq F] in
theorem exists_core_eventProb_nonzeroAccepts_le_patchedPlanePointAccepts
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    ∃ c : PlanePointFixedCore F,
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) ≤
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) := by
  classical
  have : Nonempty (PlanePointFixedCore F) := ⟨((1 : Fˣ), (0, 0))⟩
  let score : PlanePointFixedCore F → ℝ := fun c =>
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)
  have htarget :
      eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) ≤
        Probability.avg score := by
    rw [eventProb_nonzeroAccepts_eq_avg_patchedPlanePointAccepts
      (K := K) (F := F) (m := m) (d0 := d0) B A]
  rcases exists_le_score_of_le_avg score htarget with ⟨c, hc⟩
  exact ⟨c, hc⟩

/--
MR Lemma 9.1 (plane-vs-point decoder), in the form used for the deterministic
SpacePoint test: the proposition that for `m ≥ 3`, every point oracle `B`, deterministic
SpacePoint oracle `A` and fixed nonzero core `c`, some degree-`≤ m * d0` polynomial agrees
with `B` with probability at least the acceptance probability of the patched plane oracle minus
`mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound`.

The naive representation-indexed statement over arbitrary
`PlowDimPlanePointOracle`s is too broad: such an oracle can choose its base
value independently for each sampled representation.  The paper's theorem is
for subspace/flat-indexed local functions.  This statement therefore uses the
patched plane oracle induced by a deterministic subspace-indexed SpacePoint
oracle and a fixed nonzero core.
-/
def PlowDimLemma9_1PlanePointDecoder
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F]
    [Fintype Fˣ]
    (m d0 : ℕ) : Prop :=
  ∀ (_ : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F),
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
            plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) -
          (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P

/-- Acceptance probability of the fixed-core patched plane-point surface. -/
def plowDimLemma9FixedCorePatchedConsistency
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) : ℝ :=
  eventProb (fun sample : PlowDimPlanePointSample K F m =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := m) (d0 := d0) B A c) sample)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Restriction of a global polynomial to a represented plane.

For a plane sample `(x,y₁,y₂)`, this is the bivariate polynomial
`u ↦ P(x + u₀ y₁ + u₁ y₂)`.  It is written through the trivariate
manifold restriction so it stays definitionally aligned with the SpacePoint
coordinate machinery.
-/
def plowDimPlanePointGlobalRestriction
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) :
    MvPolynomial (Fin 2) F :=
  spacePointCoordinatePlanePullback (F := F)
    (spacePointBaseCoord F) (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
    (manifoldRestrictionPolynomial (F := F) sample.1 sample.2.1 sample.2.2 P)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The represented-plane restriction does not increase total degree.
-/
theorem plowDimPlanePointGlobalRestriction_totalDegree_le
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) :
    (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample).totalDegree ≤
      P.totalDegree := by
  exact
    (spacePointCoordinatePlanePullback_totalDegree_le (F := F)
      (spacePointBaseCoord F) (spacePointPlaneDirOne F) (spacePointPlaneDirTwo F)
      (manifoldRestrictionPolynomial (F := F) sample.1 sample.2.1 sample.2.2 P)).trans
      (manifoldRestrictionPolynomial_totalDegree_le
        (K := K) (F := F) sample.1 sample.2.1 sample.2.2 P)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Evaluating the represented-plane restriction at the plane base point recovers
the global polynomial at the sampled point.
-/
theorem eval_plowDimPlanePointGlobalRestriction_base
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) :
    MvPolynomial.eval (plowDimPlanePointParam F)
        (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) =
      MvPolynomial.eval sample.1 P := by
  rw [plowDimPlanePointGlobalRestriction, eval_spacePointCoordinatePlanePullback,
    eval_manifoldRestrictionPolynomial]
  apply congrArg (fun point : Fin m → F => MvPolynomial.eval point P)
  funext i
  simp [spacePointCoordinatePlaneParam, plowDimPlanePointParam,
    spacePointBaseCoord, spacePointPlaneDirOne, spacePointPlaneDirTwo]

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
A global polynomial explains a fixed-core patched plane sample when the local
bivariate answer is exactly its represented-plane restriction.
-/
def plowDimPlanePointFixedCoreExplains
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m) : Prop :=
  deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := m) (d0 := d0) B A c sample =
    plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample

/--
The fixed-core local explanation mass used by MR Lemma 9.1.

It is the probability, over
represented plane samples, that the patched local bivariate answer is exactly
the restriction of the global candidate `P`.
-/
def plowDimLemma9FixedCorePatchedPlaneExplainedMass
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) : ℝ :=
  eventProb (fun sample : PlowDimPlanePointSample K F m =>
    plowDimPlanePointFixedCoreExplains
      (K := K) (F := F) (m := m) (d0 := d0) B A c P sample)

/--
The fixed-core joint accepted-and-explained mass used in MR Lemma 9.1's
Claim 1 `→` Claim 2 list-selection step.
-/
def plowDimLemma9FixedCorePatchedAcceptExplainedMass
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) : ℝ :=
  eventProb (fun sample : PlowDimPlanePointSample K F m =>
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ∧
      plowDimPlanePointFixedCoreExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Local explanation plus plane-test acceptance gives point agreement at the
sampled base point.

This includes dependent samples: there the fixed-core oracle is patched to the
constant polynomial `B sample.1`, so an explaining global restriction still
forces `P(sample.1) = B(sample.1)`.
-/
theorem plowDimPlanePointFixedCoreExplains_accepts_imp_baseAgreement
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F)
    (sample : PlowDimPlanePointSample K F m)
    (hexpl :
      plowDimPlanePointFixedCoreExplains
        (K := K) (F := F) (m := m) (d0 := d0) B A c P sample)
    (haccept :
      plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) sample) :
    B sample.1 = MvPolynomial.eval sample.1 P := by
  classical
  unfold plowDimPlanePointAccepts at haccept
  rcases haccept with hbad | hvalue
  · have hdep :
        spacePointDependent (K := K) (F := F)
          (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
          sample.2.1 sample.2.2 := by
      exact manifoldDirectionPairBad_imp_spacePointDependent
        (K := K) (F := F) (m := m)
        (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2,
          sample.2.1, sample.2.2)
        (by simpa [manifoldDirectionPairBad] using hbad)
    have hlocal :
        deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample =
          MvPolynomial.C (B sample.1) := by
      simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep]
    calc
      B sample.1
          = MvPolynomial.eval (plowDimPlanePointParam F)
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c sample) := by
              rw [hlocal]
              simp
      _ = MvPolynomial.eval (plowDimPlanePointParam F)
              (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) := by
              rw [plowDimPlanePointFixedCoreExplains] at hexpl
              rw [hexpl]
      _ = MvPolynomial.eval sample.1 P :=
              eval_plowDimPlanePointGlobalRestriction_base
                (K := K) (F := F) (m := m) P sample
  · rw [plowDimPlanePointFixedCoreExplains] at hexpl
    calc
      B sample.1
          = MvPolynomial.eval (plowDimPlanePointParam F)
              (deterministicPlanePointOracleOfSpacePointAtCorePatched
                (K := K) (F := F) (m := m) (d0 := d0) B A c sample) := hvalue.symm
      _ = MvPolynomial.eval (plowDimPlanePointParam F)
              (plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample) := by
              rw [hexpl]
      _ = MvPolynomial.eval sample.1 P :=
              eval_plowDimPlanePointGlobalRestriction_base
                (K := K) (F := F) (m := m) P sample

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
Events depending only on the base point of a represented plane sample have
the same probability as the corresponding uniform point event.
-/
theorem eventProb_plowDimPlanePoint_base_eq
    (E : ManifoldAmbient F m → Prop) :
    eventProb (fun sample : PlowDimPlanePointSample K F m => E sample.1) =
      eventProb E := by
  classical
  have hconst :
      ∀ x : ManifoldAmbient F m,
        eventProb (fun _dirs : ManifoldDirection K m × ManifoldDirection K m => E x) =
          Agreement.propIndicator (E x) := by
    intro x
    by_cases hx : E x
    · unfold eventProb Probability.avg Agreement.propIndicator
      simp [hx, Finset.sum_const, nsmul_eq_mul]
    · unfold eventProb Probability.avg Agreement.propIndicator
      simp [hx]
  rw [eventProb_prod_eq_avg_right]
  change Probability.avg
      (fun x : ManifoldAmbient F m =>
        eventProb (fun _dirs : ManifoldDirection K m × ManifoldDirection K m => E x)) =
    eventProb E
  unfold eventProb
  change Probability.avg
      (fun x : ManifoldAmbient F m =>
        eventProb (fun _dirs : ManifoldDirection K m × ManifoldDirection K m => E x)) =
    Probability.avg (fun x : ManifoldAmbient F m => Agreement.propIndicator (E x))
  apply congrArg Probability.avg
  funext x
  exact hconst x

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The base-agreement event over represented plane samples is exactly the global
point agreement probability.
-/
theorem eventProb_plowDimPlanePoint_baseAgreement_eq_lowDegreeAgreementProb
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
      B sample.1 = MvPolynomial.eval sample.1 P) =
        lowDegreeAgreementProb B P := by
  exact eventProb_plowDimPlanePoint_base_eq
    (K := K) (F := F) (m := m)
    (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)

omit [DecidableEq F] [Fintype Fˣ] in
/--
Accepted explained planes have mass at most the global point-agreement mass
of the explaining polynomial.
-/
theorem eventProb_plowDimPlanePoint_accepts_and_explains_le_lowDegreeAgreementProb
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c P sample) ≤
      lowDegreeAgreementProb B P := by
  calc
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) sample ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c P sample)
        ≤ eventProb (fun sample : PlowDimPlanePointSample K F m =>
            B sample.1 = MvPolynomial.eval sample.1 P) := by
            apply eventProb_mono
            intro sample hsample
            exact plowDimPlanePointFixedCoreExplains_accepts_imp_baseAgreement
              (K := K) (F := F) (m := m) (d0 := d0) B A c P sample
              hsample.2 hsample.1
    _ = lowDegreeAgreementProb B P :=
            eventProb_plowDimPlanePoint_baseAgreement_eq_lowDegreeAgreementProb
              (K := K) (F := F) (m := m) B P

omit [DecidableEq F] [Fintype Fˣ] in
/--
The accepted-and-explained mass of a candidate is bounded by its global point
agreement.  This is the finite part of the MR Lemma 6.3 selection step; the
remaining sampler proof controls how much accepted explanation a non-heavy
candidate can contribute.
-/
theorem plowDimLemma9FixedCorePatchedAcceptExplainedMass_le_lowDegreeAgreementProb
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) :
    plowDimLemma9FixedCorePatchedAcceptExplainedMass
        (K := K) (F := F) (m := m) (d0 := d0) B A c P ≤
      lowDegreeAgreementProb B P := by
  simpa [plowDimLemma9FixedCorePatchedAcceptExplainedMass, and_comm] using
    eventProb_plowDimPlanePoint_accepts_and_explains_le_lowDegreeAgreementProb
      (K := K) (F := F) (m := m) (d0 := d0) B A c P

/--
Flat-geometry hypothesis needed to apply MR Lemma 9.1 to the fixed-core patched
represented sampler.

The proposition asserts `FlatGeometry` for the compact surface whose consistency, point
agreement and explanation masses are those of the fixed-core patched sampler (the surface
`plowDimLemma9FixedCorePatchedSurface`).  This is the sampler/geometry part of the passage from
the paper's Lemma 9.1 to the SpacePoint test; the arithmetic after Claim 2 is proved below.
-/
def plowDimLemma9FixedCorePatchedFlatGeometry
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) : Prop :=
  FlatGeometry K F d0 m
    { consistency :=
        plowDimLemma9FixedCorePatchedConsistency
          (K := K) (F := F) (m := m) (d0 := d0) B A c
      pointAgreement := lowDegreeAgreementProb B
      pointAgreement_nonneg := fun _P => eventProb_nonneg _
      planeExplainedMass :=
        plowDimLemma9FixedCorePatchedPlaneExplainedMass
          (K := K) (F := F) (m := m) (d0 := d0) B A c
      acceptExplainedMass :=
        plowDimLemma9FixedCorePatchedAcceptExplainedMass
          (K := K) (F := F) (m := m) (d0 := d0) B A c }

/-- Compact Claim 2 surface for the fixed-core patched plane-point sampler. -/
def plowDimLemma9FixedCorePatchedSurface
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    Surface F m where
  consistency :=
    plowDimLemma9FixedCorePatchedConsistency
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  pointAgreement := lowDegreeAgreementProb B
  pointAgreement_nonneg := fun _P => eventProb_nonneg _
  planeExplainedMass :=
    plowDimLemma9FixedCorePatchedPlaneExplainedMass
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  acceptExplainedMass :=
    plowDimLemma9FixedCorePatchedAcceptExplainedMass
      (K := K) (F := F) (m := m) (d0 := d0) B A c

omit [Fintype Fˣ] in
/--
MR Lemma 9.1 for the fixed-core patched sampler, in the case of a positive residual, derived
from Claim 2 of the dimension induction (`claim2_of_flatGeometry`).  This lemma contains only
the finite arithmetic that converts the paper's Claim 2 loss `(8m-10)θ_m` to the `2^7 * Δ`
scale of Theorem 1.
-/
theorem plowDim_lemma9_1_planePoint_highDegree_decoding_positive_of_flatGeometry
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hflat :
      FlatGeometry K F d0 m
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := m) (d0 := d0) B A c))
    (hpositive :
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 <
        plowDimLemma9FixedCorePatchedConsistency
          (K := K) (F := F) (m := m) (d0 := d0) B A c) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        plowDimLemma9FixedCorePatchedConsistency
            (K := K) (F := F) (m := m) (d0 := d0) B A c -
          (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  let surface :=
    plowDimLemma9FixedCorePatchedSurface
      (K := K) (F := F) (m := m) (d0 := d0) B A c
  have hclaim :
      Claim2 K F surface d0 :=
    claim2_of_flatGeometry
      (K := K) (F := F) (k := m) (d := d0)
      (surface := surface) hflat
  have hm2 : 2 ≤ m := Nat.le_trans (by decide : 2 ≤ 3) hm3
  have hloss_nonneg :
      0 ≤ mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 := by
    have hconst_nonneg : (0 : ℝ) ≤ mrPlanePointSoundnessConstant := by
      norm_num [mrPlanePointSoundnessConstant]
    unfold mrTheorem21DeltaLowerBound
    have hK : 0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    have hF :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.zero_le m
    nlinarith [hm_nonneg, hK, hF, hconst_nonneg]
  have hcons_pos : 0 < surface.consistency := by
    dsimp [surface, plowDimLemma9FixedCorePatchedSurface,
      plowDimLemma9FixedCorePatchedConsistency]
    exact lt_of_le_of_lt hloss_nonneg hpositive
  rcases hclaim hcons_pos (le_rfl : surface.consistency ≤ surface.consistency) with
    ⟨P, hPdeg, hPagree⟩
  refine ⟨P, hPdeg, ?_⟩
  have hclaimLoss :
      (8 * (m : ℝ) - 10) * mrLemma9DimensionTheta K F m d0 ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 :=
    lemma9_claimTwo_loss_le_planePointSoundnessScale
      (K := K) (F := F) (m := m) (d := d0) hm2
  dsimp [surface, plowDimLemma9FixedCorePatchedSurface,
    plowDimLemma9FixedCorePatchedConsistency] at hPagree ⊢
  linarith

/-- MR Lemma 10.1 as a decoder statement: every deterministic SpacePoint oracle pair
with `m ≥ 3` admits a global degree-`≤ m * d0` polynomial whose point agreement is at
least the nonzero acceptance probability minus the plane-point soundness loss. -/
def PlowDimLemma10_1SpacePointDecoder
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (m d0 : ℕ) : Prop :=
  ∀ (_ : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0),
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
          (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P

/--
MR Lemma 10.1 from Lemma 9.1 by sampler comparison.

The paper constructs a plane oracle by restricting a sampled SpacePoint
three-space polynomial to two-dimensional affine slices.  The finite algebraic
restriction step is formalized in `PCP.MRLowDegree.SpacePoint.PlaneRestriction`; the remaining
content here is the paper's sampler comparison: planes through the origin cost
the single `1 / |F|` slice, and the induced plane distribution is the one used
by Lemma 9.1.
-/
theorem plowDim_lemma10_1_spacePointNonzero_highDegree_decoding_of_lemma9
    (H9 : PlowDimLemma9_1PlanePointDecoder K F m d0)
    (hm3 : 3 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ m * d0 ∧
        eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
            deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
          (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0) ≤
            lowDegreeAgreementProb B P := by
  by_cases hlarge : 1 ≤ mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0
  · exact exists_decoder_of_one_le_error
      (F := F) (m := m) B
      (fun R : ManifoldLDTNonzeroSample K F m =>
        deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R)
      (D := m * d0) hlarge
  · rcases
        exists_core_eventProb_nonzeroAccepts_le_patchedPlanePointAccepts
          (K := K) (F := F) (m := m) (d0 := d0) B A with
      ⟨c, hc⟩
    rcases H9 hm3 B A c with
      ⟨P, hPdeg, hPdecode⟩
    refine ⟨P, hPdeg, ?_⟩
    linarith

/-- The target agreement threshold in MR Lemma 10.2. -/
def plowDimLemma10_2TargetAgreement
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) : ℝ :=
  eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
      deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R) -
    (mrSubspacePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0)

/--
Paper Lemma 10.2 view-level explanation predicate: a global polynomial
explains a sampled three-space when its trivariate restriction is exactly the
local polynomial selected by the deterministic SpacePoint oracle.
-/
def spacePointLemma10_2ViewExplains
    (A : DeterministicSpacePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m) : Prop :=
  manifoldRestrictionPolynomial (F := F) view.1 view.2.1 view.2.2 P =
    A.toLowDegreeManifoldLDTOracle view

/-- The local SpacePoint consistency density inside one sampled three-space. -/
def spacePointLemma10_2ViewConsistencyMass
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (view : ManifoldLDTView K F m) : ℝ :=
  eventProb (fun a : Fin 3 → F =>
    MvPolynomial.eval a (A.toLowDegreeManifoldLDTOracle view) =
      B (spacePointLinearCombination (K := K) (F := F)
        view.1 view.2.1 view.2.2 a))

/-- The local density of agreement between a global candidate and the point prover. -/
def spacePointLemma10_2ViewDensity
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m) : ℝ :=
  eventProb (fun a : Fin 3 → F =>
    B (spacePointLinearCombination (K := K) (F := F)
        view.1 view.2.1 view.2.2 a) =
      MvPolynomial.eval
        (spacePointLinearCombination (K := K) (F := F)
          view.1 view.2.1 view.2.2 a) P)

/--
The internal line density obtained by freezing the `t₀` and `t₂` coordinates
of a SpacePoint view and averaging along the first subfield direction.
-/
def spacePointLemma10_2ViewLineDensity
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m) (a₀a₂ : F × F) : ℝ :=
  subfieldLineEventDensity (K := K) (F := F)
    (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
    (view.2.1,
      a₀a₂.1 • view.1 +
        a₀a₂.2 • embeddedDirection (F := F) view.2.2)

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Subfield-line event densities are probabilities, hence nonnegative. -/
theorem subfieldLineEventDensity_nonneg
    {m : ℕ} (E : ManifoldAmbient F m → Prop)
    (sample : ManifoldDirection K m × ManifoldAmbient F m) :
    0 ≤ subfieldLineEventDensity (K := K) (F := F) E sample := by
  simpa [subfieldLineEventDensity, eventProb, Agreement.propIndicator] using
    eventProb_nonneg
      (fun t : F =>
        E (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t))

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Subfield-line event densities are probabilities, hence at most one. -/
theorem subfieldLineEventDensity_le_one
    {m : ℕ} (E : ManifoldAmbient F m → Prop)
    (sample : ManifoldDirection K m × ManifoldAmbient F m) :
    subfieldLineEventDensity (K := K) (F := F) E sample ≤ 1 := by
  simpa [subfieldLineEventDensity, eventProb, Agreement.propIndicator] using
    eventProb_le_one
      (fun t : F =>
        E (sample.2 + subfieldLineMap (K := K) (F := F) m sample.1 t))

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- SpacePoint internal line densities lie in `[0,1]`. -/
theorem spacePointLemma10_2ViewLineDensity_nonneg
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m) (a₀a₂ : F × F) :
    0 ≤ spacePointLemma10_2ViewLineDensity
      (K := K) (F := F) (m := m) B P view a₀a₂ := by
  exact subfieldLineEventDensity_nonneg
    (K := K) (F := F)
    (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
    (view.2.1,
      a₀a₂.1 • view.1 +
        a₀a₂.2 • embeddedDirection (F := F) view.2.2)

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- SpacePoint internal line densities lie in `[0,1]`. -/
theorem spacePointLemma10_2ViewLineDensity_le_one
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m) (a₀a₂ : F × F) :
    spacePointLemma10_2ViewLineDensity
      (K := K) (F := F) (m := m) B P view a₀a₂ ≤ 1 := by
  exact subfieldLineEventDensity_le_one
    (K := K) (F := F)
    (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
    (view.2.1,
      a₀a₂.1 • view.1 +
        a₀a₂.2 • embeddedDirection (F := F) view.2.2)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem spacePointLinearCombination_eq_viewLinePoint
    (view : ManifoldLDTView K F m) (a₀ a₁ a₂ : F) :
    spacePointLinearCombination (K := K) (F := F)
        view.1 view.2.1 view.2.2
        (fun i : Fin 3 => if i = 0 then a₀ else if i = 1 then a₁ else a₂) =
      (a₀ • view.1 + a₂ • embeddedDirection (F := F) view.2.2) +
        subfieldLineMap (K := K) (F := F) m view.2.1 a₁ := by
  ext i
  simp [spacePointLinearCombination, subfieldLineMap, embeddedDirection,
    Pi.add_apply, Pi.smul_apply]
  ring

/-- Coordinates `(t₀,t₁,t₂)` reorganized as `((t₀,t₂),t₁)`, matching the
internal-line decomposition used in the sampler variance proof. -/
def spacePointFinThreeCoordEquivLineProduct (F : Type*) :
    (Fin 3 → F) ≃ (F × F) × F where
  toFun a := ((a 0, a 2), a 1)
  invFun p := fun i =>
    if i = 0 then p.1.1 else if i = 1 then p.2 else p.1.2
  left_inv := by
    intro a
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro p
    ext <;> simp

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Uniform finite averages are invariant under equivalence. -/
theorem spacePointUniformAvg_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (f : Ω' → ℝ) :
    Probability.avg (fun ω : Ω => f (e ω)) = Probability.avg f := by
  classical
  unfold Probability.avg
  have hcard : Fintype.card Ω = Fintype.card Ω' := Fintype.card_congr e
  rw [hcard]
  congr 1
  exact Fintype.sum_equiv e
    (fun ω : Ω => f (e ω)) f (fun _ω => rfl)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/-- Averaging a function of the first product coordinate ignores the second
coordinate. -/
theorem spacePointUniformAvg_prod_fst_eq
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℝ) :
    Probability.avg (fun p : A × B => f p.1) = Probability.avg f := by
  rw [avg_prod_eq_avg_right]
  apply Probability.avg_eq_of_const
  intro a
  unfold Probability.avg
  have hcard : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card B ≠ 0)
  simp [Finset.sum_const, nsmul_eq_mul, hcard]

omit [Fintype K] [Algebra K F] [Fintype Fˣ] in
/-- A finite uniform average of functions bounded above by one is at most one. -/
theorem uniformAvg_le_one_of_pointwise_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ}
    (hf : ∀ ω : Ω, f ω ≤ 1) :
    Probability.avg f ≤ 1 := by
  have hconst :
      Probability.avg (fun _ω : Ω => (1 : ℝ)) = 1 := by
    unfold Probability.avg
    have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card Ω ≠ 0)
    simp [Finset.sum_const, nsmul_eq_mul, hcard]
  exact (Probability.avg_le_avg' hf).trans_eq hconst

omit [Fintype K] [Algebra K F] [Fintype Fˣ] in
/--
If `x,y ∈ [0,1]`, then their centered square is at most one.  This is the
pointwise bound used for the zero `t₀` slice in the SpacePoint sampler.
-/
theorem sq_sub_le_one_of_unit_interval {x y : ℝ}
    (hx_nonneg : 0 ≤ x) (hx_le_one : x ≤ 1)
    (hy_nonneg : 0 ≤ y) (hy_le_one : y ≤ 1) :
    (x - y) ^ (2 : ℕ) ≤ 1 := by
  have hleft : 0 ≤ 1 - (x - y) := by nlinarith
  have hright : 0 ≤ 1 + (x - y) := by nlinarith
  have hprod := mul_nonneg hleft hright
  nlinarith

omit [Fintype K] [Algebra K F] in
/--
Removing the zero element from the first coordinate of a finite-field average
costs at most its atom mass `1/|F|`, provided the zero fiber is bounded by one
and the nonzero fibers are nonnegative.
-/
theorem uniformAvg_field_le_units_avg_add_inv_card
    (φ : F → ℝ)
    (hφ_nonneg : ∀ a : F, 0 ≤ φ a)
    (hφ_zero_le_one : φ 0 ≤ 1) :
    Probability.avg φ ≤
      Probability.avg (fun u : Fˣ => φ (u : F)) + 1 / (Fintype.card F : ℝ) := by
  classical
  unfold Probability.avg
  let n : ℝ := Fintype.card F
  let r : ℝ := Fintype.card Fˣ
  let S : ℝ := ∑ u : Fˣ, φ (u : F)
  have hsum_nonzero :
      (∑ a : {a : F // a ≠ 0}, φ a.1) = S := by
    dsimp [S]
    symm
    exact Fintype.sum_equiv (unitsEquivNeZero (G₀ := F))
      (fun u : Fˣ => φ (u : F))
      (fun a : {a : F // a ≠ 0} => φ a.1)
      (fun _u => rfl)
  have hsum_split :
      (∑ a : F, φ a) = φ 0 + S := by
    rw [Fintype.sum_eq_add_sum_subtype_ne (f := φ) (a := 0)]
    rw [hsum_nonzero]
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun u _hu => hφ_nonneg (u : F)
  have hn_pos : 0 < n := by
    dsimp [n]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hr_pos : 0 < r := by
    dsimp [r]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Fˣ)
  have hcard_units_subtype :
      Fintype.card Fˣ = Fintype.card {a : F // a ≠ 0} :=
    Fintype.card_congr (unitsEquivNeZero (G₀ := F))
  have hcard_nonzero_subtype :
      Fintype.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
    rw [Fintype.card_subtype]
    have hfilter :
        ((Finset.univ : Finset F).filter (fun a : F => a ≠ 0)) =
          ({0} : Finset F)ᶜ := by
      ext a
      simp
    rw [hfilter, Finset.card_compl]
    simp
  have hcard_eq_nat :
      Fintype.card F = Fintype.card Fˣ + 1 := by
    rw [hcard_units_subtype, hcard_nonzero_subtype]
    have hcardF_pos_nat : 0 < Fintype.card F := Fintype.card_pos
    omega
  have hn_eq : n = r + 1 := by
    dsimp [n, r]
    exact_mod_cast hcard_eq_nat
  have hr_le_n : r ≤ n := by nlinarith
  have hS_div : S / n ≤ S / r := by
    field_simp [ne_of_gt hn_pos, ne_of_gt hr_pos]
    nlinarith
  calc
    (∑ a : F, φ a) / n
        = (φ 0 + S) / n := by rw [hsum_split]
    _ ≤ (1 + S) / n := by
          exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
    _ = 1 / n + S / n := by ring
    _ ≤ S / r + 1 / n := by linarith

omit [Fintype K] [Algebra K F] in
/--
Product form of `uniformAvg_field_le_units_avg_add_inv_card`: discarding the
zero first-coordinate slice in a bounded nonnegative observable loses at most
`1/|F|`.
-/
theorem uniformAvg_fieldProd_le_unitsProd_avg_add_inv_card
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : F × Ω → ℝ)
    (hf_nonneg : ∀ sample : F × Ω, 0 ≤ f sample)
    (hf_le_one : ∀ sample : F × Ω, f sample ≤ 1) :
    Probability.avg f ≤
      Probability.avg (fun sample : Fˣ × Ω => f ((sample.1 : F), sample.2)) +
        1 / (Fintype.card F : ℝ) := by
  classical
  have hall :
      Probability.avg f =
        Probability.avg (fun a : F => Probability.avg (fun ω : Ω => f (a, ω))) :=
    avg_prod_eq_avg_right f
  have hnonzero :
      Probability.avg (fun sample : Fˣ × Ω => f ((sample.1 : F), sample.2)) =
        Probability.avg (fun u : Fˣ => Probability.avg (fun ω : Ω => f ((u : F), ω))) :=
    avg_prod_eq_avg_right (fun sample : Fˣ × Ω => f ((sample.1 : F), sample.2))
  rw [hall, hnonzero]
  refine uniformAvg_field_le_units_avg_add_inv_card
    (F := F)
    (fun a : F => Probability.avg (fun ω : Ω => f (a, ω))) ?_ ?_
  · intro a
    exact Probability.avg_nonneg (fun ω => hf_nonneg (a, ω))
  · exact uniformAvg_le_one_of_pointwise_le
      (fun ω : Ω => hf_le_one (0, ω))

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The SpacePoint view density is the average of its internal subfield-line
densities after freezing `t₀` and `t₂`.
-/
theorem spacePointLemma10_2ViewDensity_eq_avg_viewLineDensity
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m) :
    spacePointLemma10_2ViewDensity
        (K := K) (F := F) (m := m) B P view =
      Probability.avg (fun a₀a₂ : F × F =>
        spacePointLemma10_2ViewLineDensity
          (K := K) (F := F) (m := m) B P view a₀a₂) := by
  classical
  let e := spacePointFinThreeCoordEquivLineProduct F
  let E : (Fin 3 → F) → Prop := fun a =>
    B (spacePointLinearCombination (K := K) (F := F)
        view.1 view.2.1 view.2.2 a) =
      MvPolynomial.eval
        (spacePointLinearCombination (K := K) (F := F)
          view.1 view.2.1 view.2.2 a) P
  let f : (F × F) × F → ℝ := fun p =>
    Agreement.propIndicator (E (e.symm p))
  have hcoords :
      spacePointLemma10_2ViewDensity
          (K := K) (F := F) (m := m) B P view =
        Probability.avg f := by
    calc
      spacePointLemma10_2ViewDensity
          (K := K) (F := F) (m := m) B P view
          = Probability.avg (fun a : Fin 3 → F => f (e a)) := by
            unfold spacePointLemma10_2ViewDensity eventProb
            apply Probability.avg_eq_of_const
            intro a
            simp [f, E, Agreement.propIndicator, e]
      _ = Probability.avg f := by
            exact spacePointUniformAvg_equiv e f
  rw [hcoords]
  rw [avg_prod_eq_avg_right]
  apply Probability.avg_eq_of_const
  intro a₀a₂
  unfold spacePointLemma10_2ViewLineDensity subfieldLineEventDensity
  apply Probability.avg_eq_of_const
  intro a₁
  simp [f, E, e, spacePointFinThreeCoordEquivLineProduct, Agreement.propIndicator,
    spacePointLinearCombination_eq_viewLinePoint]

/-- Nonzero-`t₀` samples for the internal-line sampler attached to SpacePoint
views. -/
@[ext]
structure SpacePointNonzeroViewLineSample
    (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F] [Fintype Fˣ]
    (m : ℕ) where
  t₀ : Fˣ
  z : ManifoldAmbient F m
  y₁ : ManifoldDirection K m
  y₂ : ManifoldDirection K m
  t₂ : F
deriving Fintype

/-- The independent leftover variables after projecting a nonzero internal
SpacePoint line sample to `(subfield direction, ambient base point)`. -/
@[ext]
structure SpacePointNonzeroViewLineLeftover
    (K F : Type*) [Field K] [Field F] [Fintype K] [Fintype F] [Fintype Fˣ]
    (m : ℕ) where
  t₀ : Fˣ
  y₂ : ManifoldDirection K m
  t₂ : F
deriving Fintype

/-- The view component of a nonzero internal-line sample. -/
def SpacePointNonzeroViewLineSample.view
    (s : SpacePointNonzeroViewLineSample K F m) :
    ManifoldLDTView K F m :=
  (s.z, s.y₁, s.y₂)

/-- The frozen `(t₀,t₂)` coordinates of a nonzero internal-line sample. -/
def SpacePointNonzeroViewLineSample.frozenCoords
    (s : SpacePointNonzeroViewLineSample K F m) : F × F :=
  ((s.t₀ : F), s.t₂)

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Coordinates of the nonzero internal-line sampler as a nonzero first field
coordinate, a SpacePoint view, and the remaining frozen field coordinate.
-/
def spacePointNonzeroViewLineSampleCoordEquiv :
    SpacePointNonzeroViewLineSample K F m ≃
      Fˣ × (ManifoldLDTView K F m × F) where
  toFun s := (s.t₀, (s.view, s.t₂))
  invFun p :=
    { t₀ := p.1
      z := p.2.1.1
      y₁ := p.2.1.2.1
      y₂ := p.2.1.2.2
      t₂ := p.2.2 }
  left_inv := by
    intro s
    rfl
  right_inv := by
    intro p
    rfl

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
For `t₀ ≠ 0`, the map
`(t₀,z,y₁,y₂,t₂) ↦ (y₁,t₀ z + t₂ y₂)` is a product projection after an
explicit affine change of variables.  This is the exact finite uniformity
used by the nonzero slice of the sampler variance proof.
-/
def spacePointNonzeroViewLineProjectionEquiv :
    SpacePointNonzeroViewLineSample K F m ≃
      ((ManifoldDirection K m × ManifoldAmbient F m) ×
        SpacePointNonzeroViewLineLeftover K F m) where
  toFun s :=
    ((s.y₁, (s.t₀ : F) • s.z + s.t₂ • embeddedDirection (F := F) s.y₂),
      { t₀ := s.t₀, y₂ := s.y₂, t₂ := s.t₂ })
  invFun p :=
    { t₀ := p.2.t₀
      z := (p.2.t₀ : F)⁻¹ •
        (p.1.2 - p.2.t₂ • embeddedDirection (F := F) p.2.y₂)
      y₁ := p.1.1
      y₂ := p.2.y₂
      t₂ := p.2.t₂ }
  left_inv := by
    intro s
    ext i <;> simp
  right_inv := by
    intro p
    ext i <;> simp

omit [DecidableEq F] in
/--
The projected `(subfield direction, ambient line base)` coordinate of the
nonzero internal SpacePoint line sampler is uniform.
-/
theorem uniformAvg_spacePointNonzeroViewLineProjection_eq
    (g : (ManifoldDirection K m × ManifoldAmbient F m) → ℝ) :
    Probability.avg (fun s : SpacePointNonzeroViewLineSample K F m =>
        g (s.y₁, (s.t₀ : F) • s.z +
          s.t₂ • embeddedDirection (F := F) s.y₂)) =
      Probability.avg g := by
  classical
  have : Nonempty (SpacePointNonzeroViewLineLeftover K F m) :=
    ⟨{ t₀ := (1 : Fˣ), y₂ := 0, t₂ := 0 }⟩
  let e := spacePointNonzeroViewLineProjectionEquiv (K := K) (F := F) (m := m)
  calc
    Probability.avg (fun s : SpacePointNonzeroViewLineSample K F m =>
        g (s.y₁, (s.t₀ : F) • s.z +
          s.t₂ • embeddedDirection (F := F) s.y₂))
        =
      Probability.avg (fun p :
          (ManifoldDirection K m × ManifoldAmbient F m) ×
            SpacePointNonzeroViewLineLeftover K F m =>
          g p.1) := by
        exact spacePointUniformAvg_equiv e
          (fun p :
            (ManifoldDirection K m × ManifoldAmbient F m) ×
              SpacePointNonzeroViewLineLeftover K F m =>
            g p.1)
    _ = Probability.avg g := by
        exact spacePointUniformAvg_prod_fst_eq g

omit [DecidableEq F] in
/--
The centered second moment of the nonzero-`t₀` internal-line density is exactly
the concrete subfield-line second moment.
-/
theorem spacePointNonzeroViewLineDensity_secondMoment_eq_concrete
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun s : SpacePointNonzeroViewLineSample K F m =>
      (spacePointLemma10_2ViewLineDensity
          (K := K) (F := F) (m := m) B P s.view s.frozenCoords -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) =
      Probability.avg (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
        (subfieldLineEventDensity (K := K) (F := F)
            (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P) sample -
          eventProb (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)) ^
          (2 : ℕ)) := by
  classical
  let E : ManifoldAmbient F m → Prop := fun x => B x = MvPolynomial.eval x P
  calc
    Probability.avg (fun s : SpacePointNonzeroViewLineSample K F m =>
      (spacePointLemma10_2ViewLineDensity
          (K := K) (F := F) (m := m) B P s.view s.frozenCoords -
        lowDegreeAgreementProb B P) ^ (2 : ℕ))
        =
      Probability.avg (fun s : SpacePointNonzeroViewLineSample K F m =>
        (subfieldLineEventDensity (K := K) (F := F) E
            (s.y₁, (s.t₀ : F) • s.z +
              s.t₂ • embeddedDirection (F := F) s.y₂) -
          eventProb E) ^ (2 : ℕ)) := by
        apply Probability.avg_eq_of_const
        intro s
        simp [spacePointLemma10_2ViewLineDensity,
          SpacePointNonzeroViewLineSample.view,
          SpacePointNonzeroViewLineSample.frozenCoords,
          E, lowDegreeAgreementProb]
    _ =
      Probability.avg (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
        (subfieldLineEventDensity (K := K) (F := F) E sample -
          eventProb E) ^ (2 : ℕ)) := by
        exact uniformAvg_spacePointNonzeroViewLineProjection_eq
          (K := K) (F := F) (m := m)
          (fun sample : ManifoldDirection K m × ManifoldAmbient F m =>
            (subfieldLineEventDensity (K := K) (F := F) E sample -
              eventProb E) ^ (2 : ℕ))

/--
Concrete nonzero-slice variance bound for the internal SpacePoint line
sampler.
-/
theorem spacePointNonzeroViewLineDensity_variance_le_inv_cardK
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun s : SpacePointNonzeroViewLineSample K F m =>
      (spacePointLemma10_2ViewLineDensity
          (K := K) (F := F) (m := m) B P s.view s.frozenCoords -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
      1 / (Fintype.card K : ℝ) := by
  classical
  let E : ManifoldAmbient F m → Prop := fun x => B x = MvPolynomial.eval x P
  rw [spacePointNonzeroViewLineDensity_secondMoment_eq_concrete
    (K := K) (F := F) (m := m) B P]
  have hvariance :=
    subfieldLineEventDensity_variance_le_eventProb_div_card
      (K := K) (F := F) (m := m) E
  have hprob : eventProb E ≤ 1 := eventProb_le_one E
  exact hvariance.trans (div_le_div_of_nonneg_right hprob (Nat.cast_nonneg _))

omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
Exact view explanation immediately gives the low local-degree restriction
needed by the top-homogeneous pruning theorem.
-/
theorem spacePointRestrictionDegreeLE_of_spacePointLemma10_2ViewExplains
    (A : DeterministicSpacePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m)
    (hExplains : spacePointLemma10_2ViewExplains
      (K := K) (F := F) (m := m) (d0 := d0) A P view) :
    spacePointRestrictionDegreeLE (K := K) (F := F) P view d0 := by
  unfold spacePointRestrictionDegreeLE
  rw [hExplains]
  exact A.toLowDegreeManifoldLDTOracle.degree_le view

omit [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
If a global polynomial explains a view, then local oracle consistency on that
view is bounded by the candidate's local point-density on the same view.
-/
theorem spacePointLemma10_2ViewConsistencyMass_le_density_of_explains
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (P : MvPolynomial (Fin m) F)
    (view : ManifoldLDTView K F m)
    (hExplains : spacePointLemma10_2ViewExplains
      (K := K) (F := F) (m := m) (d0 := d0) A P view) :
    spacePointLemma10_2ViewConsistencyMass
        (K := K) (F := F) (m := m) (d0 := d0) B A view ≤
      spacePointLemma10_2ViewDensity
        (K := K) (F := F) (m := m) B P view := by
  apply eventProb_mono
  intro a ha
  have hglobal :
      MvPolynomial.eval
          (spacePointLinearCombination (K := K) (F := F)
            view.1 view.2.1 view.2.2 a) P =
        MvPolynomial.eval a
          (manifoldRestrictionPolynomial (K := K) (F := F)
            view.1 view.2.1 view.2.2 P) := by
    rw [eval_manifoldRestrictionPolynomial]
    congr 1
  rw [hglobal]
  rw [hExplains]
  exact ha.symm

/--
Corollary 5.8 in the view-density form needed by MR Lemma 10.2.
-/
theorem spacePointLemma10_2ViewDensity_variance_le_inv_cardK_add_inv_cardF
    (B : ManifoldAmbient F m → F)
    (P : MvPolynomial (Fin m) F) :
    Probability.avg (fun view : ManifoldLDTView K F m =>
      (spacePointLemma10_2ViewDensity
          (K := K) (F := F) (m := m) B P view -
        lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
        1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ) := by
  classical
  let μ : ℝ := lowDegreeAgreementProb B P
  let lineSq : ManifoldLDTView K F m × (F × F) → ℝ := fun sample =>
    (spacePointLemma10_2ViewLineDensity
        (K := K) (F := F) (m := m) B P sample.1 sample.2 - μ) ^ (2 : ℕ)
  let fieldLineSq : F × (ManifoldLDTView K F m × F) → ℝ := fun sample =>
    (spacePointLemma10_2ViewLineDensity
        (K := K) (F := F) (m := m) B P sample.2.1 (sample.1, sample.2.2) -
      μ) ^ (2 : ℕ)
  have hglobal_nonneg : 0 ≤ μ := by
    simpa [μ, lowDegreeAgreementProb] using
      eventProb_nonneg
        (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
  have hglobal_le_one : μ ≤ 1 := by
    simpa [μ, lowDegreeAgreementProb] using
      eventProb_le_one
        (fun x : ManifoldAmbient F m => B x = MvPolynomial.eval x P)
  have hline_bound : ∀ sample : F × (ManifoldLDTView K F m × F),
      fieldLineSq sample ≤ 1 := by
    intro sample
    exact sq_sub_le_one_of_unit_interval
      (spacePointLemma10_2ViewLineDensity_nonneg
        (K := K) (F := F) (m := m) B P sample.2.1 (sample.1, sample.2.2))
      (spacePointLemma10_2ViewLineDensity_le_one
        (K := K) (F := F) (m := m) B P sample.2.1 (sample.1, sample.2.2))
      hglobal_nonneg hglobal_le_one
  have hline_nonneg : ∀ sample : F × (ManifoldLDTView K F m × F),
      0 ≤ fieldLineSq sample := by
    intro sample
    exact sq_nonneg _
  have hview_jensen :
      Probability.avg (fun view : ManifoldLDTView K F m =>
        (spacePointLemma10_2ViewDensity
            (K := K) (F := F) (m := m) B P view -
          μ) ^ (2 : ℕ)) ≤
        Probability.avg lineSq := by
    have : Nonempty (F × F) := ⟨(0, 0)⟩
    exact subspace_density_variance_le_line_density_variance
      (Subspace := ManifoldLDTView K F m) (Line := F × F)
      (lineDensity := fun view a₀a₂ =>
        spacePointLemma10_2ViewLineDensity
          (K := K) (F := F) (m := m) B P view a₀a₂)
      (subspaceDensity := fun view =>
        spacePointLemma10_2ViewDensity
          (K := K) (F := F) (m := m) B P view)
      (globalDensity := μ)
      (fun view =>
        spacePointLemma10_2ViewDensity_eq_avg_viewLineDensity
          (K := K) (F := F) (m := m) B P view)
  have hline_reindex :
      Probability.avg lineSq = Probability.avg fieldLineSq := by
    let e : ManifoldLDTView K F m × (F × F) ≃
        F × (ManifoldLDTView K F m × F) :=
      { toFun := fun sample => (sample.2.1, (sample.1, sample.2.2))
        invFun := fun sample => (sample.2.1, (sample.1, sample.2.2))
        left_inv := by
          intro sample
          rfl
        right_inv := by
          intro sample
          rfl }
    calc
      Probability.avg lineSq = Probability.avg (fun sample : ManifoldLDTView K F m × (F × F) =>
          fieldLineSq (e sample)) := by
          apply Probability.avg_eq_of_const
          intro sample
          rfl
      _ = Probability.avg fieldLineSq := by
          exact spacePointUniformAvg_equiv e fieldLineSq
  have hnonzero_reindex :
      Probability.avg
          (fun sample : Fˣ × (ManifoldLDTView K F m × F) =>
            fieldLineSq ((sample.1 : F), sample.2)) =
        Probability.avg (fun s : SpacePointNonzeroViewLineSample K F m =>
          (spacePointLemma10_2ViewLineDensity
              (K := K) (F := F) (m := m) B P s.view s.frozenCoords -
            μ) ^ (2 : ℕ)) := by
    let e := spacePointNonzeroViewLineSampleCoordEquiv (K := K) (F := F) (m := m)
    let g : Fˣ × (ManifoldLDTView K F m × F) → ℝ := fun sample =>
      fieldLineSq ((sample.1 : F), sample.2)
    have h := spacePointUniformAvg_equiv e g
    symm
    calc
      Probability.avg (fun s : SpacePointNonzeroViewLineSample K F m =>
          (spacePointLemma10_2ViewLineDensity
              (K := K) (F := F) (m := m) B P s.view s.frozenCoords -
            μ) ^ (2 : ℕ))
          =
        Probability.avg (fun s : SpacePointNonzeroViewLineSample K F m => g (e s)) := by
          apply Probability.avg_eq_of_const
          intro s
          rfl
      _ = Probability.avg g := h
  have hfield :
      Probability.avg fieldLineSq ≤
        Probability.avg
            (fun sample : Fˣ × (ManifoldLDTView K F m × F) =>
              fieldLineSq ((sample.1 : F), sample.2)) +
          1 / (Fintype.card F : ℝ) :=
    uniformAvg_fieldProd_le_unitsProd_avg_add_inv_card
      (F := F) (Ω := ManifoldLDTView K F m × F)
      fieldLineSq hline_nonneg hline_bound
  have hnonzero :
      Probability.avg
          (fun sample : Fˣ × (ManifoldLDTView K F m × F) =>
            fieldLineSq ((sample.1 : F), sample.2)) ≤
        1 / (Fintype.card K : ℝ) := by
    rw [hnonzero_reindex]
    simpa [μ] using
      spacePointNonzeroViewLineDensity_variance_le_inv_cardK
        (K := K) (F := F) (m := m) B P
  calc
    Probability.avg (fun view : ManifoldLDTView K F m =>
      (spacePointLemma10_2ViewDensity
          (K := K) (F := F) (m := m) B P view -
        lowDegreeAgreementProb B P) ^ (2 : ℕ))
        = Probability.avg (fun view : ManifoldLDTView K F m =>
            (spacePointLemma10_2ViewDensity
                (K := K) (F := F) (m := m) B P view -
              μ) ^ (2 : ℕ)) := by
          rfl
    _ ≤ Probability.avg lineSq := hview_jensen
    _ = Probability.avg fieldLineSq := hline_reindex
    _ ≤ Probability.avg
          (fun sample : Fˣ × (ManifoldLDTView K F m × F) =>
            fieldLineSq ((sample.1 : F), sample.2)) +
        1 / (Fintype.card F : ℝ) := hfield
    _ ≤ 1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ) := by
          linarith

/--
Bundled high-degree list and sampler data produced in the paper's proof of
MR Lemma 10.2.

This is the nontrivial list-production output of Lemmas 6.1, 6.2, 6.3,
Corollary 5.8, and Lemma 10.1: a short list of degree-`≤ m*d0` candidates,
enough local explanation mass after pruning, and the sampler variance budget
needed to select one globally heavy candidate.  The final degree collapse is
then a finite theorem proved in
`PCP.MRLowDegree.SpacePoint.Decoding.ConsolidationPrereqs`.
-/
structure PlowDimLemma10_2HighDegreeListData
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) where
  Good : Finset (MvPolynomial (Fin m) F)
  Consistent : ManifoldLDTView K F m → Prop
  Explains : MvPolynomial (Fin m) F → ManifoldLDTView K F m → Prop
  density : MvPolynomial (Fin m) F → ManifoldLDTView K F m → ℝ
  δPrune : ℝ
  εPrune : ℝ
  β : ℝ
  level : ℝ
  rad : ℝ
  γ : ℝ
  δList : ℝ
  samplerH : ℝ
  Fbudget : ℝ
  degree_bound :
    ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0
  explains_low :
    ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
      ∀ view : ManifoldLDTView K F m, Explains P view →
        spacePointRestrictionDegreeLE (K := K) (F := F) P view d0
  pruneBudget :
    (Good.card : ℝ) *
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) ≤
      εPrune
  full :
    1 - δPrune ≤
      eventProb (fun view : ManifoldLDTView K F m =>
        ¬ Consistent view ∨ ListSoundness.goodIndexedEvent Good Explains view)
  inconsistent :
    eventProb (fun view : ManifoldLDTView K F m => ¬ Consistent view) ≤ β
  gamma_le : γ ≤ 1 - δPrune - εPrune - β
  explains_level :
    ∀ P : MvPolynomial (Fin m) F, ∀ view : ManifoldLDTView K F m,
      P ∈ usefulSublist Good Explains
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) →
      Explains P view → level ≤ density P view
  density_eq :
    ∀ P : MvPolynomial (Fin m) F, ∀ view : ManifoldLDTView K F m,
      P ∈ usefulSublist Good Explains
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) →
      density P view =
        spacePointLemma10_2ViewDensity
          (K := K) (F := F) (m := m) B P view
  rad_pos : 0 < rad
  H_pos : 0 < samplerH
  Fbudget_pos : 0 < Fbudget
  rad_le : rad ≤ level - plowDimLemma10_2TargetAgreement
    (K := K) (F := F) (m := m) (d0 := d0) B A
  card_bound :
    ((usefulSublist Good Explains
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ))).card : ℝ)
      ≤ 4 / δList
  budget :
    (4 / δList) * ((1 / samplerH + 1 / Fbudget) / rad ^ (2 : ℕ)) < γ
  variance :
    ∀ P : MvPolynomial (Fin m) F,
      P ∈ usefulSublist Good Explains
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) →
      Probability.avg (fun view : ManifoldLDTView K F m =>
        (density P view - lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
          1 / samplerH + 1 / Fbudget

/--
The list-production and pruning phase of MR Lemma 10.2.

This is the output of Lemma 10.1 plus the Section 6 list decoder, view-level
explanation, top-homogeneous degree spotting, and useful-sublist pruning.  It
does not include the final sampler variance/budget fields.
-/
structure PlowDimLemma10_2ListPruningData
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0) where
  Good : Finset (MvPolynomial (Fin m) F)
  Consistent : ManifoldLDTView K F m → Prop
  Explains : MvPolynomial (Fin m) F → ManifoldLDTView K F m → Prop
  density : MvPolynomial (Fin m) F → ManifoldLDTView K F m → ℝ
  δPrune : ℝ
  εPrune : ℝ
  β : ℝ
  level : ℝ
  rad : ℝ
  γ : ℝ
  δList : ℝ
  degree_bound :
    ∀ P : MvPolynomial (Fin m) F, P ∈ Good → P.totalDegree ≤ m * d0
  explains_low :
    ∀ P : MvPolynomial (Fin m) F, P ∈ Good →
      ∀ view : ManifoldLDTView K F m, Explains P view →
        spacePointRestrictionDegreeLE (K := K) (F := F) P view d0
  pruneBudget :
    (Good.card : ℝ) *
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) ≤
      εPrune
  full :
    1 - δPrune ≤
      eventProb (fun view : ManifoldLDTView K F m =>
        ¬ Consistent view ∨ ListSoundness.goodIndexedEvent Good Explains view)
  inconsistent :
    eventProb (fun view : ManifoldLDTView K F m => ¬ Consistent view) ≤ β
  gamma_le : γ ≤ 1 - δPrune - εPrune - β
  explains_level :
    ∀ P : MvPolynomial (Fin m) F, ∀ view : ManifoldLDTView K F m,
      P ∈ usefulSublist Good Explains
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) →
      Explains P view → level ≤ density P view
  density_eq :
    ∀ P : MvPolynomial (Fin m) F, ∀ view : ManifoldLDTView K F m,
      P ∈ usefulSublist Good Explains
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) →
      density P view =
        spacePointLemma10_2ViewDensity
          (K := K) (F := F) (m := m) B P view
  rad_pos : 0 < rad
  rad_le : rad ≤ level - plowDimLemma10_2TargetAgreement
    (K := K) (F := F) (m := m) (d0 := d0) B A
  card_bound :
    ((usefulSublist Good Explains
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ))).card : ℝ)
      ≤ 4 / δList
  sampler_budget :
    (4 / δList) *
        ((1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) /
          rad ^ (2 : ℕ)) <
      γ

/--
The sampler-variance and parameter-budget phase of MR Lemma 10.2,
after the useful high-degree list has been pruned.
-/
structure PlowDimLemma10_2SamplerData
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (phase : PlowDimLemma10_2ListPruningData B A) where
  samplerH : ℝ
  Fbudget : ℝ
  H_pos : 0 < samplerH
  Fbudget_pos : 0 < Fbudget
  budget :
    (4 / phase.δList) * ((1 / samplerH + 1 / Fbudget) / phase.rad ^ (2 : ℕ)) <
      phase.γ
  variance :
    ∀ P : MvPolynomial (Fin m) F,
      P ∈ usefulSublist phase.Good phase.Explains
        ((m * d0 : ℝ) / (Fintype.card F : ℝ) + 1 / (Fintype.card F : ℝ)) →
      Probability.avg (fun view : ManifoldLDTView K F m =>
        (phase.density P view - lowDegreeAgreementProb B P) ^ (2 : ℕ)) ≤
          1 / samplerH + 1 / Fbudget

namespace PlowDimLemma10_2HighDegreeListData

/-- Assemble the bundled Lemma 10.2 list data from its two phases (list pruning and sampler
data). -/
def ofPhases
    {B : ManifoldAmbient F m → F}
    {A : DeterministicSpacePointOracle K F m d0}
    (phase : PlowDimLemma10_2ListPruningData B A)
    (sampler : PlowDimLemma10_2SamplerData B A phase) :
    PlowDimLemma10_2HighDegreeListData B A where
  Good := phase.Good
  Consistent := phase.Consistent
  Explains := phase.Explains
  density := phase.density
  δPrune := phase.δPrune
  εPrune := phase.εPrune
  β := phase.β
  level := phase.level
  rad := phase.rad
  γ := phase.γ
  δList := phase.δList
  samplerH := sampler.samplerH
  Fbudget := sampler.Fbudget
  degree_bound := phase.degree_bound
  explains_low := phase.explains_low
  pruneBudget := phase.pruneBudget
  full := phase.full
  inconsistent := phase.inconsistent
  gamma_le := phase.gamma_le
  explains_level := phase.explains_level
  density_eq := phase.density_eq
  rad_pos := phase.rad_pos
  H_pos := sampler.H_pos
  Fbudget_pos := sampler.Fbudget_pos
  rad_le := phase.rad_le
  card_bound := phase.card_bound
  budget := sampler.budget
  variance := sampler.variance

/--
The finite last step of Lemma 10.2 from produced high-degree list data: pruning
and top-homogeneous spotting make the selected candidate
degree-`≤ d0`, while sampler consolidation gives the target global agreement.
-/
theorem exists_lowDegree_decoder
    {B : ManifoldAmbient F m → F}
    {A : DeterministicSpacePointOracle K F m d0}
    (data : PlowDimLemma10_2HighDegreeListData B A) :
    ∃ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ d0 ∧
        plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A ≤
            lowDegreeAgreementProb B P := by
  classical
  rcases
      spacePoint_pruned_degreeConsolidation_selects_lowDegree_candidate
        (K := K) (F := F) (Candidate := MvPolynomial (Fin m) F)
        (m := m) (d0 := d0)
        data.Good data.Consistent data.Explains data.density
        (fun P : MvPolynomial (Fin m) F => lowDegreeAgreementProb B P)
        (fun P : MvPolynomial (Fin m) F => P)
        (δPrune := data.δPrune) (ε := data.εPrune) (β := data.β)
        (level := data.level)
        (τ := plowDimLemma10_2TargetAgreement
          (K := K) (F := F) (m := m) (d0 := d0) B A)
        (rad := data.rad) (γ := data.γ) (δList := data.δList)
        (H := data.samplerH) (Fbudget := data.Fbudget)
        data.degree_bound data.explains_low data.pruneBudget data.full
        data.inconsistent data.gamma_le data.explains_level
        data.rad_pos data.H_pos data.Fbudget_pos data.rad_le
        data.card_bound data.budget data.variance with
    ⟨P, _hUseful, _hGood, hdeg, hagree⟩
  exact ⟨P, hdeg, hagree⟩

end PlowDimLemma10_2HighDegreeListData

/--
Sampler variance and numerical budget phase for MR Lemma 10.2.

This is the Corollary 5.8 sampler estimate in the `ManifoldLDTView`
density form, together with the paper's parameter choices for `rad`, `γ`,
`δList`, `|H|`, and `|F|`.
-/
theorem plowDim_lemma10_2_samplerData
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (phase : PlowDimLemma10_2ListPruningData B A) :
    Nonempty (PlowDimLemma10_2SamplerData B A phase) := by
  refine ⟨
    { samplerH := (Fintype.card K : ℝ)
      Fbudget := (Fintype.card F : ℝ)
      H_pos := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
      Fbudget_pos := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
      budget := by
        simpa using phase.sampler_budget
      variance := ?_ }⟩
  intro P hP
  have hvariance :=
    spacePointLemma10_2ViewDensity_variance_le_inv_cardK_add_inv_cardF
      (K := K) (F := F) (m := m) B P
  calc
    Probability.avg (fun view : ManifoldLDTView K F m =>
        (phase.density P view - lowDegreeAgreementProb B P) ^ (2 : ℕ))
        =
      Probability.avg (fun view : ManifoldLDTView K F m =>
        (spacePointLemma10_2ViewDensity
            (K := K) (F := F) (m := m) B P view -
          lowDegreeAgreementProb B P) ^ (2 : ℕ)) := by
        apply Probability.avg_eq_of_const
        intro view
        rw [phase.density_eq P view hP]
    _ ≤ 1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ) := hvariance

end

end
end PCP.MRLowDegree
