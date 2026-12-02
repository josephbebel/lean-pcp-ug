import PCP.MRLowDegree.DimensionInduction.ListProduction
import PCP.MRLowDegree.Section6.Lemma65.Summation
import PCP.MRLowDegree.DimensionInduction.GoingUp.Conversion
import PCP.MRLowDegree.Section8.Lemma82.Probabilistic

/-!
# One step of the dimension induction for the fixed-core surface

One step of the dimension induction of Lemma 9.1 of Moshkovitz–Raz, *Sub-constant error low
degree test of almost-linear size*, for the fixed-core patched plane-point surface
`plowDimLemma9FixedCorePatchedSurface`: given the Section 6 list production, the degree collapse
of Lemma 6.5, the sampler selection of Lemma 6.3, the hyperplane restriction geometry and the
Section 8 going-up step for dimension `k + 1`, the surface satisfies `FlatGeometry` in dimension
`k + 1`. The three theorems differ in the form of the Section 8 input.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F View Point : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable [Fintype View] [Nonempty View] [Fintype Point] [Nonempty Point]
variable {k d0 : ℕ}

/--
One step of the induction of Lemma 9.1 for the fixed-core surface in dimension `k + 1`: from

* the Section 6 list production (as a consequence of `Claim1`);
* the degree collapse of Lemma 6.5;
* the pointwise sampler selection of Lemma 6.3;
* the hyperplane restriction geometry of Claim 9.1.2;
* the Section 8 going-up consolidation,

the surface satisfies `FlatGeometry K F d0 (k + 1)`.
-/
theorem fixedCorePatched_stepFlatGeometry_of_geometricContracts
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (section6 :
      Claim1 K F
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0 →
        MRLemma9Section6ListProductionData K F
          (PlowDimPlanePointSample K F (k + 1))
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (degreeCollapse :
      DegreeCollapse K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (selection :
      MRLemma9PointwiseSelectionData K F View Point
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (restriction :
      PlowDimFixedCoreHyperplaneRestrictionGeometry
        (K := K) (F := F) (d0 := d0) hk B A c)
    (goingUp :
      MRLemma9Section8ConsolidationData K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0) :
    FlatGeometry K F d0 (k + 1)
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) := by
  classical
  refine
    PlowDimFixedCoreHyperplaneRestrictionGeometry.stepFlatGeometry
      (K := K) (F := F) (d0 := d0) hk B A c restriction goingUp
      ?_ ?_ ?_
  · intro hClaim1
    exact (section6 hClaim1).toClaim1ToClaim2ListData
  · exact degreeCollapse
  · exact selection.toClaim1ToClaim2Selection

/--
The same step with the Section 8 input required only for the represented hyperplane
restrictions of `restriction`, as a `GoingUpFor` statement.
-/
theorem fixedCorePatched_stepFlatGeometry_of_geometricContractsForRestriction
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (section6 :
      Claim1 K F
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0 →
        MRLemma9Section6ListProductionData K F
          (PlowDimPlanePointSample K F (k + 1))
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (degreeCollapse :
      DegreeCollapse K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (selection :
      MRLemma9PointwiseSelectionData K F View Point
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (restriction :
      PlowDimFixedCoreHyperplaneRestrictionGeometry
        (K := K) (F := F) (d0 := d0) hk B A c)
    (goingUp :
      GoingUpFor K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0
        (PlowDimFixedCoreHyperplaneRestrictionGeometry.toHyperplaneRestrictions
          (K := K) (F := F) (d0 := d0) restriction)) :
    FlatGeometry K F d0 (k + 1)
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) := by
  classical
  refine
    PlowDimFixedCoreHyperplaneRestrictionGeometry.stepFlatGeometryOfRestrictionGoingUp
      (K := K) (F := F) (d0 := d0) hk B A c restriction goingUp
      ?_ ?_ ?_
  · intro hClaim1
    exact (section6 hClaim1).toClaim1ToClaim2ListData
  · exact degreeCollapse
  · exact selection.toClaim1ToClaim2Selection

/--
The same step with the Section 8 input given as
`PlowDimFixedCoreSection8ProbabilisticGoingUpData` (module
`PCP.MRLowDegree.Section8.Lemma82.Probabilistic`), a statement about probabilities
(`eventProb`) of the plane-point samples. It is converted to the going-up step for the
represented hyperplane restrictions by `GoingUp.ofProbabilisticGoingUp` and
`GoingUp.toRestriction`.
-/
theorem fixedCorePatched_stepFlatGeometry_of_probabilisticGoingUp
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (section6 :
      Claim1 K F
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0 →
        MRLemma9Section6ListProductionData K F
          (PlowDimPlanePointSample K F (k + 1))
          (plowDimLemma9FixedCorePatchedSurface
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (degreeCollapse :
      DegreeCollapse K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (selection :
      MRLemma9PointwiseSelectionData K F View Point
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0)
    (restriction :
      PlowDimFixedCoreHyperplaneRestrictionGeometry
        (K := K) (F := F) (d0 := d0) hk B A c)
    (goingUp :
      PlowDimFixedCoreSection8ProbabilisticGoingUpData K F
        (plowDimLemma9FixedCorePatchedSurface
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) d0) :
    FlatGeometry K F d0 (k + 1)
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) := by
  classical
  refine
    fixedCorePatched_stepFlatGeometry_of_geometricContractsForRestriction
      (K := K) (F := F) (View := View) (Point := Point) (d0 := d0)
      hk B A c section6 degreeCollapse selection restriction ?_
  exact
    (GoingUp.ofProbabilisticGoingUp
      (K := K) (F := F) (k := k) (d := d0) goingUp).toRestriction
      (PlowDimFixedCoreHyperplaneRestrictionGeometry.toHyperplaneRestrictions
        (K := K) (F := F) (d0 := d0) restriction)

end

end
end PCP.MRLowDegree
