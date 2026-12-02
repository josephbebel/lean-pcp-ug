import PCP.MRLowDegree.DimensionInduction.RecursiveGeometry

/-!
# Hyperplane restrictions of the patched fixed-core surface

In the dimension induction of Lemma 9.1 of Moshkovitz–Raz, *Sub-constant error low degree test
of almost-linear size*, the patched fixed-core surface in dimension `k + 1` is compared with its
restrictions to represented hyperplanes. This file proves:

* `patched_restrictedSurface_reindex_eq`: the consistency of the surface restricted to a
  represented hyperplane `h` equals the acceptance probability of the patched ambient oracle on
  samples lifted through `h`;
* `patchedSurfaceConsistency_le_avg_restrictedPlaneOracleSurface`: the consistency of the
  patched surface is at most the average consistency of its hyperplane restrictions;

and assembles from these, and the induction hypothesis on the restrictions, the hyperplane
restriction geometry `PlowDimFixedCoreHyperplaneRestrictionGeometry`.
-/

namespace PCP.MRLowDegree
section

open DHK PCP.MRLowDegree.Section9

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {k d0 : ℕ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The consistency of the patched fixed-core surface restricted to the represented hyperplane `h`
equals the acceptance probability of the patched ambient oracle on samples lifted through `h`.

The restricted surface is by definition the plane-point surface of the pulled-back oracle, and
`plowDimFixedCoreHyperplaneRestrictedConsistency_eq_pullback` identifies its acceptance
probability with the lifted one.
-/
theorem patched_restrictedSurface_reindex_eq
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    (plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
        (K := K) (F := F) (d0 := d0) h B A c).consistency =
      eventProb (fun sample : PlowDimPlanePointSample K F k =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := k + 1) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
          (h.liftPlanePointSample sample)) := by
  rw [plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface,
    plowDimPlanePointOracleSurface]
  exact (plowDimFixedCoreHyperplaneRestrictedConsistency_eq_pullback
    (K := K) (F := F) (d0 := d0) h B A c).symm

omit [DecidableEq F] [Fintype Fˣ] in
/--
For `k ≥ 2`, the consistency of the patched fixed-core surface in dimension `k + 1` is at most
the average, over represented hyperplane indices, of the consistencies of its restrictions.

This is the `consistency_le_average` property of `HyperplaneRestrictions` for the patched
surface. It is an inequality because degenerate direction pairs are accepted automatically and
are overweighted by the product sampler.

The proof rewrites the left-hand side by
`plowDimLemma9FixedCorePatchedSurface_eq_planePointOracleSurface`, each summand on the right by
`patched_restrictedSurface_reindex_eq` and
`eventProb_liftPlanePointAccepts_eq_planeOracleFlatSurfaceConsistency`, and applies
`plowDimPlaneOracleSurface_consistency_le_average_hyperplanePullbacks` to the patched oracle.
-/
theorem patchedSurfaceConsistency_le_avg_restrictedPlaneOracleSurface
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c).consistency ≤
      Probability.avg (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        (plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
          (K := K) (F := F) (d0 := d0)
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
          B A c).consistency) := by
  set patchedOracle :=
    deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := k + 1) (d0 := d0) B A c with hpatched
  rw [plowDimLemma9FixedCorePatchedSurface_eq_planePointOracleSurface
    (K := K) (F := F) (m := k + 1) (d0 := d0) B A c, ← hpatched]
  have hrhs :
      (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        (plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
          (K := K) (F := F) (d0 := d0)
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
          B A c).consistency) =
      (fun i : PlowDimRepresentedHyperplaneIndex K F k =>
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0)
          (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
          B patchedOracle).consistency) := by
    funext i
    rw [patched_restrictedSurface_reindex_eq
      (K := K) (F := F) (d0 := d0)
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i) B A c,
      ← hpatched,
      eventProb_liftPlanePointAccepts_eq_planeOracleFlatSurfaceConsistency
        (K := K) (F := F) (d0 := d0)
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
        B patchedOracle]
  rw [hrhs]
  exact
    plowDimPlaneOracleSurface_consistency_le_average_hyperplanePullbacks
      (K := K) (F := F) (d0 := d0) hk B patchedOracle

omit [Fintype Fˣ] in
/--
The hyperplane restriction geometry of the patched fixed-core surface in dimension `k + 1`,
given `FlatGeometry` in dimension `k` for each of its restrictions to represented hyperplanes
(the induction hypothesis of the step
`PlowDimFixedCoreHyperplaneRestrictionGeometry.stepFlatGeometryOfRestrictionGoingUp`).

The hyperplanes are the represented-hyperplane indices, the restricted surfaces are the
restricted plane-oracle surfaces, and `consistency_le_average` is
`patchedSurfaceConsistency_le_avg_restrictedPlaneOracleSurface`.
-/
def plowDimFixedCorePatchedHyperplaneRestrictionGeometry_of_restrictedFlatGeometry
    (hk : 2 ≤ k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (hRestrictFlat :
      ∀ i : PlowDimRepresentedHyperplaneIndex K F k,
        FlatGeometry K F d0 k
          (plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
            (K := K) (F := F) (d0 := d0)
            (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
            B A c)) :
    PlowDimFixedCoreHyperplaneRestrictionGeometry
      (K := K) (F := F) (d0 := d0) hk B A c where
  Hyperplane := PlowDimRepresentedHyperplaneIndex K F k
  hyperplaneFintype := inferInstance
  restrictedSurface := fun i =>
    plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
      (K := K) (F := F) (d0 := d0)
      (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i)
      B A c
  consistency_le_average :=
    patchedSurfaceConsistency_le_avg_restrictedPlaneOracleSurface
      (K := K) (F := F) (d0 := d0) hk B A c
  restricted_flatGeometry := hRestrictFlat

end

end
end PCP.MRLowDegree
