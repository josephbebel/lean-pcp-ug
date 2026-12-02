import PCP.MRLowDegree.SpacePoint.Decoding.Boundary
import PCP.Composition.Soundness

/-!
# Plane-vs-point acceptance as an average over base points

The acceptance probability `plowDimLemma9FixedCorePatchedConsistency` of the plane-vs-point
test run on the patched plane oracle `deterministicPlanePointOracleOfSpacePointAtCorePatched`
(built from a space-point oracle at a fixed core) is an average over the base point
`x : ManifoldAmbient F m` of the conditional acceptance probability over the direction pair
`dirs : ManifoldDirection K m × ManifoldDirection K m`.

This is the law of total probability for the sample space

  `PlowDimPlanePointSample K F m =
    ManifoldAmbient F m × (ManifoldDirection K m × ManifoldDirection K m)`

with the base point as the outer coordinate; it follows from the finite Fubini identity
`Probability.eventProb_prod_eq_avg_right`.
-/

namespace PCP.MRLowDegree
section

open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The acceptance probability of the plane-vs-point test on the patched fixed-core plane oracle
equals the average over base points `x` of the conditional acceptance probability over the
direction pair.
-/
theorem plowDimLemma9FixedCorePatchedConsistency_eq_avg_base_fiber
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    plowDimLemma9FixedCorePatchedConsistency
        (K := K) (F := F) (m := m) (d0 := d0) B A c =
      Probability.avg (fun x : ManifoldAmbient F m =>
        eventProb (fun dirs : ManifoldDirection K m × ManifoldDirection K m =>
          plowDimPlanePointAccepts (K := K) (F := F) (m := m) B
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c) (x, dirs))) := by
  unfold plowDimLemma9FixedCorePatchedConsistency
  exact eventProb_prod_eq_avg_right _

end

end
end PCP.MRLowDegree
