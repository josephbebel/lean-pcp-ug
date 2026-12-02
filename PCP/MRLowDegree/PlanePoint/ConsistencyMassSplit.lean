import PCP.MRLowDegree.PlanePoint.BadDirections

/-!
# Splitting the plane-point consistency

The consistency `plowDimLemma9FixedCorePatchedConsistency B A c` is the acceptance probability of
the patched fixed-core plane oracle `deterministicPlanePointOracleOfSpacePointAtCorePatched B A c`.
This file applies the union bound `eventProb_plowDimPlanePointAccepts_le_bad_add_value` to it: the
consistency is at most the probability of a degenerate direction pair plus the probability that
the patched local answer at the base coordinate equals `B` at the base point.  This is the
consistency-mass bound used in the going-up step of the dimension induction of Moshkovitz–Raz,
*Sub-constant error low degree test of almost-linear size*.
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
The consistency of the patched fixed-core plane-point tester is at most the probability of a
degenerate direction pair plus the probability that the patched local answer at the base
coordinate equals `B sample.1`.
-/
theorem plowDimLemma9FixedCorePatchedConsistency_le_badMass_add_baseAgreement
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    plowDimLemma9FixedCorePatchedConsistency (K := K) (F := F) (m := m) (d0 := d0) B A c ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) +
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          MvPolynomial.eval (plowDimPlanePointParam F)
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c sample) = B sample.1) := by
  simpa [plowDimLemma9FixedCorePatchedConsistency] using
    eventProb_plowDimPlanePointAccepts_le_bad_add_value (K := K) (F := F) (m := m) (d0 := d0)
      B (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := m) (d0 := d0) B A c)

end

end
end PCP.MRLowDegree
