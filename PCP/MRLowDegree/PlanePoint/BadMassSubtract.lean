import PCP.MRLowDegree.PlanePoint.ConsistencyMassSplit
import PCP.MRLowDegree.PlanePoint.BadDirectionProbability

/-!
# Consistency minus the degenerate-direction allowance

The consistency of the patched fixed-core plane-point tester is at most the probability of a
degenerate direction pair plus the probability of local agreement at the base point
(`plowDimLemma9FixedCorePatchedConsistency_le_badMass_add_baseAgreement`), and the former is at
most `2/|K|^(m-1)` for `m > 0` (`eventProb_manifoldDirectionPairBad_le_two_div_pred`).  This file
combines the two:

  `consistency - 2/|K|^(m-1) ≤ Pr[local agreement at the base point]`.

This is the form of the consistency-mass hypothesis used in the going-up step of the dimension
induction of Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*.
-/

namespace PCP.MRLowDegree
section

open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

/--
For `m > 0`, the consistency of the patched fixed-core plane-point tester minus `2/|K|^(m-1)` is at
most the probability that the patched local answer at the base coordinate equals `B` at the base
point.
-/
theorem plowDimLemma9FixedCorePatchedConsistency_sub_two_div_pred_le_baseAgreement
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K] [Fintype Fˣ]
    {m d0 : ℕ} (hm : 0 < m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    plowDimLemma9FixedCorePatchedConsistency (K := K) (F := F) (m := m) (d0 := d0) B A c
        - 2 / (Fintype.card K : ℝ) ^ (m - 1) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
        MvPolynomial.eval (plowDimPlanePointParam F)
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample) = B sample.1) := by
  have h1 := plowDimLemma9FixedCorePatchedConsistency_le_badMass_add_baseAgreement
    (K := K) (F := F) (m := m) (d0 := d0) B A c
  have h2 := eventProb_manifoldDirectionPairBad_le_two_div_pred
    (K := K) (F := F) (m := m) hm
  linarith [h1, h2]

end

end
end PCP.MRLowDegree
