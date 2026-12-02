import PCP.MRLowDegree.SpacePoint.Decoding.Boundary
import PCP.Composition.PaperSoundness

/-!
# Plane-point acceptance: union bound over degenerate directions

The plane-vs-point tester accepts a sample exactly when the sampled direction pair is dependent
(such samples are accepted automatically) or the local bivariate answer at the base coordinate
equals `B` at the base point.  This file records the union bound: the acceptance probability is
at most the probability of a dependent direction pair plus the probability of local agreement
`eval (plowDimPlanePointParam F) (A sample) = B sample.1`.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability PCP.MRLowDegree.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Algebra K F] [DecidableEq F] [Fintype Fˣ] in
/--
The acceptance probability of the plane-point test is at most the probability of a dependent
direction pair (`manifoldDirectionPairBad`) plus the probability that
`eval (plowDimPlanePointParam F) (A sample) = B sample.1`.
-/
theorem eventProb_plowDimPlanePointAccepts_le_bad_add_value
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        plowDimPlanePointAccepts (K := K) (F := F) (m := m) B A sample) ≤
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) +
      eventProb (fun sample : PlowDimPlanePointSample K F m =>
          MvPolynomial.eval (plowDimPlanePointParam F) (A sample) = B sample.1) := by
  exact eventProb_or_le
    (fun sample : PlowDimPlanePointSample K F m =>
      manifoldDirectionPairBad (K := K) (F := F) (m := m) sample)
    (fun sample : PlowDimPlanePointSample K F m =>
      MvPolynomial.eval (plowDimPlanePointParam F) (A sample) = B sample.1)

end

end
end PCP.MRLowDegree
