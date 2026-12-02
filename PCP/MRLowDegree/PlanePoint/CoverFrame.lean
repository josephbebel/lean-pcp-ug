import PCP.MRLowDegree.SpacePoint.Decoding.Boundary

/-!
# Explained mass on the value event of the plane-point test

The plane-vs-point test accepts when the direction pair is dependent or the local answer at the
base coordinate equals `B sample.1`.  This file bounds the second case alone: the probability
that the local value equals `B sample.1` and the candidate `P` explains the sample is at most the
agreement `lowDegreeAgreementProb B P`.  The value event implies acceptance, so the bound follows
from `eventProb_plowDimPlanePoint_accepts_and_explains_le_lowDegreeAgreementProb`, and the
probability of a dependent direction pair does not appear.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [DecidableEq F] [Fintype Fˣ] in
/--
The probability that the patched local answer at the base coordinate equals `B sample.1` and `P`
explains the sample is at most `lowDegreeAgreementProb B P`.
-/
theorem eventProb_plowDimPlanePoint_value_le_baseAgreement_of_explained
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (P : MvPolynomial (Fin m) F) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        MvPolynomial.eval (plowDimPlanePointParam F)
            (deterministicPlanePointOracleOfSpacePointAtCorePatched
              (K := K) (F := F) (m := m) (d0 := d0) B A c sample) = B sample.1 ∧
          plowDimPlanePointFixedCoreExplains
            (K := K) (F := F) (m := m) (d0 := d0) B A c P sample) ≤
      lowDegreeAgreementProb B P := by
  refine le_trans (eventProb_mono ?_)
    (eventProb_plowDimPlanePoint_accepts_and_explains_le_lowDegreeAgreementProb
      (K := K) (F := F) (m := m) (d0 := d0) B A c P)
  intro sample hsample
  exact ⟨Or.inr hsample.1, hsample.2⟩

end

end
end PCP.MRLowDegree
