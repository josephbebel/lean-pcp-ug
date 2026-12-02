import PCP.MRLowDegree.SpacePoint.Decoding.Boundary

/-!
# The two cases of plane-point acceptance

The plane-vs-point test accepts a sample exactly when its direction pair is dependent
(`manifoldDirectionPairBad`) or the local answer at the base coordinate equals `B` at the base
point.  This file states that equivalence, `plowDimPlanePointAccepts_iff_bad_or_value`, which
holds by definition.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [Algebra K F] [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
The plane-point test accepts a sample if and only if its direction pair is dependent or
`eval (plowDimPlanePointParam F) (A sample) = B sample.1`.
-/
theorem plowDimPlanePointAccepts_iff_bad_or_value
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (sample : PlowDimPlanePointSample K F m) :
    plowDimPlanePointAccepts (K := K) (F := F) (m := m) B A sample ↔
      (manifoldDirectionPairBad (K := K) (F := F) (m := m) sample ∨
        MvPolynomial.eval (plowDimPlanePointParam F) (A sample) = B sample.1) :=
  Iff.rfl

end

end
end PCP.MRLowDegree
