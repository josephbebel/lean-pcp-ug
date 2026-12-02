import PCP.MRLowDegree.SpacePoint.Decoding.Boundary

/-!
# Plane-vs-point value acceptance on independent samples

On a plane-vs-point sample whose underlying space-point triple is independent
(`¬ spacePointDependent ...`), acceptance of the value check
`eval (plowDimPlanePointParam F) (patched A c sample) = B sample.1`
implies that the space-point oracle `A`, at the queried point of its subspace, agrees with the
point oracle `B` at `sample.1`.

The argument is the independent case of
`plowDimPlanePointAccepts_corePatched_imp_deterministicSpacePointNonzeroAccepts`: on independent
samples the patched oracle equals `deterministicPlanePointOracleOfSpacePointAtCore`, whose value
at the base point is `A.value (subspace) (query)` by
`deterministicPlanePointOracleOfSpacePointAtCore_eval_base`.
-/

namespace PCP.MRLowDegree
section

open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

set_option maxHeartbeats 800000 in
omit [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ] in
/--
On an independent sample, if the patched plane oracle passes the value check
`eval (plowDimPlanePointParam F) (patched A c sample) = B sample.1`, then the space-point
oracle value `A.value` at the queried point of the sample's subspace equals `B sample.1`.
-/
theorem eventProb_plowDimPlanePoint_value_imp_baseOracleAgreement
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F m)
    (hdep : ¬ spacePointDependent (K := K) (F := F)
      (planePointBasePointFromQuery (K := K) (F := F) sample.1 c sample.2.1 sample.2.2)
      sample.2.1 sample.2.2)
    (hvalue : MvPolynomial.eval (plowDimPlanePointParam F)
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c sample) = B sample.1) :
    A.value (spacePointSubspaceOfSample (K := K) (F := F) (m := m)
        (manifoldNonzeroToFull (K := K) (F := F) (m := m)
          (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample)))
        ⟨manifoldQuery (K := K) (F := F)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m)
              (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample)),
          manifoldQuery_mem_spacePointSpan (K := K) (F := F) (m := m)
            (manifoldNonzeroToFull (K := K) (F := F) (m := m)
              (planePointCoreToNonzeroSample (K := K) (F := F) (m := m) c sample))⟩ = B sample.1 := by
  classical
  rw [show
        deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c sample =
          deterministicPlanePointOracleOfSpacePointAtCore
            (K := K) (F := F) (m := m) (d0 := d0) A c sample by
        simp [deterministicPlanePointOracleOfSpacePointAtCorePatched, hdep]] at hvalue
  rw [deterministicPlanePointOracleOfSpacePointAtCore_eval_base] at hvalue
  exact hvalue

end

end
end PCP.MRLowDegree
