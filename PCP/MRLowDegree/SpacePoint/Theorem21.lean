import PCP.MRLowDegree.SpacePoint.Subspace
import PCP.MRLowDegree.Theorem21.Surface

/-!
# Deterministic SpacePoint Theorem 21 definitions

The outside-list accepting probability of the deterministic subspace-indexed SpacePoint oracle
on the nonzero sampler, its error constant (half of `mrTheorem21ErrorConstant`), and the
comparison with the representation-dependent tester, as used in the Section 9 argument of
Moshkovitz–Raz, "Sub-Constant Error Low Degree Test of Almost Linear Size".
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

/--
The error constant of the deterministic SpacePoint theorem: half of the Theorem 21 constant
`mrTheorem21ErrorConstant`.  The other half absorbs the representation-randomization
loss when deriving the representation-dependent Figure-8 theorem.
-/
def mrTheorem21DeterministicErrorConstant : ℝ :=
  mrTheorem21ErrorConstant / 2

/-- Outside-list accepting probability for the deterministic nonzero SpacePoint sampler. -/
def deterministicSpacePointNonzeroOutsideListAcceptProb
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) : ℝ :=
  eventProb (fun R : ManifoldLDTNonzeroSample K F m =>
    deterministicSpacePointNonzeroAccepts (K := K) (F := F) (m := m) B A R ∧
      outsideLowDegreeList
        (manifoldNonzeroQuery (K := K) (F := F) (m := m)) B candidates R)

omit [DecidableEq F] in
/--
The outside-list accepting probability of the representation-dependent oracle obtained from a
deterministic subspace oracle is at most that of the deterministic oracle: on independent
samples the two tests agree, and on dependent samples the SpacePoint test accepts
automatically.
-/
theorem manifoldNonzeroOutsideListAcceptProb_le_deterministicSpacePointNonzero
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
        B A.toLowDegreeManifoldLDTOracle candidates ≤
      deterministicSpacePointNonzeroOutsideListAcceptProb
        (K := K) (F := F) (m := m) B A candidates := by
  apply eventProb_mono
  intro R hR
  exact
    ⟨DeterministicSpacePointOracle.manifoldNonzeroLDTAccepts_toLowDegreeManifoldLDTOracle_imp
        (K := K) (F := F) (m := m) B A R hR.1, hR.2⟩

end

end
end PCP.MRLowDegree
