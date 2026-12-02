import PCP.MRLowDegree.SpacePoint.Randomization.Choice

/-!
# Figure-8 representation randomization

This file states the Appendix-B randomization step of Moshkovitz–Raz, "Two Query PCP with
Sub-Constant Error", in the form used by the Theorem 21 argument: a representation-dependent
local manifold oracle is compared with a single deterministic subspace-indexed oracle.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

omit [DecidableEq F] in
/--
Appendix-B representation randomization for the Figure 8 test of Moshkovitz–Raz.

For every representation-dependent local manifold oracle `A` there is a deterministic
subspace-indexed oracle `A0` whose nonzero outside-list accepting probability is at least that
of `A` minus `1 / |F|`.  The paper samples `A0` from the conditional distribution of
representations of each subspace; averaging and then choosing a good deterministic oracle
gives this existential comparison
(`exists_deterministicSpacePointOracle_of_sampled_chartChoice_counting`).
-/
theorem exists_deterministicSpacePointOracle_of_figure8RepresentationRandomization
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d0)
    (candidates : Finset (MvPolynomial (Fin m) F)) :
    ∃ A0 : DeterministicSpacePointOracle K F m d0,
      manifoldNonzeroOutsideListAcceptProb (K := K) (F := F) (m := m)
          B A candidates ≤
        deterministicSpacePointNonzeroOutsideListAcceptProb
          (K := K) (F := F) (m := m) B A0 candidates +
          1 / (Fintype.card F : ℝ) := by
  exact
    exists_deterministicSpacePointOracle_of_sampled_chartChoice_counting
      (K := K) (F := F) (m := m) (d0 := d0) B A candidates

end

end
end PCP.MRLowDegree
