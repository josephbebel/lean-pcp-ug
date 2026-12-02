import PCP.MRLowDegree.Theorem21.BridgeDegree
import PCP.MRLowDegree.Theorem21.CanonicalConsolidation

/-!
# Canonical-list membership from explaining global polynomials

This file belongs to the proof of Theorem 21 ("MR21") of Moshkovitz–Raz, "Sub-Constant
Error Low Degree Test of Almost Linear Size".  Say that a global polynomial `P` explains a
hyper-view `h` when `manifoldNonzeroBridgeGlobalExplains A P h` holds, i.e. `P` agrees with the
local oracle values of `h` on the Section 8 product sampler.
`PCP.MRLowDegree.Theorem21.BridgeDegree` proves the Section 10 degree-reduction step for such
a polynomial.  This file derives the canonical-list statement: if a globally heavy candidate
explains some hyper-view and its total degree is smaller than the number of nonzero scalars,
it belongs to the canonical degree-`≤ d₀` heavy list of Theorem 21.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller Codes.ReedMuller PCP.MRLowDegree.ReedMuller Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d₀ : ℕ}

/--
A globally heavy candidate that explains some hyper-view belongs to the canonical
degree-`≤ d₀` Theorem 21 heavy list.

The finite-field hypothesis is the nonzero-`t₀` interpolation gap used
by `totalDegree_le_of_bridgeGlobalExplains_of_topDegree_lt_nonzeroScalarCard`.
-/
theorem canonical_mem_of_heavy_of_bridgeGlobalExplains
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (P : MvPolynomial (Fin m) F)
    (h : ManifoldNonzeroHyper K m)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ)
    (hcard : P.totalDegree < (nonzeroScalarFinset F).card)
    (hexplains :
      manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A P h)
    (hheavy : δ ≤ lowDegreeAgreementProb B P) :
    P ∈ manifoldNonzeroBridgeCanonicalCandidates
        (K := K) (F := F) (m := m) (d₀ := d₀) B
        hδ_pos hδ_lt_two hm hδ_bound := by
  have hdeg : P.totalDegree ≤ d₀ :=
    totalDegree_le_of_bridgeGlobalExplains_of_topDegree_lt_nonzeroScalarCard
      (K := K) (F := F) (m := m) (d₀ := d₀)
      A P h hcard hexplains
  exact
    ((mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d₀) B
      hδ_pos hδ_lt_two hm hδ_bound).complete P hdeg hheavy)

/--
Version of `canonical_mem_of_heavy_of_bridgeGlobalExplains` for
`ManifoldNonzeroBridgeCanonicalFrontier`.

Suppose that for every heavy candidate returned by the hyperplane-pair certificate there is
a hyper-view it explains and the nonzero-slice degree gap holds.  Then the
high-degree alternative in `ManifoldNonzeroBridgeCanonicalFrontier` is eliminated.
-/
theorem exists_canonical_candidate_of_frontier_and_bridgeExplainerData
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    {δ δPair : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ)
    (hfrontier :
      ManifoldNonzeroBridgeCanonicalFrontier
        (K := K) (F := F) (m := m) (d₀ := d₀)
        (δPair := δPair)
        B A hδ_pos hδ_lt_two hm hδ_bound)
    (hbridgeData :
      ∀ cert : HyperplanePairListCertificate
          (offDiagonalRelation
            (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
          (manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A)
          δPair,
        ∀ P : MvPolynomial (Fin m) F,
          P ∈ cert.candidates →
            δ ≤ lowDegreeAgreementProb B P →
              ∃ h : ManifoldNonzeroHyper K m,
                P.totalDegree < (nonzeroScalarFinset F).card ∧
                  manifoldNonzeroBridgeGlobalExplains
                    (K := K) (F := F) (m := m) A P h) :
    ∃ cert : HyperplanePairListCertificate
        (offDiagonalRelation
          (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
        (manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A)
        δPair,
      ∃ P : MvPolynomial (Fin m) F,
        P ∈ cert.candidates ∧
          P ∈ manifoldNonzeroBridgeCanonicalCandidates
              (K := K) (F := F) (m := m) (d₀ := d₀) B
              hδ_pos hδ_lt_two hm hδ_bound := by
  rcases hfrontier with ⟨cert, P, hPmem, hheavy, _hhigh⟩
  rcases hbridgeData cert P hPmem hheavy with ⟨h, hcard, hexplains⟩
  exact ⟨cert, P, hPmem,
    canonical_mem_of_heavy_of_bridgeGlobalExplains
      (K := K) (F := F) (m := m) (d₀ := d₀)
      B A P h hδ_pos hδ_lt_two hm hδ_bound hcard hexplains hheavy⟩

end

end
end PCP.MRLowDegree
