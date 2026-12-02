import PCP.MRLowDegree.Theorem21.CanonicalBoundary
import PCP.MRLowDegree.Degree.ManifoldOracleConsolidation

/-!
# Canonical Theorem 21 membership from degree consolidation

`PCP.MRLowDegree.Theorem21.CanonicalBoundary` reduces the nonzero off-diagonal argument for
Theorem 21 ("MR21") to a polynomial that is either already in the canonical heavy list or
has degree above `d₀` (`ManifoldNonzeroBridgeCanonicalFrontier`).  This file proves the next
Section 10 step of Moshkovitz–Raz, "Sub-Constant Error Low Degree Test of Almost Linear Size":
enough agreement between that polynomial's manifold restrictions and the bounded-degree local
oracle forces its global degree down to `≤ d₀`, hence puts it in the canonical list.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Codes.ReedMuller Probability

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d₀ : ℕ}

/--
The conclusion of the off-diagonal argument for Theorem 21: there are a hyperplane-pair list
certificate and a candidate `P` in it that is globally `δ`-heavy and, if it is not in the
canonical degree-`≤ d₀` heavy list, has `d₀ < P.totalDegree`.
-/
def ManifoldNonzeroBridgeCanonicalFrontier
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    {δ δPair : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ) : Prop :=
  ∃ cert : HyperplanePairListCertificate
      (offDiagonalRelation
        (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
      (manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A)
      δPair,
    ∃ P : MvPolynomial (Fin m) F,
      P ∈ cert.candidates ∧
        δ ≤ lowDegreeAgreementProb B P ∧
          (P ∉ manifoldNonzeroBridgeCanonicalCandidates
              (K := K) (F := F) (m := m) (d₀ := d₀) B
              hδ_pos hδ_lt_two hm hδ_bound →
            d₀ < P.totalDegree)

/--
Single-candidate Section 10 degree consolidation for the manifold oracle.

If a globally `δ`-heavy polynomial has bounded ambient degree `≤ D` and its
trivariate manifold restrictions agree with the local degree-`≤ d₀` oracle on
more than the Schwartz–Zippel `D / |F|` threshold of sampled views, then it is
a member of the canonical Theorem 21 degree-`≤ d₀` heavy list.
-/
theorem canonical_mem_of_heavy_of_manifoldRestrictionAgreement_gt
    [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (P : MvPolynomial (Fin m) F)
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ)
    {D : ℕ}
    (hdegree_bound : P.totalDegree ≤ D)
    (hagreement_gt :
      (D : ℝ) / (Fintype.card F : ℝ) <
        eventProb (fun view : ManifoldLDTView K F m =>
          manifoldRestrictionPolynomial (F := F)
              view.1 view.2.1 view.2.2 P = A view))
    (hheavy : δ ≤ lowDegreeAgreementProb B P) :
    P ∈ manifoldNonzeroBridgeCanonicalCandidates
        (K := K) (F := F) (m := m) (d₀ := d₀) B
        hδ_pos hδ_lt_two hm hδ_bound := by
  let poly : Unit → MvPolynomial (Fin m) F := fun _ => P
  let localPoly : Unit → ManifoldLDTView K F m → MvPolynomial (Fin 3) F :=
    fun _ view => A view
  let Agrees : Unit → ManifoldLDTView K F m → Prop :=
    fun _ view =>
      manifoldRestrictionPolynomial (F := F) view.1 view.2.1 view.2.2 P = A view
  have hdeg : P.totalDegree ≤ d₀ := by
    simpa [poly] using
      totalDegree_le_of_manifoldViewAgreement_gt_manifoldLocalPolynomial_bound
        (K := K) (F := F) (Candidate := Unit) (m := m) (d := d₀) (D := D)
        poly localPoly Agrees () hdegree_bound
        (by
          intro view
          exact A.degree_le view)
        (by
          intro view hagree
          exact hagree)
        (by
          simpa [Agrees] using hagreement_gt)
  exact
    ((mrTheorem21CanonicalNonzeroHeavyList
      (K := K) (F := F) (m := m) (d0 := d₀) B
      hδ_pos hδ_lt_two hm hδ_bound).complete P hdeg hheavy)

/--
`ManifoldNonzeroBridgeCanonicalFrontier` plus per-candidate manifold degree consolidation
yields a candidate in the canonical heavy list.

For each heavy candidate it is enough to give a degree bound `D` and a sampled
manifold-restriction agreement lower bound above `D / |F|`.
-/
theorem exists_canonical_candidate_of_frontier_and_manifoldDegreeConsolidation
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
    (hdegreeData :
      ∀ cert : HyperplanePairListCertificate
          (offDiagonalRelation
            (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
          (manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A)
          δPair,
        ∀ P : MvPolynomial (Fin m) F,
          P ∈ cert.candidates →
            δ ≤ lowDegreeAgreementProb B P →
              ∃ D : ℕ,
                P.totalDegree ≤ D ∧
                  (D : ℝ) / (Fintype.card F : ℝ) <
                    eventProb (fun view : ManifoldLDTView K F m =>
                      manifoldRestrictionPolynomial (F := F)
                          view.1 view.2.1 view.2.2 P = A view)) :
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
  rcases hdegreeData cert P hPmem hheavy with
    ⟨D, hdegree_bound, hagreement_gt⟩
  exact ⟨cert, P, hPmem,
    canonical_mem_of_heavy_of_manifoldRestrictionAgreement_gt
      (K := K) (F := F) (m := m) (d₀ := d₀)
      B A P hδ_pos hδ_lt_two hm hδ_bound
      hdegree_bound hagreement_gt hheavy⟩

end

end
end PCP.MRLowDegree
