import PCP.MRLowDegree.Section8.GoingUp.OffDiagonalSuccessDensity

/-!
# Canonical-list form of the off-diagonal theorem for Theorem 21

Part of the proof of Theorem 21 ("MR21") of Moshkovitz–Raz, "Sub-Constant Error Low Degree
Test of Almost Linear Size".  This file specializes the polynomial-bad event in the nonzero
off-diagonal spotting theorem to the event it is meant to cover: two successful sampled views
whose hyperplane pair is an off-diagonal nonedge.  The resulting theorem restates the
success-density conclusion in terms of the canonical Theorem 21 heavy list.
-/

namespace PCP.MRLowDegree
section
open DHK

open PCP.Graph PCP.MRLowDegree.ReedMuller Probability Codes.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d₀ : ℕ}

/--
The polynomial-bad event for the nonzero off-diagonal argument: both sampled local views
accept, but their hyperplane pair is not an off-diagonal consistency edge.
-/
def manifoldNonzeroBridgeSuccessfulNonedgeBadPoly
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (sample : ManifoldNonzeroBridgePairSample K F m) : Prop :=
  twoHyperplaneSuccessEvent
      (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A) sample ∧
    ¬ offDiagonalRelation
      (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A)
      sample.2.1 sample.2.2

/--
Canonical-list form of the nonzero off-diagonal spotting theorem for Theorem 21.

Under the bad-geometry and spotting hypotheses, there is a hyperplane-pair certificate and a
`δ`-heavy global polynomial `P` among its candidates that is either in the canonical
Theorem 21 heavy list or has `d₀ < P.totalDegree`.  Once degree consolidation shows that `P`
has degree `≤ d₀`, canonical list membership follows by completeness of
`mrTheorem21CanonicalNonzeroHeavyList`.
-/
theorem exists_heavy_or_highDegree_globalPolynomial_of_nonzeroBridge_offDiagonal_spotting_canonical
    [Fintype F] [Fintype K] [DecidableEq F] [DecidableEq K] [Fintype Fˣ]
    [DecidableEq (MvPolynomial (Fin m) F)]
    (B : ManifoldAmbient F m → F)
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    {spotDim spotDeg : ℕ}
    (BadAT :
      ManifoldNonzeroHyper K m → ManifoldNonzeroHyper K m →
        ManifoldNonzeroHyper K m → Prop)
    (spotPoint :
      ManifoldNonzeroHyper K m → ManifoldNonzeroHyper K m →
        ManifoldNonzeroHyper K m → Fin spotDim → F)
    (discrepancy :
      ManifoldNonzeroHyper K m → ManifoldNonzeroHyper K m →
        MvPolynomial (Fin spotDim) F)
    {βAT α δPair ε γ βGeom ζPoly δ : ℝ}
    (hδ_pos : 0 < δ)
    (hδ_lt_two : δ < 2)
    (hm : 0 < m)
    (hδ_bound : mrTheorem21DeltaLowerBound K F m d₀ ≤ δ)
    (hcoverAT :
      ∀ u v w : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          commonNeighborEvent
              (offDiagonalRelation
                (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
              u v w →
            BadAT u v w ∨
              MvPolynomial.eval (spotPoint u v w) (discrepancy u v) = 0)
    (hBadAT :
      ∀ u v : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          (vertexEventCard (BadAT u v) : ℝ) ≤
            βAT * (Fintype.card (ManifoldNonzeroHyper K m) : ℝ))
    (hpoint :
      ∀ u v : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          PointMarginalDomination (spotPoint u v))
    (hdisc_ne :
      ∀ u v : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          discrepancy u v ≠ 0)
    (hdisc_deg :
      ∀ u v : ManifoldNonzeroHyper K m, u ≠ v →
        ¬ manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A u v →
          (discrepancy u v).totalDegree ≤ spotDeg)
    (hα_nonneg : 0 ≤ α)
    (hAT_budget :
      βAT + (spotDeg : ℝ) / (Fintype.card F : ℝ) ≤ α ^ (2 : ℕ))
    (hδPair_pos : 0 < δPair)
    (hδPair : 8 * α ≤ δPair)
    (hcliqueCandidate :
      ∀ (Efinal : ManifoldNonzeroHyper K m → ManifoldNonzeroHyper K m → Prop)
        (_hdesc :
          ConcreteGraphDeletionDescendant α
            (offDiagonalRelation
              (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
            Efinal)
        (_hpart :
          ComponentGraphPartitionResult
            (offDiagonalRelation
              (manifoldNonzeroBridgeConsistent (K := K) (F := F) (m := m) A))
            Efinal α)
        (i : Finset (ManifoldNonzeroHyper K m)),
          i ∈ largePartFinset (graphComponentPart Efinal) (δPair / 4) →
          (∀ u v : ManifoldNonzeroHyper K m,
            graphComponentPart Efinal u = i →
              graphComponentPart Efinal v = i → v ≠ u →
                graphAdj
                  (offDiagonalRelation
                    (manifoldNonzeroBridgeConsistent
                      (K := K) (F := F) (m := m) A))
                  u v) →
            ∃ P : MvPolynomial (Fin m) F, ∀ v : ManifoldNonzeroHyper K m,
              graphComponentPart Efinal v = i →
                manifoldNonzeroBridgeGlobalExplains
                  (K := K) (F := F) (m := m) A P v)
    (BadGeom : ManifoldNonzeroBridgePairSample K F m → Prop)
    (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / (Fintype.card F : ℝ) - δ)
    (hγ_nonneg : 0 ≤ γ)
    (hγ :
      γ ≤ eventProb (oneHyperplaneSuccessEvent
        (manifoldNonzeroBridgeSuccess (K := K) (F := F) (m := m) B A)))
    (hBadGeom : eventProb BadGeom ≤ βGeom)
    (hBadPoly :
      eventProb
        (manifoldNonzeroBridgeSuccessfulNonedgeBadPoly
          (K := K) (F := F) (m := m) (d₀ := d₀) B A) ≤ ζPoly)
    (hBudget :
      (4 / δPair) * (2 * δ / ε ^ (2 : ℕ)) <
        γ ^ (2 : ℕ) - ((δPair + βGeom) + ζPoly)) :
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
              d₀ < P.totalDegree) := by
  rcases
      exists_heavy_globalPolynomial_of_nonzeroBridge_offDiagonal_spotting_card_baseLine_mrTheorem21Budget
        (K := K) (F := F) (m := m) (d₀ := d₀)
        B A BadAT spotPoint discrepancy hm hδ_bound
        hcoverAT hBadAT hpoint hdisc_ne hdisc_deg hα_nonneg hAT_budget
        hδPair_pos hδPair hcliqueCandidate
        BadGeom
        (manifoldNonzeroBridgeSuccessfulNonedgeBadPoly
          (K := K) (F := F) (m := m) (d₀ := d₀) B A)
        hε_pos hε_le hγ_nonneg hγ
        (by
          intro sample hsuccess hnonedge
          exact ⟨hsuccess, hnonedge⟩)
        hBadGeom hBadPoly hBudget with
    ⟨cert, P, hPmem, hPheavy⟩
  refine ⟨cert, P, hPmem, ?_, ?_⟩
  · simpa [manifoldNonzeroBridgeGlobalDensity] using hPheavy
  · intro hnot
    exact Nat.lt_of_not_ge (fun hdeg =>
      hnot
        ((mrTheorem21CanonicalNonzeroHeavyList
          (K := K) (F := F) (m := m) (d0 := d₀) B
          hδ_pos hδ_lt_two hm hδ_bound).complete P hdeg (by
            simpa [manifoldNonzeroBridgeGlobalDensity] using hPheavy)))

end

end
end PCP.MRLowDegree
