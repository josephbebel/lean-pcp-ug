import PCP.ABSSW.Algorithm8.Corrected.QueryTraces

/-!
# Locality of the corrected Algorithm 8 validity test

Agreement on the expanded, deduplicated binary query trace suffices for
agreement of the validity ZERO decision.
-/

namespace PCP.ABSSW

noncomputable section

variable {F : Type*} [Field F]

/-- Every binary position associated to a ZERO query occurs in the expanded trace. -/
theorem algorithm8ValidityTraceLift_subset {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (R : DegreeHadamardQuery t 3) (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t 1)
    {q : ZeroGridQueryCoordinate (F := F) m m1 c t 1}
    (hq : q ∈ zeroGridQueryTrace (zeroGridVanishingEvaluationMap H)
      basis zeta (by omega) a L s) :
    algorithm8ValidityTraceLift basis R q ⊆
      algorithm8CorrectedValidityProofTrace H basis zeta R a L s := by
  let : DecidableEq (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    Classical.decEq _
  intro position hp
  simp only [algorithm8CorrectedValidityProofTrace, Finset.mem_biUnion]
  exact ⟨q, hq, hp⟩

/-- Agreement on a lifted coordinate determines the value of that ZERO query. -/
theorem algorithm8ValidityQuery_eq_of_proof_eqOn_lift
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (proof₁ proof₂ : Algorithm8CorrectedProof (F := F) m m1 c t)
    (R : DegreeHadamardQuery t 3) (q : ZeroGridQueryCoordinate (F := F) m m1 c t 1)
    (hagree : Set.EqOn proof₁ proof₂ (algorithm8ValidityTraceLift basis R q)) :
    match q with
    | Sum.inl q =>
        algorithm8ValidityReceivedOracle basis (algorithm8CorrectedReceivedChiOfProof proof₁) R
          q.1 q.2 =
        algorithm8ValidityReceivedOracle basis (algorithm8CorrectedReceivedChiOfProof proof₂) R
          q.1 q.2
    | Sum.inr (Sum.inl q) =>
        algorithm8CorrectedValCertificateOfProof proof₁ q.1 q.2 =
          algorithm8CorrectedValCertificateOfProof proof₂ q.1 q.2
    | Sum.inr (Sum.inr q) =>
        algorithm8CorrectedValCertificateLinesOfProof proof₁ q.1 q.2.1 q.2.2 =
          algorithm8CorrectedValCertificateLinesOfProof proof₂ q.1 q.2.1 q.2.2 := by
  change ∀ p ∈ algorithm8ValidityTraceLift basis R q, proof₁ p = proof₂ p at hagree
  rcases q with q | q | q
  · simp only [algorithm8ValidityTraceLift, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq] at hagree
    exact congrArg₂ (· - ·) hagree.1 hagree.2
  · simpa only [algorithm8ValidityTraceLift, Finset.mem_singleton, forall_eq,
      algorithm8CorrectedValCertificateOfProof] using hagree
  · simpa only [algorithm8ValidityTraceLift, Finset.mem_singleton, forall_eq,
      algorithm8CorrectedValCertificateLinesOfProof] using hagree

/-- Agreement on the deduplicated Line-4 trace preserves the first ZERO decision. -/
theorem algorithm8CorrectedValidityZeroReject_eq_of_proof_eqOn
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (proof₁ proof₂ : Algorithm8CorrectedProof (F := F) m m1 c t)
    (R : DegreeHadamardQuery t 3)
    (a : Fin m → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) (m + m) m1 c t 1)
    (hagree : Set.EqOn proof₁ proof₂ (algorithm8CorrectedValidityProofTrace H basis zeta R a L s)) :
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
      (algorithm8ValidityReceivedOracle basis (algorithm8CorrectedReceivedChiOfProof proof₁) R)
      (algorithm8CorrectedValCertificateOfProof proof₁)
      (algorithm8CorrectedValCertificateLinesOfProof proof₁) a L s ↔
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
      (algorithm8ValidityReceivedOracle basis (algorithm8CorrectedReceivedChiOfProof proof₂) R)
      (algorithm8CorrectedValCertificateOfProof proof₂)
      (algorithm8CorrectedValCertificateLinesOfProof proof₂) a L s := by
  have hqAgree (q : ZeroGridQueryCoordinate (F := F) m m1 c t 1)
      (hq : q ∈ zeroGridQueryTrace (zeroGridVanishingEvaluationMap H)
        basis zeta (by omega) a L s) :
      Set.EqOn proof₁ proof₂ (algorithm8ValidityTraceLift basis R q) := by
    have hsubset : algorithm8ValidityTraceLift basis R q ⊆
        algorithm8CorrectedValidityProofTrace H basis zeta R a L s :=
      algorithm8ValidityTraceLift_subset (m := m) (m1 := m1) (c := c) (t := t)
        H basis zeta R a L s (q := q) hq
    exact Set.EqOn.mono (Finset.coe_subset.mpr hsubset) hagree
  exact zeroGridReject_eq_of_eqOn (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
    (algorithm8ValidityReceivedOracle basis (algorithm8CorrectedReceivedChiOfProof proof₁) R)
    (algorithm8ValidityReceivedOracle basis (algorithm8CorrectedReceivedChiOfProof proof₂) R)
    (algorithm8CorrectedValCertificateOfProof proof₁)
    (algorithm8CorrectedValCertificateOfProof proof₂)
    (algorithm8CorrectedValCertificateLinesOfProof proof₁)
    (algorithm8CorrectedValCertificateLinesOfProof proof₂) a L s
    (fun q hq => by
      have h := algorithm8ValidityQuery_eq_of_proof_eqOn_lift basis proof₁ proof₂ R q (hqAgree q hq)
      rcases q with q | q | q <;> exact h)

end

end PCP.ABSSW
