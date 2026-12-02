import PCP.ABSSW.Algorithm8.Corrected.QueryTraces

/-! # Locality of the corrected Algorithm 8 properness test -/

namespace PCP.ABSSW

variable {F : Type*} [Field F]

/-- All proof positions associated to a properness ZERO query occur in the expanded trace. -/
theorem algorithm8PropernessTraceLift_subset {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (R : DegreeHadamardQuery t 3) (a : Fin (m + m) → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1)
    {q : ZeroGridQueryCoordinate (F := F) (m + m) m1 c t 1}
    (hq : q ∈ zeroGridQueryTrace (zeroGridVanishingEvaluationMap H)
      basis zeta (by omega) a L s) :
    algorithm8PropernessTraceLift basis edgeIndicator R q ⊆
      algorithm8CorrectedPropernessProofTrace H basis zeta edgeIndicator R a L s := by
  let : DecidableEq (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    Classical.decEq _
  intro position hp
  simp only [algorithm8CorrectedPropernessProofTrace, Finset.mem_biUnion]
  exact ⟨q, hq, hp⟩

/-- Agreement on the lifted proof positions determines the value of a properness ZERO query. -/
theorem algorithm8PropernessQuery_eq_of_proof_eqOn_lift
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (proof₁ proof₂ : Algorithm8CorrectedProof (F := F) m m1 c t)
    (R : DegreeHadamardQuery t 3) (q : ZeroGridQueryCoordinate (F := F) (m + m) m1 c t 1)
    (hagree : Set.EqOn proof₁ proof₂ (algorithm8PropernessTraceLift basis edgeIndicator R q)) :
    match q with
    | Sum.inl q =>
        algorithm8PropernessReceivedOracle basis edgeIndicator
            (algorithm8CorrectedColorDifferenceOfProof proof₁) R q.1 q.2 =
          algorithm8PropernessReceivedOracle basis edgeIndicator
            (algorithm8CorrectedColorDifferenceOfProof proof₂) R q.1 q.2
    | Sum.inr (Sum.inl q) =>
        algorithm8CorrectedPropernessCertificateOfProof proof₁ q.1 q.2 =
          algorithm8CorrectedPropernessCertificateOfProof proof₂ q.1 q.2
    | Sum.inr (Sum.inr q) =>
        algorithm8CorrectedPropernessCertificateLinesOfProof proof₁ q.1 q.2.1 q.2.2 =
          algorithm8CorrectedPropernessCertificateLinesOfProof proof₂ q.1 q.2.1 q.2.2 := by
  change ∀ p ∈ algorithm8PropernessTraceLift basis edgeIndicator R q, proof₁ p = proof₂ p at hagree
  rcases q with q | q | q
  · simp only [algorithm8PropernessTraceLift, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq] at hagree
    exact congrArg₂ (· - ·) hagree.1 hagree.2
  · simpa only [algorithm8PropernessTraceLift, Finset.mem_singleton, forall_eq,
      algorithm8CorrectedPropernessCertificateOfProof] using hagree
  · simpa only [algorithm8PropernessTraceLift, Finset.mem_singleton, forall_eq,
      algorithm8CorrectedPropernessCertificateLinesOfProof] using hagree

/-- Agreement on the deduplicated Line-5 trace preserves the second ZERO decision. -/
theorem algorithm8CorrectedPropernessZeroReject_eq_of_proof_eqOn
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (proof₁ proof₂ : Algorithm8CorrectedProof (F := F) m m1 c t)
    (R : DegreeHadamardQuery t 3) (a : Fin (m + m) → F) (L : HomogeneousHadamardQuery t)
    (s : WeightedNewLCTestSample (F := F) ((m + m) + (m + m)) m1 c t 1)
    (hagree : Set.EqOn proof₁ proof₂
      (algorithm8CorrectedPropernessProofTrace H basis zeta edgeIndicator R a L s)) :
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
      (algorithm8PropernessReceivedOracle basis edgeIndicator
        (algorithm8CorrectedColorDifferenceOfProof proof₁) R)
      (algorithm8CorrectedPropernessCertificateOfProof proof₁)
      (algorithm8CorrectedPropernessCertificateLinesOfProof proof₁) a L s ↔
    zeroGridReject (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
      (algorithm8PropernessReceivedOracle basis edgeIndicator
        (algorithm8CorrectedColorDifferenceOfProof proof₂) R)
      (algorithm8CorrectedPropernessCertificateOfProof proof₂)
      (algorithm8CorrectedPropernessCertificateLinesOfProof proof₂) a L s := by
  have hqAgree (q : ZeroGridQueryCoordinate (F := F) (m + m) m1 c t 1)
      (hq : q ∈ zeroGridQueryTrace (zeroGridVanishingEvaluationMap H)
        basis zeta (by omega) a L s) :
      Set.EqOn proof₁ proof₂ (algorithm8PropernessTraceLift basis edgeIndicator R q) := by
    have hsubset : algorithm8PropernessTraceLift basis edgeIndicator R q ⊆
        algorithm8CorrectedPropernessProofTrace H basis zeta edgeIndicator R a L s :=
      algorithm8PropernessTraceLift_subset (m := m) (m1 := m1) (c := c) (t := t)
        H basis zeta edgeIndicator R a L s (q := q) hq
    exact Set.EqOn.mono (Finset.coe_subset.mpr hsubset) hagree
  exact zeroGridReject_eq_of_eqOn (zeroGridVanishingEvaluationMap H) basis zeta (by omega)
    (algorithm8PropernessReceivedOracle basis edgeIndicator
      (algorithm8CorrectedColorDifferenceOfProof proof₁) R)
    (algorithm8PropernessReceivedOracle basis edgeIndicator
      (algorithm8CorrectedColorDifferenceOfProof proof₂) R)
    (algorithm8CorrectedPropernessCertificateOfProof proof₁)
    (algorithm8CorrectedPropernessCertificateOfProof proof₂)
    (algorithm8CorrectedPropernessCertificateLinesOfProof proof₁)
    (algorithm8CorrectedPropernessCertificateLinesOfProof proof₂) a L s
    (fun q hq => by
      have h := algorithm8PropernessQuery_eq_of_proof_eqOn_lift
        basis edgeIndicator proof₁ proof₂ R q (hqAgree q hq)
      rcases q with q | q | q <;> exact h)

end PCP.ABSSW
