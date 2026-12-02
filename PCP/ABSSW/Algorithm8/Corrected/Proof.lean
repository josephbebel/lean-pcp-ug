import PCP.ABSSW.Algorithm8.Corrected.Verifier

/-!
# Binary proofs for the corrected Algorithm 8

The corrected Algorithm 8 (Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *A simple
algebraic proof of the PCP theorem*, ECCC TR26-134) reads eight tables. This file makes the
disjoint union of their index sets the index set `Algorithm8CorrectedProofIndex` of a proof, so
that a proof is a bit string `Algorithm8CorrectedProof`; it counts the proof length
(`card_algorithm8CorrectedProofIndex`), converts between proofs and the oracle record
`Algorithm8CorrectedOracleData`, and defines the verifier's rejection predicate on proofs.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- Coordinates of the received degree-three colouring table. -/
abbrev Algorithm8CorrectedChiProofIndex (m t : ℕ) : Type _ :=
  (Fin m → F) × DegreeHadamardQuery t 3

/-- Coordinates of the line table for the colouring table: a pair of points `(u, v)` in `F^m`, a
point of `F^(c × m1)` and a degree-three query. -/
abbrev Algorithm8CorrectedChiLinesProofIndex (m m1 c t : ℕ) : Type _ :=
  ((Fin m → F) × (Fin m → F)) ×
    ((Fin c × Fin m1 → F) × DegreeHadamardQuery t 3)

/-- Coordinates of a degree-one certificate table on `F^(2m)`. -/
abbrev Algorithm8CorrectedCertificateProofIndex (m t : ℕ) : Type _ :=
  (Fin (m + m) → F) × DegreeHadamardQuery t 1

/-- Coordinates of the line table for a degree-one certificate table on `F^(2m)`. -/
abbrev Algorithm8CorrectedCertificateLinesProofIndex (m m1 c t : ℕ) : Type _ :=
  ((Fin (m + m) → F) × (Fin (m + m) → F)) ×
    ((Fin c × Fin m1 → F) × DegreeHadamardQuery t 1)

/-- Coordinates of the degree-three colour-difference table. -/
abbrev Algorithm8CorrectedColorDifferenceProofIndex (m t : ℕ) : Type _ :=
  (Fin (m + m) → F) × DegreeHadamardQuery t 3

/-- Coordinates of the line table for the colour-difference table. -/
abbrev Algorithm8CorrectedColorDifferenceLinesProofIndex (m m1 c t : ℕ) : Type _ :=
  ((Fin (m + m) → F) × (Fin (m + m) → F)) ×
    ((Fin c × Fin m1 → F) × DegreeHadamardQuery t 3)

/-- Coordinates of the degree-one properness certificate on `F^(4m)`. -/
abbrev Algorithm8CorrectedPropernessCertificateProofIndex (m t : ℕ) : Type _ :=
  (Fin ((m + m) + (m + m)) → F) × DegreeHadamardQuery t 1

/-- Coordinates of the line table for the properness certificate table. -/
abbrev Algorithm8CorrectedPropernessCertificateLinesProofIndex
    (m m1 c t : ℕ) : Type _ :=
  ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) ×
    ((Fin c × Fin m1 → F) × DegreeHadamardQuery t 1)

/-- The coordinates of a proof: the disjoint union of the coordinates of the eight stored tables.
The Line 5 properness word is not stored; Algorithm 8 computes it by self-correction from the
colour-difference table. -/
abbrev Algorithm8CorrectedProofIndex (m m1 c t : ℕ) : Type _ :=
  Algorithm8CorrectedChiProofIndex (F := F) m t ⊕
    (Algorithm8CorrectedChiLinesProofIndex (F := F) m m1 c t ⊕
      (Algorithm8CorrectedCertificateProofIndex (F := F) m t ⊕
        (Algorithm8CorrectedCertificateLinesProofIndex (F := F) m m1 c t ⊕
          (Algorithm8CorrectedColorDifferenceProofIndex (F := F) m t ⊕
            (Algorithm8CorrectedColorDifferenceLinesProofIndex (F := F) m m1 c t ⊕
              (Algorithm8CorrectedPropernessCertificateProofIndex (F := F) m t ⊕
                Algorithm8CorrectedPropernessCertificateLinesProofIndex
                  (F := F) m m1 c t))))))

/-- A binary proof for the corrected Algorithm 8: a bit for each coordinate in
`Algorithm8CorrectedProofIndex`. -/
abbrev Algorithm8CorrectedProof (m m1 c t : ℕ) : Type _ :=
  Algorithm8CorrectedProofIndex (F := F) m m1 c t → ZMod 2

/-- The `Fintype` instance on the proof coordinates, for a finite field and finite query sets. -/
@[instance_reducible] noncomputable def algorithm8CorrectedProofIndexFintype
    (m m1 c t : ℕ) [Fintype F]
    [Fintype (DegreeHadamardQuery t 1)] [Fintype (DegreeHadamardQuery t 3)] :
    Fintype (Algorithm8CorrectedProofIndex (F := F) m m1 c t) := by
  infer_instance

/-- The number of coordinates of a proof, the sum of the sizes of the eight tables. -/
theorem card_algorithm8CorrectedProofIndex (m m1 c t : ℕ) [Fintype F]
    [Fintype (DegreeHadamardQuery t 1)] [Fintype (DegreeHadamardQuery t 3)] :
    letI : Fintype (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
      algorithm8CorrectedProofIndexFintype m m1 c t
    Fintype.card (Algorithm8CorrectedProofIndex (F := F) m m1 c t) =
      Fintype.card F ^ m * Fintype.card (DegreeHadamardQuery t 3) +
        (Fintype.card F ^ m * Fintype.card F ^ m) *
          (Fintype.card F ^ (c * m1) * Fintype.card (DegreeHadamardQuery t 3)) +
        Fintype.card F ^ (m + m) * Fintype.card (DegreeHadamardQuery t 1) +
        (Fintype.card F ^ (m + m) * Fintype.card F ^ (m + m)) *
          (Fintype.card F ^ (c * m1) * Fintype.card (DegreeHadamardQuery t 1)) +
        Fintype.card F ^ (m + m) * Fintype.card (DegreeHadamardQuery t 3) +
        (Fintype.card F ^ (m + m) * Fintype.card F ^ (m + m)) *
          (Fintype.card F ^ (c * m1) * Fintype.card (DegreeHadamardQuery t 3)) +
        Fintype.card F ^ ((m + m) + (m + m)) * Fintype.card (DegreeHadamardQuery t 1) +
        (Fintype.card F ^ ((m + m) + (m + m)) *
            Fintype.card F ^ ((m + m) + (m + m))) *
          (Fintype.card F ^ (c * m1) * Fintype.card (DegreeHadamardQuery t 1)) := by
  letI : Fintype (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    algorithm8CorrectedProofIndexFintype m m1 c t
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin]
  ac_rfl

/-- The `Fintype` instance on binary proofs, for a finite field and finite query sets. -/
@[instance_reducible] noncomputable def algorithm8CorrectedProofFintype
    (m m1 c t : ℕ) [Fintype F]
    [Fintype (DegreeHadamardQuery t 1)] [Fintype (DegreeHadamardQuery t 3)] :
    Fintype (Algorithm8CorrectedProof (F := F) m m1 c t) := by
  letI : Fintype (Algorithm8CorrectedProofIndex (F := F) m m1 c t) :=
    algorithm8CorrectedProofIndexFintype m m1 c t
  letI : Fintype (ZMod 2) := Fintype.ofFinite _
  exact Fintype.ofFinite _

/-- The eight tables of `Algorithm8CorrectedOracleData` read from a binary proof, together with
the edge indicator of the input graph, which is not part of the proof. -/
def algorithm8CorrectedOracleDataOfProof {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    Algorithm8CorrectedOracleData (F := F) m m1 c t where
  edgeIndicator := edgeIndicator
  receivedChi := fun a Q => proof (Sum.inl (a, Q))
  chiLines := fun ab lambda Q => proof (Sum.inr (Sum.inl (ab, (lambda, Q))))
  valCertificate := fun a Q => proof (Sum.inr (Sum.inr (Sum.inl (a, Q))))
  valCertificateLines := fun ab lambda Q =>
    proof (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ab, (lambda, Q))))))
  colorDifference := fun ab Q =>
    proof (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ab, Q))))))
  colorDifferenceLines := fun ab lambda Q =>
    proof (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ab, (lambda, Q))))))))
  propernessCertificate := fun ab Q =>
    proof (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ab, Q))))))))
  propernessCertificateLines := fun ab lambda Q =>
    proof (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inr (ab, (lambda, Q)))))))))

/-- The binary proof storing the eight tables of an oracle record. -/
def algorithm8CorrectedProofOfOracleData {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) :
    Algorithm8CorrectedProof (F := F) m m1 c t := by
  intro index
  rcases index with index | index
  · exact D.receivedChi index.1 index.2
  rcases index with index | index
  · exact D.chiLines index.1 index.2.1 index.2.2
  rcases index with index | index
  · exact D.valCertificate index.1 index.2
  rcases index with index | index
  · exact D.valCertificateLines index.1 index.2.1 index.2.2
  rcases index with index | index
  · exact D.colorDifference index.1 index.2
  rcases index with index | index
  · exact D.colorDifferenceLines index.1 index.2.1 index.2.2
  rcases index with index | index
  · exact D.propernessCertificate index.1 index.2
  · exact D.propernessCertificateLines index.1 index.2.1 index.2.2

/-- Decoding the proof of an oracle record, with the record's edge indicator, gives back the
record. -/
theorem algorithm8CorrectedOracleDataOfProof_proofOf
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t) :
    algorithm8CorrectedOracleDataOfProof D.edgeIndicator
      (algorithm8CorrectedProofOfOracleData D) = D := by
  cases D
  rfl

/-- The degree-three colouring table stored in a binary proof. -/
def algorithm8CorrectedReceivedChiOfProof {m m1 c t : ℕ}
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    (Fin m → F) → DegreeHadamardQuery t 3 → ZMod 2 :=
  fun a Q => proof (Sum.inl (a, Q))

/-- The validity certificate table (read by the first ZERO call) stored in a binary proof. -/
def algorithm8CorrectedValCertificateOfProof {m m1 c t : ℕ}
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    (Fin (m + m) → F) → DegreeHadamardQuery t 1 → ZMod 2 :=
  fun ab Q => proof (Sum.inr (Sum.inr (Sum.inl (ab, Q))))

/-- The line table of the validity certificate stored in a binary proof. -/
def algorithm8CorrectedValCertificateLinesOfProof {m m1 c t : ℕ}
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2 :=
  fun ab w Q => proof (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ab, (w, Q))))))

/-- The line table of the colouring table stored in a binary proof. -/
def algorithm8CorrectedChiLinesOfProof {m m1 c t : ℕ}
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    ((Fin m → F) × (Fin m → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2 :=
  fun ab w Q => proof (Sum.inr (Sum.inl (ab, (w, Q))))

/-- The colour-difference table stored in a binary proof. -/
def algorithm8CorrectedColorDifferenceOfProof {m m1 c t : ℕ}
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    (Fin (m + m) → F) → DegreeHadamardQuery t 3 → ZMod 2 :=
  fun ab Q => proof (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (ab, Q))))))

/-- The line table of the colour-difference table stored in a binary proof. -/
def algorithm8CorrectedColorDifferenceLinesOfProof {m m1 c t : ℕ}
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    ((Fin (m + m) → F) × (Fin (m + m) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 3 → ZMod 2 :=
  fun ab w Q => proof (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inl (ab, (w, Q))))))))

/-- The properness certificate table stored in a binary proof. -/
def algorithm8CorrectedPropernessCertificateOfProof {m m1 c t : ℕ}
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    (Fin ((m + m) + (m + m)) → F) → DegreeHadamardQuery t 1 → ZMod 2 :=
  fun ab Q => proof (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (Sum.inl (ab, Q))))))))

/-- The line table of the properness certificate stored in a binary proof. -/
def algorithm8CorrectedPropernessCertificateLinesOfProof {m m1 c t : ℕ}
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t) :
    ((Fin ((m + m) + (m + m)) → F) × (Fin ((m + m) + (m + m)) → F)) →
      (Fin c × Fin m1 → F) → DegreeHadamardQuery t 1 → ZMod 2 :=
  fun ab w Q => proof (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    (Sum.inr (Sum.inr (ab, (w, Q)))))))))

/-- The rejection event of the corrected Algorithm 8 on a binary proof, written with the tables
read from the proof and the properness word obtained by self-correction from its
colour-difference table. -/
def algorithm8CorrectedGlobalRejectOfProof {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  algorithm8CorrectedGlobalRejectEvent H basis zeta
    (algorithm8CorrectedReceivedChiOfProof proof)
    (algorithm8CorrectedChiLinesOfProof proof)
    (algorithm8CorrectedValCertificateOfProof proof)
    (algorithm8CorrectedValCertificateLinesOfProof proof)
    (algorithm8CorrectedColorDifferenceOfProof proof)
    (algorithm8CorrectedColorDifferenceLinesOfProof proof)
    (algorithm8CorrectedPropernessCertificateOfProof proof)
    (algorithm8CorrectedPropernessCertificateLinesOfProof proof)
    (fun R => algorithm8PropernessReceivedOracle basis edgeIndicator
      (algorithm8CorrectedColorDifferenceOfProof proof) R) s

/-- The rejection predicate of the corrected verifier on a binary proof and one random tape, through
the decoded oracle record. -/
def algorithm8CorrectedProofReject {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t)
    (s : Algorithm8Sample (F := F) m m1 c t) : Prop :=
  (algorithm8CorrectedOracleDataOfProof edgeIndicator proof).globalRejectEvent H basis zeta s

/-- On the proof storing an oracle record, the verifier rejects exactly when the record's rejection
event holds. -/
theorem algorithm8CorrectedProofReject_proofOf
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    algorithm8CorrectedProofReject H basis zeta D.edgeIndicator
      (algorithm8CorrectedProofOfOracleData D) s ↔
      D.globalRejectEvent H basis zeta s := by
  unfold algorithm8CorrectedProofReject
  rw [show algorithm8CorrectedOracleDataOfProof D.edgeIndicator
      (algorithm8CorrectedProofOfOracleData D) = D from
    algorithm8CorrectedOracleDataOfProof_proofOf D]

/-- The two forms of the rejection predicate on a binary proof agree (by definition). -/
theorem algorithm8CorrectedGlobalRejectOfProof_iff_proofReject
    {m m1 c t : ℕ} [Algebra (ZMod 2) F]
    (H : Finset F) (basis : Module.Basis (Fin t) (ZMod 2) F) (zeta : F)
    (edgeIndicator : MvPolynomial (Fin (m + m)) F)
    (proof : Algorithm8CorrectedProof (F := F) m m1 c t)
    (s : Algorithm8Sample (F := F) m m1 c t) :
    algorithm8CorrectedGlobalRejectOfProof H basis zeta edgeIndicator proof s ↔
      algorithm8CorrectedProofReject H basis zeta edgeIndicator proof s := by
  rfl

end

end
end PCP.ABSSW
