import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProofProfiles

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.ExpansionCertificates

Certificate structures for the missing folded-proof/Fourier expansion theorem.

These structures package the exact output that the remaining general-q,d Fourier expansion must
produce from actual folded proofs. Once such a certificate is available, the decoding consequences
follow immediately.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Certificate for a one-proof Fourier expansion in the general filtered-diagonal verifier. -/
structure FilteredDiagOneProofExpansion
    (q m r ℓ Q : ℕ) [NeZero q] where
  proofFn : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ
  folded : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) proofFn
  profile : FilteredDiagOneProofProfile q m r Q
  acceptance : ℝ
  acceptance_eq :
    acceptance
      =
    filteredDiagCoeffAcceptance (r + 2)
      (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) profile.mass)

/-- Certificate for a two-proof Fourier expansion on one unique edge. -/
structure FilteredDiagEdgeExpansion
    (q m r ℓ Q : ℕ) [NeZero q] where
  leftProof : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ
  rightProof : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ
  leftFolded : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) leftProof
  rightFolded : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) rightProof
  profile : FilteredDiagEdgeProofProfile q m r Q
  acceptance : ℝ

theorem exists_filteredDiagBasisMass_ge_of_oneProofExpansion
    {q m r ℓ Q : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    (hm : 1 ≤ m)
    (E : FilteredDiagOneProofExpansion q m r ℓ Q)
    (ε : ℝ)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hacc : filteredDiagBaseline q (r + 2) Q + ε ≤ E.acceptance) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)))
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) E.profile.mass i := by
  refine exists_filteredDiagBasisMass_ge_of_oneProofProfile
    (q := q) (m := m) (r := r) (Q := Q) hq hm E.profile ε hgap ?_
  rw [← E.acceptance_eq]
  exact hacc

theorem exists_aligned_filteredDiagBasisVector_of_edgeExpansion
    {q m r ℓ Q : ℕ} [NeZero q]
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (E : FilteredDiagEdgeExpansion q m r ℓ Q)
    (acc ε : ℝ)
    (hleft_line_le_one :
      ∀ i : Fin m,
        filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) E.profile.leftMass i ≤ 1)
    (hright_line_le_one :
      ∀ i : Fin m,
        filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) E.profile.rightMass i ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hupper :
      acc ≤
        filteredDiagBaseline q (r + 2) Q
          + (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
              * ∑ i : Fin m,
                  Real.sqrt
                    (filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) E.profile.leftMass i
                      * filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) E.profile.rightMass (σ i)))
    (hgt : filteredDiagBaseline q (r + 2) Q + ε ≤ acc) :
    ∃ i : Fin m,
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) E.profile.leftMass i
        ∧
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) E.profile.rightMass (σ i) := by
  exact exists_aligned_filteredDiagBasisVector_of_edgeProofProfile
    (q := q) (m := m) (r := r) (Q := Q) hm σ E.profile acc ε
    hleft_line_le_one hright_line_le_one hε_nonneg hgap hupper hgt

end

end UniqueGames.ConstantRegime
