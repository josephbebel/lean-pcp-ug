import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Profiles
import UniqueGames.ConstantRegime.FilteredDiagonal.General.ExpansionCertificates

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Expansions

Bridge from actual folded proofs and their Fourier masses to the expansion-certificate layer.

This file packages the remaining abstract hypotheses in the certificate structures directly on top
of `filteredDiagProofMass`. The resulting theorems show that once the normalization and acceptance
identities are proved for an actual folded proof (or proof pair), all downstream line-mass
consequences follow immediately.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- One-proof expansion certificate built from the actual proof mass, assuming the remaining
normalization and acceptance identities. -/
def filteredDiagOneProofExpansionOfActualMass
    {q m r ℓ Q : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (acceptance : ℝ)
    (htotal :
      ∑ c : Fin m → ZMod q,
        filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) c = 1)
    (hempty :
      filteredDiagSupportMass
          (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
            (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)) ∅
        = 1 / Q)
    (hacc :
      acceptance
        =
      filteredDiagCoeffAcceptance (r + 2)
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F))) :
    FilteredDiagOneProofExpansion q m r ℓ Q where
  proofFn := F
  folded := hF
  profile := filteredDiagOneProofProfileOfActualMass
    (q := q) (m := m) (r := r) (ℓ := ℓ) (Q := Q) F hF htotal hempty
  acceptance := acceptance
  acceptance_eq := hacc

/-- Two-proof expansion certificate built from the actual proof masses and a supplied acceptance
upper-bound witness. -/
def filteredDiagEdgeExpansionOfActualMass
    {q m r ℓ Q : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFu : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) Fu)
    (hFv : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) Fv)
    (acceptance : ℝ) :
    FilteredDiagEdgeExpansion q m r ℓ Q where
  leftProof := Fu
  rightProof := Fv
  leftFolded := hFu
  rightFolded := hFv
  profile := filteredDiagEdgeProofProfileOfActualMass
    (q := q) (m := m) (r := r) (ℓ := ℓ) (Q := Q) Fu Fv
  acceptance := acceptance

theorem exists_filteredDiagBasisMass_ge_of_actualProofMass
    {q m r ℓ Q : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    (hm : 1 ≤ m)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (acceptance ε : ℝ)
    (htotal :
      ∑ c : Fin m → ZMod q,
        filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) c = 1)
    (hempty :
      filteredDiagSupportMass
          (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
            (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)) ∅
        = 1 / Q)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (haccEq :
      acceptance
        =
      filteredDiagCoeffAcceptance (r + 2)
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)))
    (hacc : filteredDiagBaseline q (r + 2) Q + ε ≤ acceptance) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)))
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
            (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) i := by
  let E :=
    filteredDiagOneProofExpansionOfActualMass
      (q := q) (m := m) (r := r) (ℓ := ℓ) (Q := Q)
      F hF acceptance htotal hempty haccEq
  simpa [E, filteredDiagOneProofExpansionOfActualMass,
      filteredDiagOneProofProfileOfActualMass, filteredDiagAmbientBasisMass]
    using exists_filteredDiagBasisMass_ge_of_oneProofExpansion
      (q := q) (m := m) (r := r) (ℓ := ℓ) (Q := Q) hq hm E ε hgap hacc

theorem exists_aligned_filteredDiagBasisVector_of_actualProofMass
    {q m r ℓ Q : ℕ} [NeZero q]
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hFu : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) Fu)
    (hFv : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) Fv)
    (acc ε : ℝ)
    (hFu_line_le_one :
      ∀ i : Fin m,
        filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fu) i ≤ 1)
    (hFv_line_le_one :
      ∀ i : Fin m,
        filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fv) i ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hupper :
      acc ≤
        filteredDiagBaseline q (r + 2) Q
          + (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
              * ∑ i : Fin m,
                  Real.sqrt
                    (filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
                        (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fu) i
                      * filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
                        (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fv)
                        (σ i)))
    (hgt : filteredDiagBaseline q (r + 2) Q + ε ≤ acc) :
    ∃ i : Fin m,
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
            (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fu) i
        ∧
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
            (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fv) (σ i) := by
  let E :=
    filteredDiagEdgeExpansionOfActualMass
      (q := q) (m := m) (r := r) (ℓ := ℓ) (Q := Q)
      Fu Fv hFu hFv acc
  simpa [E, filteredDiagEdgeExpansionOfActualMass, filteredDiagEdgeProofProfileOfActualMass,
      filteredDiagAmbientBasisMass]
    using exists_aligned_filteredDiagBasisVector_of_edgeExpansion
      (q := q) (m := m) (r := r) (ℓ := ℓ) (Q := Q) hm σ E acc ε
      hFu_line_le_one hFv_line_le_one hε_nonneg hgap hupper hgt

end

end UniqueGames.ConstantRegime
