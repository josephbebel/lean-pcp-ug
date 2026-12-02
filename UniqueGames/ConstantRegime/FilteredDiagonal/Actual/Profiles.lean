import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Profiles
import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProofProfiles

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Profiles

Bridge from actual folded-proof Fourier mass to the abstract profile interfaces.

This file packages the first concrete consequence of the folded-profile vanishing theorem:

* the ambient mass profile coming from an actual folded proof satisfies the
  `const_or_folded` axiom required by `FilteredDiagOneProofProfile`;
* therefore, once the remaining normalization identities (`total`, `empty`) are proved for a
  concrete Fourier expansion, the profile object can be assembled directly from
  `filteredDiagProofMass`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagAmbientCoeffProfile_proofMass_eq_zero_of_coeffSum_ne_one
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (c : Fin m → ZMod q)
    (hc : (∑ i : Fin m, c i) ≠ 1) :
    filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
        (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) c
      = 0 := by
  exact filteredDiagProofMass_codebookFreq_eq_zero_of_coeffSum_ne_one
    (q := q) (m := m) (r := r) (ℓ := ℓ) F hF c hc

theorem filteredDiagProofMass_const_or_folded
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F) :
    ∀ c : Fin m → ZMod q,
      filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) c ≠ 0 →
        filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c := by
  intro c hc
  by_cases hsupport : filteredDiagCoeffSupport c = ∅
  · exact Or.inl hsupport
  · right
    rw [filteredDiagFoldedCoeff]
    by_contra hsum
    have hzero :
        filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
            (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) c
          = 0 :=
      filteredDiagAmbientCoeffProfile_proofMass_eq_zero_of_coeffSum_ne_one
        (q := q) (m := m) (r := r) (ℓ := ℓ) F hF c hsum
    exact hc hzero

/-- Constructor for the one-proof profile interface from the actual proof mass, once the
remaining normalization identities are available. -/
def filteredDiagOneProofProfileOfActualMass
    {q m r ℓ Q : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (htotal :
      ∑ c : Fin m → ZMod q,
        filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) c = 1)
    (hempty :
      filteredDiagSupportMass
          (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
            (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)) ∅
        = 1 / Q) :
    FilteredDiagOneProofProfile q m r Q where
  mass := filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F
  nonneg := filteredDiagProofMass_nonneg (q := q) (m := m) (r := r) (ℓ := ℓ) F
  const_or_folded := filteredDiagProofMass_const_or_folded
    (q := q) (m := m) (r := r) (ℓ := ℓ) F hF
  total := htotal
  empty := hempty

/-- Constructor for the two-proof edge profile interface from actual proof masses. -/
def filteredDiagEdgeProofProfileOfActualMass
    {q m r ℓ Q : ℕ} [NeZero q]
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    FilteredDiagEdgeProofProfile q m r Q where
  leftMass := filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fu
  rightMass := filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fv
  leftNonneg := filteredDiagProofMass_nonneg (q := q) (m := m) (r := r) (ℓ := ℓ) Fu
  rightNonneg := filteredDiagProofMass_nonneg (q := q) (m := m) (r := r) (ℓ := ℓ) Fv

end

end UniqueGames.ConstantRegime
