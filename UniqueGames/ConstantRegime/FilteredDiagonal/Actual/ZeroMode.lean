import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Normalization

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ZeroMode

Zero-mode facts for actual folded-proof Fourier mass.

This file proves that the actual nonconstant proof-mass profile has no mass at the empty support:

* every nonzero answer-frequency coefficient at ambient frequency `0` vanishes for a folded proof;
* therefore the induced empty-support mass is `0`.

This is an important sanity check for the remaining normalization work: the eventual profile used in
the acceptance theorem must augment `filteredDiagProofMass` by the separate constant-answer
contribution, rather than reusing it verbatim.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

@[simp] theorem filteredDiagDiagSum_zero
    {q m r : ℕ} [NeZero q] :
    filteredDiagDiagSum (q := q) (m := m) (r := r) (0 : FilteredDiagAmbient q m r) = 0 := by
  simp [filteredDiagDiagSum]

theorem filteredDiagProofCoeff_zero_eq_zero
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (α : FilteredDiagAnswer q ℓ)
    (hα : α ≠ 0) :
    filteredDiagProofCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) F α 0 = 0 := by
  exact filteredDiagProofCoeff_eq_zero_of_diagSum_ne_one
    (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α hα 0 (by simp)

theorem filteredDiagProofMass_zero_eq_zero
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F) :
    filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F 0 = 0 := by
  refine filteredDiagProofMass_eq_zero_of_allCoeff_zero
    (q := q) (m := m) (r := r) (ℓ := ℓ) F 0 ?_
  intro α hα
  exact filteredDiagProofCoeff_zero_eq_zero (q := q) (m := m) (r := r) (ℓ := ℓ) F hF α hα

theorem filteredDiagAmbientCoeffProfile_proofMass_empty_eq_zero
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F) :
    filteredDiagSupportMass
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)) ∅
      = 0 := by
  rw [filteredDiagAmbientCoeffProfile_proofMass_empty_eq_zeroFreqMass]
  exact filteredDiagProofMass_zero_eq_zero (q := q) (m := m) (r := r) (ℓ := ℓ) F hF

end

end UniqueGames.ConstantRegime
