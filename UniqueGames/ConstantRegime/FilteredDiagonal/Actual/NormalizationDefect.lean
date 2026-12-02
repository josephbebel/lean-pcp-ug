import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.NormalizedProfiles
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.RankOneMass

/-!
# Total mass of the normalized augmented profile

For folded proofs the zero tail has no nonconstant mass. The augmented profile accounts for the
constant atom and all answer-aligned rank-one frequencies, leaving exactly the omitted Fourier mass.
-/

namespace UniqueGames.ConstantRegime

theorem sum_filteredDiagNormalizedAugmentedCoeffMass_add_omittedRankOneMass
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F) :
    (∑ c : Fin m → ZMod q,
      filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
        (filteredDiagNormalizedProofMass F) c) + filteredDiagOmittedRankOneMass F = 1 := by
  rw [sum_filteredDiagAugmentedCoeffMass_eq_const_add_sum]
  have hz : filteredDiagNormalizedProofMass F 0 = 0 := by
    unfold filteredDiagNormalizedProofMass
    rw [filteredDiagProofMass_zero_eq_zero F hF, zero_div]
  rw [hz, sub_zero, add_assoc, sum_filteredDiagNormalizedProofMass_add_omittedRankOneMass F]
  ring

/-- The augmented profile is normalized exactly when every nonzero answer mode is supported
on the associated rank-one image. -/
theorem sum_filteredDiagNormalizedAugmentedCoeffMass_eq_one_iff
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F) :
    (∑ c : Fin m → ZMod q,
      filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
        (filteredDiagNormalizedProofMass F) c) = 1 ↔
      ∀ (α : FilteredDiagAnswer q ℓ), α ≠ 0 →
        ∀ β ∉ Set.range (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α),
          filteredDiagFullJointMass F α β = 0 := by
  rw [← filteredDiagOmittedRankOneMass_eq_zero_iff F]
  have h := sum_filteredDiagNormalizedAugmentedCoeffMass_add_omittedRankOneMass F hF
  constructor <;> intro hz <;> linarith

end UniqueGames.ConstantRegime
