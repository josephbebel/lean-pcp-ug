import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Bounds
import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.NormalizationDefect
import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.MassDecoding

/-!
# Decoding actual coefficient tables with omitted Fourier mass

The normalized augmented table has empty mass `1/Q` plus its off-codebook mass. Its total
mass is one minus the omitted rank-one Fourier mass. Both enter the singleton bound.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagNormalizedProofMass_nonneg
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (y : FilteredDiagAmbient q m r) :
    0 ≤ filteredDiagNormalizedProofMass F y :=
  div_nonneg (filteredDiagProofMass_nonneg F y) (by positivity)

/-- Actual coefficient acceptance with the corrections for off-codebook and omitted mass. -/
theorem filteredDiagNormalizedCoeffAcceptance_le_mass_budget
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q) (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F) :
    filteredDiagCoeffAcceptance (r + 2)
      (filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
        (filteredDiagNormalizedProofMass F)) ≤
    filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
      (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) *
        filteredDiagCoeffSingletonMass
          (filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
            (filteredDiagNormalizedProofMass F)) +
      (1 - filteredDiagBadCoeff q (r + 2)) *
        filteredDiagOffCodebookMass (filteredDiagNormalizedProofMass F) -
      filteredDiagBadCoeff q (r + 2) * filteredDiagOmittedRankOneMass F := by
  let ν := filteredDiagNormalizedProofMass F
  let μ := filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ) ν
  have hνsupp (c : Fin m → ZMod q) (hc : filteredDiagAmbientCoeffProfile ν c ≠ 0) :
      filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c := by
    apply filteredDiagProofMass_const_or_folded F hF c
    intro hzero
    change filteredDiagProofMass F (filteredDiagCodebookFreq c) = 0 at hzero
    exact hc (by simp [ν, filteredDiagAmbientCoeffProfile, filteredDiagNormalizedProofMass, hzero])
  have hbound := filteredDiagCoeffAcceptance_le_mass_budget (d := r + 2) hq μ
    (filteredDiagAugmentedCoeffMass_nonneg ν (filteredDiagNormalizedProofMass_nonneg F)
      (by positivity))
    (filteredDiagAugmentedCoeffMass_const_or_folded ν hνsupp)
  have hm : (∑ c, μ c) = 1 - filteredDiagOmittedRankOneMass F := by
    have := sum_filteredDiagNormalizedAugmentedCoeffMass_add_omittedRankOneMass F hF
    exact eq_sub_of_add_eq this
  have hzero := filteredDiagSupportMass_augmented_empty (Q := filteredDiagAnswerSize q ℓ) ν
  change filteredDiagSupportMass μ ∅ = _ at hzero
  rw [hm, hzero] at hbound
  unfold filteredDiagBaseline
  convert hbound using 1
  ring

/-- A coefficient acceptance margin above the corrected baseline gives ambient singleton mass. -/
theorem exists_filteredDiagBasisMass_ge_of_normalizedCoeffAcceptance
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q) (hm : 1 ≤ m)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F) {ε : ℝ}
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hacc :
      filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) +
        (1 - filteredDiagBadCoeff q (r + 2)) *
          filteredDiagOffCodebookMass (filteredDiagNormalizedProofMass F) -
        filteredDiagBadCoeff q (r + 2) * filteredDiagOmittedRankOneMass F + ε ≤
      filteredDiagCoeffAcceptance (r + 2)
        (filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
          (filteredDiagNormalizedProofMass F))) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))) ≤
        filteredDiagAmbientBasisMass (filteredDiagNormalizedProofMass F) i := by
  let μ := filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
    (filteredDiagNormalizedProofMass F)
  let g := filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)
  have hs : ε / g ≤ filteredDiagCoeffSingletonMass μ := by
    refine (div_le_iff₀ hgap).2 ?_
    have hbound := filteredDiagNormalizedCoeffAcceptance_le_mass_budget hq F hF
    change ε ≤ _ * g
    change _ ≤ _ + g * filteredDiagCoeffSingletonMass μ + _ - _ at hbound
    linarith
  obtain ⟨i, hi⟩ := exists_filteredDiagSingleton_supportMass_ge_of_le_total hm μ hs
  refine ⟨i, ?_⟩
  change ε / g / m ≤ filteredDiagSupportMass
    (filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
      (filteredDiagNormalizedProofMass F)) {i} at hi
  rw [filteredDiagSupportMass_augmented_singleton_eq_basisMass, div_div, mul_comm g] at hi
  exact hi

/-- The old zero off-codebook decoding bound needs only the upper bound on total mass. -/
theorem exists_filteredDiagBasisMass_ge_of_normalizedActualAugmentedMass
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q) (hm : 1 ≤ m)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof F)
    (hoff : filteredDiagOffCodebookMass (filteredDiagNormalizedProofMass F) = 0)
    {ε : ℝ}
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hacc :
      filteredDiagBaseline q (r + 2) (filteredDiagAnswerSize q ℓ) + ε ≤
        filteredDiagCoeffAcceptance (r + 2)
          (filteredDiagAugmentedCoeffMass (Q := filteredDiagAnswerSize q ℓ)
            (filteredDiagNormalizedProofMass F))) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))) ≤
        filteredDiagAmbientBasisMass (filteredDiagNormalizedProofMass F) i := by
  apply exists_filteredDiagBasisMass_ge_of_normalizedCoeffAcceptance hq hm F hF hgap
  have hbad : 0 ≤ filteredDiagBadCoeff q (r + 2) :=
    (by positivity : 0 ≤ (1 : ℝ) / q).trans (filteredDiagUniformCoeff_le_badCoeff hq)
  have hpenalty := mul_nonneg hbad (filteredDiagOmittedRankOneMass_nonneg F)
  rw [hoff, mul_zero, add_zero]
  linarith

end

end UniqueGames.ConstantRegime
