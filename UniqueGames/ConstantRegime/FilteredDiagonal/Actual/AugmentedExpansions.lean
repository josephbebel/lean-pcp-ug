import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.AugmentedProfiles
import UniqueGames.ConstantRegime.FilteredDiagonal.General.ExpansionCertificates

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.AugmentedExpansions

Expansion certificates built from the corrected actual coefficient profile.

This packages the precise remaining hypotheses for the general folded-proof/Fourier expansion:

* the actual nonconstant proof mass has no off-codebook component;
* the augmented coefficient profile has total mass `1`;
* acceptance is given by coefficient-space filtered-diagonal acceptance on that augmented profile.

Under those hypotheses, all downstream one-proof line-mass consequences follow immediately.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem exists_filteredDiagBasisMass_ge_of_actualAugmentedExpansion
    {q m r ℓ Q : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    (hm : 1 ≤ m)
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (hF : filteredDiagFoldedProof (q := q) (m := m) (r := r) (ℓ := ℓ) F)
    (hoff :
      filteredDiagOffCodebookMass (q := q) (m := m) (r := r)
        (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)
        = 0)
    (htotal :
      ∑ c : Fin m → ZMod q,
        filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) c
        = 1)
    (hQ : 0 ≤ (1 : ℝ) / Q)
    (acceptance ε : ℝ)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (haccEq :
      acceptance
        =
      filteredDiagCoeffAcceptance (r + 2)
        (filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)))
    (hacc : filteredDiagBaseline q (r + 2) Q + ε ≤ acceptance) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)))
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
            (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) i := by
  refine exists_filteredDiagBasisMass_ge_of_actualAugmentedMass
    (q := q) (m := m) (r := r) (ℓ := ℓ) (Q := Q)
    hq hm F hF hoff htotal hQ ε hgap ?_
  simpa [haccEq] using hacc

end

end UniqueGames.ConstantRegime
