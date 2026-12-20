import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ZeroMode
import UniqueGames.ConstantRegime.FilteredDiagonal.General.AugmentedCoeffMass

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.AugmentedProfiles

Augmented coefficient profiles for actual folded proofs.

The raw nonconstant proof mass `filteredDiagProofMass` does not satisfy the `empty = 1 / Q`
normalization used by the coefficient-space soundness theorems: its empty-support mass is `0`.

This file records the corrected interface. We add the constant-answer contribution and all
off-codebook ambient mass into the empty coefficient, leaving the nonempty codebook coefficients
unchanged. This is the right profile shape for the eventual full Fourier-expansion theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagOffCodebookMass_nonneg
    {q m r : ℕ} [NeZero q]
    (ν : FilteredDiagAmbient q m r → ℝ)
    (hν : ∀ y : FilteredDiagAmbient q m r, 0 ≤ ν y) :
    0 ≤ filteredDiagOffCodebookMass (q := q) (m := m) (r := r) ν := by
  unfold filteredDiagOffCodebookMass
  exact Finset.sum_nonneg (fun y hy => hν y)

theorem filteredDiagAugmentedCoeffMass_nonneg
    {q m r Q : ℕ} [NeZero q]
    (ν : FilteredDiagAmbient q m r → ℝ)
    (hν : ∀ y : FilteredDiagAmbient q m r, 0 ≤ ν y)
    (hQ : 0 ≤ (1 : ℝ) / Q) :
    ∀ c : Fin m → ZMod q,
      0 ≤ filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν c := by
  intro c
  by_cases hc : c = 0
  · rw [filteredDiagAugmentedCoeffMass, ite_eq_left hc]
    exact add_nonneg hQ (filteredDiagOffCodebookMass_nonneg (q := q) (m := m) (r := r) ν hν)
  · rw [filteredDiagAugmentedCoeffMass, ite_eq_right hc]
    exact hν _

theorem filteredDiagSupportMass_augmented_empty
    {q m r Q : ℕ} [NeZero q]
    (ν : FilteredDiagAmbient q m r → ℝ) :
    filteredDiagSupportMass
        (filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν) ∅
      =
    1 / Q + filteredDiagOffCodebookMass (q := q) (m := m) (r := r) ν := by
  rw [filteredDiagSupportMass_empty_eq]
  simp [filteredDiagAugmentedCoeffMass]

theorem filteredDiagSupportMass_augmented_singleton_eq_basisMass
    {q m r Q : ℕ} [NeZero q] [Fact q.Prime]
    (ν : FilteredDiagAmbient q m r → ℝ) (i : Fin m) :
    filteredDiagSupportMass
        (filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν)
        ({i} : Finset (Fin m))
      =
    filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) ν i := by
  classical
  calc
    filteredDiagSupportMass
        (filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν)
        ({i} : Finset (Fin m))
        =
      filteredDiagSupportMass
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν)
        ({i} : Finset (Fin m)) := by
        unfold filteredDiagSupportMass
        refine Finset.sum_congr rfl ?_
        intro c hc
        have hsupport :
            filteredDiagCoeffSupport c = ({i} : Finset (Fin m)) := (Finset.mem_filter.mp hc).2
        have hne : c ≠ 0 := by
          intro hzero
          rw [hzero] at hsupport
          simp [filteredDiagCoeffSupport] at hsupport
          exact (Finset.singleton_ne_empty i).symm hsupport
        simp [filteredDiagAugmentedCoeffMass, hne]
    _ = filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) ν i :=
        filteredDiagSupportMass_ambientCoeffProfile_singleton_eq_basisMass
          (q := q) (m := m) (r := r) ν i

theorem filteredDiagAugmentedCoeffMass_const_or_folded
    {q m r Q : ℕ} [NeZero q] [Fact q.Prime]
    (ν : FilteredDiagAmbient q m r → ℝ)
    (hν :
      ∀ c : Fin m → ZMod q,
        filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c ≠ 0 →
          filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c) :
    ∀ c : Fin m → ZMod q,
      filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν c ≠ 0 →
        filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c := by
  intro c hc
  by_cases hczero : c = 0
  · left
    simpa [hczero] using (filteredDiagCoeffSupport_eq_empty_iff (q := q) (m := m) c).2 hczero
  · right
    have hcoeff :
        filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c ≠ 0 := by
      simpa [filteredDiagAugmentedCoeffMass, hczero] using hc
    rcases hν c hcoeff with hsupport | hfolded
    · exfalso
      exact hczero ((filteredDiagCoeffSupport_eq_empty_iff (q := q) (m := m) c).1 hsupport)
    · exact hfolded

theorem exists_filteredDiagBasisMass_ge_of_actualAugmentedMass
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
    (ε : ℝ)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hacc :
      filteredDiagBaseline q (r + 2) Q + ε
        ≤
      filteredDiagCoeffAcceptance (r + 2)
        (filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F))) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)))
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
            (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F) i := by
  obtain ⟨i, hi⟩ :=
    exists_filteredDiagSingleton_supportMass_ge_of_acceptance_above_baseline
      (q := q) (m := m) (d := r + 2) (Q := Q) hq hm
      (filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q)
        (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F))
      ε
      (filteredDiagAugmentedCoeffMass_nonneg
        (q := q) (m := m) (r := r) (Q := Q)
        (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)
        (filteredDiagProofMass_nonneg (q := q) (m := m) (r := r) (ℓ := ℓ) F)
        hQ)
      (filteredDiagAugmentedCoeffMass_const_or_folded
        (q := q) (m := m) (r := r) (Q := Q)
        (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)
        (filteredDiagProofMass_const_or_folded
          (q := q) (m := m) (r := r) (ℓ := ℓ) F hF))
      htotal
      (by
        rw [filteredDiagSupportMass_augmented_empty]
        simp [hoff])
      hgap hacc
  refine ⟨i, ?_⟩
  rwa [filteredDiagSupportMass_augmented_singleton_eq_basisMass] at hi

end

end UniqueGames.ConstantRegime
