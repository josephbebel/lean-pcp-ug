import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Profiles
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.RankOne

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Full.AlignedLineMass

Two-proof aligned singleton-line consequences stated directly on the full joint Fourier profile.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem exists_aligned_filteredDiagSingletonLineMass_of_actualEdgeBound
    {q m r ℓ Q : ℕ} [NeZero q]
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (Fu Fv : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (acc ε : ℝ)
    (hFu_le_one :
      ∀ i : Fin m,
        filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fu) i ≤ 1)
    (hFv_le_one :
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
        ≤
      filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
        (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fu) i
        ∧
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤
      filteredDiagAmbientBasisMass (q := q) (m := m) (r := r)
        (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) Fv) (σ i) := by
  let P := filteredDiagEdgeProofProfileOfActualMass (q := q) (m := m) (r := r) (ℓ := ℓ) (Q := Q) Fu Fv
  obtain ⟨i, hiL, hiR⟩ :=
    exists_aligned_filteredDiagBasisVector_of_edgeProofProfile
      (q := q) (m := m) (r := r) (Q := Q) hm σ P acc ε
      hFu_le_one hFv_le_one hε_nonneg hgap hupper hgt
  exact ⟨i, hiL, hiR⟩

end

end UniqueGames.ConstantRegime
