import UniqueGames.ConstantRegime.FilteredDiagonal.General.AmbientProfiles
import UniqueGames.ConstantRegime.FilteredDiagonal.General.Edge

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.AmbientEdge

Ambient-frequency two-proof consequences for the general filtered-diagonal gadget.

This file transports the aligned-singleton edge theorem from coefficient-space profiles to
profiles on actual ambient frequencies in the diagonal codebook sector.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem exists_aligned_filteredDiagBasisMass_of_edgeAcceptance
    {q m r Q : ℕ} [NeZero q]
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (νu νv : FilteredDiagAmbient q m r → ℝ)
    (acc ε : ℝ)
    (hνu_nonneg : ∀ y : FilteredDiagAmbient q m r, 0 ≤ νu y)
    (hνv_nonneg : ∀ y : FilteredDiagAmbient q m r, 0 ≤ νv y)
    (hνu_line_le_one :
      ∀ i : Fin m, filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νu i ≤ 1)
    (hνv_line_le_one :
      ∀ i : Fin m, filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νv i ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hupper :
      acc ≤
        filteredDiagBaseline q (r + 2) Q
          + (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
              * ∑ i : Fin m,
                  Real.sqrt
                    (filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νu i
                      * filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νv (σ i)))
    (hgt : filteredDiagBaseline q (r + 2) Q + ε ≤ acc) :
    ∃ i : Fin m,
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νu i
        ∧
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νv (σ i) := by
  refine exists_aligned_singletonSupportMass_of_edgeAcceptance
    (q := q) (m := m) (d := r + 2) (Q := Q) hm σ
    (fun i => filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νu i)
    (fun i => filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νv i)
    ?_ ?_ ?_ ?_ acc ε hε_nonneg hgap hupper hgt
  · intro i
    unfold filteredDiagAmbientBasisMass
    exact Finset.sum_nonneg (fun t ht => hνu_nonneg _)
  · intro i
    unfold filteredDiagAmbientBasisMass
    exact Finset.sum_nonneg (fun t ht => hνv_nonneg _)
  · intro i
    exact hνu_line_le_one i
  · intro i
    exact hνv_line_le_one i

theorem exists_aligned_filteredDiagBasisVector_of_edgeAcceptance
    {q m r Q : ℕ} [NeZero q]
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (νu νv : FilteredDiagAmbient q m r → ℝ)
    (acc ε : ℝ)
    (hνu_nonneg : ∀ y : FilteredDiagAmbient q m r, 0 ≤ νu y)
    (hνv_nonneg : ∀ y : FilteredDiagAmbient q m r, 0 ≤ νv y)
    (hνu_line_le_one :
      ∀ i : Fin m, filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νu i ≤ 1)
    (hνv_line_le_one :
      ∀ i : Fin m, filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νv i ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hupper :
      acc ≤
        filteredDiagBaseline q (r + 2) Q
          + (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
              * ∑ i : Fin m,
                  Real.sqrt
                    (filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νu i
                      * filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νv (σ i)))
    (hgt : filteredDiagBaseline q (r + 2) Q + ε ≤ acc) :
    ∃ i : Fin m,
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νu i
        ∧
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) νv (σ i) := by
  obtain ⟨i, hiu, hiv⟩ :=
    exists_aligned_filteredDiagBasisMass_of_edgeAcceptance
      (q := q) (m := m) (r := r) (Q := Q) hm σ νu νv acc ε
      hνu_nonneg hνv_nonneg hνu_line_le_one hνv_line_le_one hε_nonneg hgap hupper hgt
  exact ⟨i, hiu, hiv⟩

end

end UniqueGames.ConstantRegime
