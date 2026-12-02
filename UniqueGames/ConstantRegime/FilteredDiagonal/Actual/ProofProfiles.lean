import UniqueGames.ConstantRegime.FilteredDiagonal.General.AmbientEdge

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ProofProfiles

Proof-profile interfaces for the general filtered-diagonal verifier.

The remaining filtered-diagonal gap is the end-to-end Fourier expansion from an actual
folded proof object to an ambient-frequency mass profile. This file formalizes the exact interface
that such an expansion theorem must produce.

Once a proof (or pair of proofs) is equipped with a profile satisfying these axioms, all of the
ambient singleton-line conclusions follow immediately from the already-proved spectrum package.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- A one-proof ambient-frequency profile carrying exactly the data needed for the general
singleton-line soundness theorem. -/
structure FilteredDiagOneProofProfile
    (q m r Q : ℕ) [NeZero q] where
  mass : FilteredDiagAmbient q m r → ℝ
  nonneg : ∀ y : FilteredDiagAmbient q m r, 0 ≤ mass y
  const_or_folded :
    ∀ c : Fin m → ZMod q,
      filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) mass c ≠ 0 →
        filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c
  total :
    ∑ c : Fin m → ZMod q,
      filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) mass c = 1
  empty :
    filteredDiagSupportMass
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) mass) ∅
      = 1 / Q

/-- A two-proof ambient-frequency profile carrying exactly the data needed for the general
aligned-singleton edge theorem. -/
structure FilteredDiagEdgeProofProfile
    (q m r Q : ℕ) [NeZero q] where
  leftMass : FilteredDiagAmbient q m r → ℝ
  rightMass : FilteredDiagAmbient q m r → ℝ
  leftNonneg : ∀ y : FilteredDiagAmbient q m r, 0 ≤ leftMass y
  rightNonneg : ∀ y : FilteredDiagAmbient q m r, 0 ≤ rightMass y

theorem exists_filteredDiagBasisMass_ge_of_oneProofProfile
    {q m r Q : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    (hm : 1 ≤ m)
    (P : FilteredDiagOneProofProfile q m r Q)
    (ε : ℝ)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hacc :
      filteredDiagBaseline q (r + 2) Q + ε
        ≤
      filteredDiagCoeffAcceptance (r + 2)
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) P.mass)) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)))
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) P.mass i := by
  exact exists_filteredDiagBasisMass_ge_of_acceptance_above_baseline
    (q := q) (m := m) (r := r) (Q := Q) hq hm P.mass ε
    P.nonneg P.const_or_folded P.total P.empty hgap hacc

theorem exists_aligned_filteredDiagBasisVector_of_edgeProofProfile
    {q m r Q : ℕ} [NeZero q]
    (hm : 1 ≤ m)
    (σ : Equiv.Perm (Fin m))
    (P : FilteredDiagEdgeProofProfile q m r Q)
    (acc ε : ℝ)
    (hleft_line_le_one :
      ∀ i : Fin m, filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) P.leftMass i ≤ 1)
    (hright_line_le_one :
      ∀ i : Fin m, filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) P.rightMass i ≤ 1)
    (hε_nonneg : 0 ≤ ε)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hupper :
      acc ≤
        filteredDiagBaseline q (r + 2) Q
          + (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
              * ∑ i : Fin m,
                  Real.sqrt
                    (filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) P.leftMass i
                      * filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) P.rightMass (σ i)))
    (hgt : filteredDiagBaseline q (r + 2) Q + ε ≤ acc) :
    ∃ i : Fin m,
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) P.leftMass i
        ∧
      (ε / ((filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)) * m)) ^ 2
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) P.rightMass (σ i) := by
  exact exists_aligned_filteredDiagBasisVector_of_edgeAcceptance
    (q := q) (m := m) (r := r) (Q := Q) hm σ P.leftMass P.rightMass
    acc ε P.leftNonneg P.rightNonneg hleft_line_le_one hright_line_le_one hε_nonneg hgap hupper hgt

end

end UniqueGames.ConstantRegime
