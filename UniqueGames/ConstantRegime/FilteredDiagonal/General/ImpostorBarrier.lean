import UniqueGames.ConstantRegime.FilteredDiagonal.General.Impostors
import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Acceptance

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.ImpostorBarrier

Direct codebook-frequency barrier corollaries for the general filtered-diagonal gadget.

This file packages the obstruction witnesses from
`FilteredDiagonalGeneralImpostors` in the exact ambient-frequency shape used in
the filtered-diagonal route:

* for `q > 2`, if every singleton line has zero-probability at least `1 - ε`, then some folded
  support-`2` codebook frequency has zero-probability at least `1 - 2 ε`;
* for `q = 2`, if every singleton line has zero-probability at least `1 - ε`, then some folded
  support-`3` codebook frequency has zero-probability at least `1 - 3 ε`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem exists_filteredDiagAmbientPairImpostor_of_singletonZeroProb_ge
    {q m r : ℕ} [NeZero q]
    (hq : 3 ≤ q) (hm : 2 ≤ m)
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b : FilteredDiagAmbient q m r, (μ b : ℝ) = 1)
    (ε : ℝ)
    (hpi :
      ∀ i : Fin m,
        1 - ε ≤ filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ i) :
    ∃ y : FilteredDiagAmbient q m r,
      filteredDiagCodebookPred (q := q) (m := m) (r := r) y
        ∧ filteredDiagCodebookFoldedPred (q := q) (m := m) (r := r) y
        ∧ (filteredDiagCoeffSupport (filteredDiagDiagCoeff (q := q) (m := m) (r := r) y)).card = 2
        ∧ 1 - 2 * ε
            ≤ filteredDiagCodebookZeroProb (q := q) (m := m) (r := r) μ
                (filteredDiagDiagCoeff (q := q) (m := m) (r := r) y) := by
  obtain ⟨c, hfold, hcard, hzero⟩ :=
    exists_filteredDiagFoldedPairImpostor_of_singletonZeroProb_ge
      (q := q) (m := m) (r := r) hq hm μ hμ ε hpi
  refine ⟨filteredDiagCodebookFreq (q := q) (m := m) (r := r) c, ?_, ?_, ?_, ?_⟩
  · exact filteredDiagCodebookPred_codebookFreq (q := q) (m := m) (r := r) c
  · rw [filteredDiagCodebookFoldedPred_iff_coeffSum_eq_one]
    exact hfold
  · simpa [filteredDiagDiagCoeff_codebookFreq] using hcard
  · simpa [filteredDiagDiagCoeff_codebookFreq] using hzero

theorem exists_filteredDiagAmbientTripleImpostor_of_singletonZeroProb_ge
    {m r : ℕ}
    (hm : 3 ≤ m)
    (μ : FilteredDiagAmbient 2 m r → NNReal)
    (hμ : ∑ b : FilteredDiagAmbient 2 m r, (μ b : ℝ) = 1)
    (ε : ℝ)
    (hpi :
      ∀ i : Fin m,
        1 - ε ≤ filteredDiagSingletonZeroProb (q := 2) (m := m) (r := r) μ i) :
    ∃ y : FilteredDiagAmbient 2 m r,
      filteredDiagCodebookPred (q := 2) (m := m) (r := r) y
        ∧ filteredDiagCodebookFoldedPred (q := 2) (m := m) (r := r) y
        ∧ (filteredDiagCoeffSupport (filteredDiagDiagCoeff (q := 2) (m := m) (r := r) y)).card = 3
        ∧ 1 - 3 * ε
            ≤ filteredDiagCodebookZeroProb (q := 2) (m := m) (r := r) μ
                (filteredDiagDiagCoeff (q := 2) (m := m) (r := r) y) := by
  obtain ⟨c, hfold, hcard, hzero⟩ :=
    exists_filteredDiagFoldedTripleImpostor_of_singletonZeroProb_ge
      (m := m) (r := r) hm μ hμ ε hpi
  refine ⟨filteredDiagCodebookFreq (q := 2) (m := m) (r := r) c, ?_, ?_, ?_, ?_⟩
  · exact filteredDiagCodebookPred_codebookFreq (q := 2) (m := m) (r := r) c
  · rw [filteredDiagCodebookFoldedPred_iff_coeffSum_eq_one]
    exact hfold
  · simpa [filteredDiagDiagCoeff_codebookFreq] using hcard
  · simpa [filteredDiagDiagCoeff_codebookFreq] using hzero

end

end UniqueGames.ConstantRegime
