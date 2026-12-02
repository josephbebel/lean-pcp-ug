import UniqueGames.ConstantRegime.FilteredDiagonal.General.Honest

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Sector

Folded-sector packaging for the general filtered-diagonal codebook.

This file isolates the filtered-diagonal Section 4 hyperplane condition:

* a codebook frequency lies in the folded nonconstant sector exactly when its diagonal sum is `1`;
* for codebook frequencies, this is exactly the coefficient-sum condition;
* honest singleton basis vectors lie in that folded sector.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- The folded codebook sector inside the ambient frequency space. -/
def filteredDiagCodebookFoldedPred
    {q m r : ℕ} [NeZero q] (y : FilteredDiagAmbient q m r) : Prop :=
  filteredDiagCodebookPred (q := q) (m := m) (r := r) y
    ∧ filteredDiagDiagSum (q := q) (m := m) (r := r) y = 1

theorem filteredDiagCodebookFoldedPred_iff_coeffSum_eq_one
    {q m r : ℕ} [NeZero q] (c : Fin m → ZMod q) :
    filteredDiagCodebookFoldedPred (q := q) (m := m) (r := r)
      (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
      ↔
    (∑ i : Fin m, c i) = 1 := by
  constructor
  · intro hc
    exact by
      rcases hc with ⟨-, hsum⟩
      rw [filteredDiagCodebookFreq_diagSum_eq_coeffSum] at hsum
      exact hsum
  · intro hc
    constructor
    · exact filteredDiagCodebookPred_codebookFreq (q := q) (m := m) (r := r) c
    · rw [filteredDiagCodebookFreq_diagSum_eq_coeffSum]
      exact hc

theorem filteredDiagBasisVector_foldedPred
    {q m r : ℕ} [NeZero q] (i : Fin m) :
    filteredDiagCodebookFoldedPred (q := q) (m := m) (r := r)
      (filteredDiagBasisVector (q := q) (m := m) (r := r) i) := by
  change filteredDiagCodebookFoldedPred (q := q) (m := m) (r := r)
    (filteredDiagCodebookFreq (q := q) (m := m) (r := r)
      (filteredDiagSingletonCoeff (q := q) (m := m) i))
  rw [filteredDiagCodebookFoldedPred_iff_coeffSum_eq_one]
  change filteredDiagFoldedCoeff (filteredDiagSingletonCoeff (q := q) (m := m) i)
  exact filteredDiagFoldedCoeff_singleton (q := q) (m := m) i

theorem filteredDiagQueryChar_shift_of_codebookFoldedPred
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) (y : FilteredDiagAmbient q m r)
    (hy : filteredDiagCodebookFoldedPred (q := q) (m := m) (r := r) y)
    (X : FilteredDiagQuerySpace q m r ℓ) (a : FilteredDiagAnswer q ℓ) :
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y
        (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a)
      =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ) α a
      *
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α y X := by
  exact filteredDiagQueryChar_shift_of_diagSum_eq_one
    (q := q) (m := m) (r := r) (ℓ := ℓ) α y hy.2 X a

theorem filteredDiagBasisVector_queryChar_shift'
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) (i : Fin m)
    (X : FilteredDiagQuerySpace q m r ℓ) (a : FilteredDiagAnswer q ℓ) :
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α
        (filteredDiagBasisVector (q := q) (m := m) (r := r) i)
        (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a)
      =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ) α a
      *
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α
      (filteredDiagBasisVector (q := q) (m := m) (r := r) i) X := by
  exact filteredDiagQueryChar_shift_of_codebookFoldedPred
    (q := q) (m := m) (r := r) (ℓ := ℓ) α
    (filteredDiagBasisVector (q := q) (m := m) (r := r) i)
    (filteredDiagBasisVector_foldedPred (q := q) (m := m) (r := r) i) X a

end

end UniqueGames.ConstantRegime
