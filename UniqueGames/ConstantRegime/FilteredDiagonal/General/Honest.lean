import UniqueGames.ConstantRegime.FilteredDiagonal.General.Characters
import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Acceptance

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Honest

Honest-codeword and singleton-line packaging for the general filtered-diagonal gadget.

This file records the concrete general-q,d facts from Sections 1, 2, 4, and 5 of
the filtered-diagonal route that are specific to the honest singleton codebook lines:

* each basis vector lies in the codebook sector and has singleton support;
* its filtered spectral coefficient is exactly the honest singleton coefficient;
* its equality-test acceptance coefficient is exactly the honest acceptance coefficient;
* codebook query characters with coefficient sum `1` transform correctly under the folding shift.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

theorem filteredDiagBasisVector_codebookPred
    {q m r : ℕ} [NeZero q] (i : Fin m) :
    filteredDiagCodebookPred (q := q) (m := m) (r := r)
      (filteredDiagBasisVector (q := q) (m := m) (r := r) i) := by
  exact filteredDiagCodebookPred_codebookFreq (q := q) (m := m) (r := r)
    (filteredDiagSingletonCoeff (q := q) (m := m) i)

theorem filteredDiagDiagCoeff_basisVector
    {q m r : ℕ} [NeZero q] (i : Fin m) :
    filteredDiagDiagCoeff (q := q) (m := m) (r := r)
      (filteredDiagBasisVector (q := q) (m := m) (r := r) i)
      =
    filteredDiagSingletonCoeff (q := q) (m := m) i := by
  exact filteredDiagDiagCoeff_codebookFreq (q := q) (m := m) (r := r)
    (filteredDiagSingletonCoeff (q := q) (m := m) i)

theorem filteredDiagCoeffSupport_basisVector
    {q m r : ℕ} [NeZero q] [Fact (1 < q)] (i : Fin m) :
    filteredDiagCoeffSupport
        (filteredDiagDiagCoeff (q := q) (m := m) (r := r)
          (filteredDiagBasisVector (q := q) (m := m) (r := r) i))
      =
    {i} := by
  rw [filteredDiagDiagCoeff_basisVector]
  simpa using filteredDiagCoeffSupport_singleton (q := q) (m := m) i

theorem filteredDiagFullCoeff_basisVector_eq_rawCoeff
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q) (i : Fin m) :
    filteredDiagFullCoeff (q := q) (m := m) (r := r)
      (filteredDiagBasisVector (q := q) (m := m) (r := r) i)
      =
    filteredDiagRawCoeff q (r + 2) 1 := by
  rw [filteredDiagFullCoeff_eq_rawCoeff_of_codebookPred (q := q) (m := m) (r := r) hq
    (filteredDiagBasisVector_codebookPred (q := q) (m := m) (r := r) i)]
  rw [filteredDiagDiagCoeff_basisVector]
  rw [filteredDiagCoeffSupport_singleton (q := q) (m := m) i]
  simp

theorem filteredDiagFourierAcceptCoeff_basisVector_eq_honestCoeff
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q) (i : Fin m) :
    filteredDiagFourierAcceptCoeff (q := q) (m := m) (r := r)
      (filteredDiagBasisVector (q := q) (m := m) (r := r) i)
      =
    filteredDiagHonestCoeff q (r + 2) := by
  rw [filteredDiagFourierAcceptCoeff_eq_acceptCoeff_of_codebookPred
    (q := q) (m := m) (r := r) hq
    (filteredDiagBasisVector_codebookPred (q := q) (m := m) (r := r) i)]
  rw [filteredDiagDiagCoeff_basisVector]
  rw [filteredDiagCoeffSupport_singleton (q := q) (m := m) i]
  simp [filteredDiagHonestCoeff]

theorem filteredDiagCodebookFreq_queryChar_shift_of_coeffSum_eq_one
    {q m r ℓ : ℕ} [NeZero q]
    (α : FilteredDiagAnswer q ℓ) (c : Fin m → ZMod q)
    (hc : (∑ i : Fin m, c i) = 1)
    (X : FilteredDiagQuerySpace q m r ℓ) (a : FilteredDiagAnswer q ℓ) :
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α
        (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)
        (X + filteredDiagShift (q := q) (m := m) (r := r) (ℓ := ℓ) a)
      =
    stdLinearAddCharPi (q := q) (ι := Fin ℓ) α a
      *
    filteredDiagQueryChar (q := q) (m := m) (r := r) (ℓ := ℓ) α
      (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) X := by
  refine filteredDiagQueryChar_shift_of_diagSum_eq_one
    (q := q) (m := m) (r := r) (ℓ := ℓ) α
    (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c) ?_ X a
  rw [filteredDiagCodebookFreq_diagSum_eq_coeffSum]
  exact hc

theorem filteredDiagBasisVector_queryChar_shift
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
  refine filteredDiagCodebookFreq_queryChar_shift_of_coeffSum_eq_one
    (q := q) (m := m) (r := r) (ℓ := ℓ) α
    (filteredDiagSingletonCoeff (q := q) (m := m) i) ?_ X a
  change filteredDiagFoldedCoeff (filteredDiagSingletonCoeff (q := q) (m := m) i)
  exact filteredDiagFoldedCoeff_singleton (q := q) (m := m) i

theorem filteredDiagHonestCompleteness_eq
    {q m r Q : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q) (i : Fin m) :
    (1 : ℝ) / Q
        +
      (1 - (1 : ℝ) / Q)
        * Complex.re
            (filteredDiagFourierAcceptCoeff (q := q) (m := m) (r := r)
              (filteredDiagBasisVector (q := q) (m := m) (r := r) i))
      =
    filteredDiagCompleteness q (r + 2) Q := by
  rw [filteredDiagFourierAcceptCoeff_basisVector_eq_honestCoeff (q := q) (m := m) (r := r) hq i]
  simp [filteredDiagCompleteness]

end

end UniqueGames.ConstantRegime
