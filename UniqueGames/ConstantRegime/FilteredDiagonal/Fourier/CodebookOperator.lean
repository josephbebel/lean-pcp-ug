import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.CodebookSpectrum

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.CodebookOperator

Pure-step codebook coefficients for the general filtered-diagonal gadget.

This file packages the exact coefficient attached to a codebook frequency vector
`c : Fin m → ZMod q`. The main point is that the coefficient depends only on the support size of
`c`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- The pure-step coefficient attached to a codebook frequency vector `c`. The tuple length is
`n + 1`, corresponding to filtered-diagonal degree `n + 2`. -/
def filteredDiagCodebookPureCoeff
    {q m n : ℕ} [NeZero q] [Fact q.Prime]
    (c : Fin m → ZMod q) : ℂ :=
  ∏ i,
    ((∑ z : Fin (n + 1) → ZMod q,
        ZMod.stdAddChar (N := q)
          (c i * filteredDiagCoordProduct (q := q) (n := n + 1) z))
        / (Fintype.card (Fin (n + 1) → ZMod q) : ℂ))

theorem filteredDiagCodebookPureCoeff_eq_rawCoeff
    {q m n : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    (c : Fin m → ZMod q) :
    filteredDiagCodebookPureCoeff (q := q) (n := n) c
      =
    (filteredDiagRawCoeff q (n + 2) (filteredDiagCoeffSupport c).card : ℂ) := by
  exact prod_avg_stdAddChar_mul_coordProduct_eq_rawCoeff (q := q) (m := m) (n := n) hq c

theorem filteredDiagCodebookPureCoeff_supportInvariant
    {q m n : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    {c c' : Fin m → ZMod q}
    (hsupp : filteredDiagCoeffSupport c = filteredDiagCoeffSupport c') :
    filteredDiagCodebookPureCoeff (q := q) (n := n) c
      =
    filteredDiagCodebookPureCoeff (q := q) (n := n) c' := by
  rw [filteredDiagCodebookPureCoeff_eq_rawCoeff (q := q) (m := m) (n := n) hq c,
    filteredDiagCodebookPureCoeff_eq_rawCoeff (q := q) (m := m) (n := n) hq c', hsupp]

theorem filteredDiagCodebookPureCoeff_empty
    {q m n : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    {c : Fin m → ZMod q}
    (hsupp : filteredDiagCoeffSupport c = ∅) :
    filteredDiagCodebookPureCoeff (q := q) (n := n) c = 1 := by
  rw [filteredDiagCodebookPureCoeff_eq_rawCoeff (q := q) (m := m) (n := n) hq c, hsupp]
  simp [filteredDiagRawCoeff]

end

end UniqueGames.ConstantRegime
