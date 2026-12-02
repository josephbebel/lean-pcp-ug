import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Basic
import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.PureStep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.CodebookSpectrum

Support-size factorization for the filtered-diagonal codebook frequencies.

This file packages the first exact codebook-spectrum statement that sits above the one-coordinate
pure-step average:

* a coefficient vector contributes one factor `filteredDiagC q d` for each nonzero coordinate;
* therefore the total pure-step coefficient depends only on support size.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem prod_if_coeff_eq_prod_support
    {q m : ℕ} [NeZero q]
    (c : Fin m → ZMod q)
    (a : ℂ) :
    (∏ i, if c i = 0 then 1 else a)
      =
    Finset.prod (filteredDiagCoeffSupport c) (fun _ : Fin m => a) := by
  classical
  let S : Finset (Fin m) := filteredDiagCoeffSupport c
  calc
    (∏ i, if c i = 0 then 1 else a)
      =
    ∏ i, if i ∈ S then a else 1 := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      by_cases hci : c i = 0
      · simp [S, filteredDiagCoeffSupport, hci]
      · simp [S, filteredDiagCoeffSupport, hci]
    _ =
    Finset.prod S (fun i : Fin m => if i ∈ S then a else 1) := by
      symm
      exact Finset.prod_subset (by intro i hi; simp)
        (by
          intro i hi hiS
          simp [hiS])
    _ = Finset.prod S (fun _ : Fin m => a) := by
      simp

theorem prod_if_coeff_eq_rawCoeff
    {q m d : ℕ} [NeZero q]
    (c : Fin m → ZMod q) :
    (∏ i, if c i = 0 then (1 : ℂ) else (filteredDiagC q d : ℂ))
      =
    (filteredDiagRawCoeff q d (filteredDiagCoeffSupport c).card : ℂ) := by
  rw [prod_if_coeff_eq_prod_support c ((filteredDiagC q d : ℂ))]
  simp [filteredDiagRawCoeff]

theorem prod_avg_stdAddChar_mul_coordProduct_eq_rawCoeff
    {q m n : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    (c : Fin m → ZMod q) :
    (∏ i,
      ((∑ z : Fin (n + 1) → ZMod q,
          ZMod.stdAddChar (N := q)
            (c i * filteredDiagCoordProduct (q := q) (n := n + 1) z))
          / (Fintype.card (Fin (n + 1) → ZMod q) : ℂ)))
      =
    (filteredDiagRawCoeff q (n + 2) (filteredDiagCoeffSupport c).card : ℂ) := by
  calc
    (∏ i,
      ((∑ z : Fin (n + 1) → ZMod q,
          ZMod.stdAddChar (N := q)
            (c i * filteredDiagCoordProduct (q := q) (n := n + 1) z))
          / (Fintype.card (Fin (n + 1) → ZMod q) : ℂ)))
      =
    ∏ i, if c i = 0 then (1 : ℂ) else (filteredDiagC q (n + 2) : ℂ) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      by_cases hci : c i = 0
      · simp [hci]
      · simpa [hci] using
          (avg_stdAddChar_mul_coordProduct_eq_filteredDiagC
            (q := q) (n := n) hq (a := c i) hci)
    _ = (filteredDiagRawCoeff q (n + 2) (filteredDiagCoeffSupport c).card : ℂ) := by
      exact prod_if_coeff_eq_rawCoeff c

end

end UniqueGames.ConstantRegime
