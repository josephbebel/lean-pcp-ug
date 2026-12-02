import UniqueGames.LongCodeMOO.Coordinates.Block.Basic
import UniqueGames.LongCodeMOO.RealChain.Ensemble.Decomposition

/-!
# Conjugate pairing of long-code Fourier modes

For a real-valued long-code function the Fourier modes come in conjugate pairs `β`, `-β`. This
file proves the harmonic facts behind the second-moment identities in the real orthonormal basis:

* `χ_{-β} = conj χ_β` (`longCodeChar_neg_eq_conj`);
* `ĥ(-β) = conj ĥ(β)` for real-valued `h` (`longCodeFourierCoeffReal_neg_eq_conj`);
* the canonical real representative of `-a` is that of `a` (`longCodePaperRealRep_neg_eq`);
* the filter `β i ≠ 0 ∧ |β| ≤ d` defining the active-coordinate low-degree block is stable
  under negation (`longCodeCoordBlockFilter_mem_neg`).
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

theorem longCodeDegree_neg
    {q R : ℕ} [NeZero q] (α : LongCodePoint q R) :
    longCodeDegree (q := q) (-α) = longCodeDegree (q := q) α := by
  unfold longCodeDegree longCodeSupport
  congr 1
  ext i
  simp

theorem longCodeChar_neg_eq_conj
    {q R : ℕ} [NeZero q] (α x : LongCodePoint q R) :
    longCodeChar (q := q) (R := R) (-α) x =
      conj (longCodeChar (q := q) (R := R) α x) := by
  have h :=
    (longCodeChar_mul_conj_eq_subChar (q := q) (R := R) (0 : LongCodePoint q R) α x).symm
  simpa [longCodeChar] using h

theorem conj_longCodeFourierCoeff_eq_neg
    {q R : ℕ} [NeZero q]
    (h : LongCodeComplexFunc q R) (α : LongCodePoint q R) :
    conj (longCodeFourierCoeff (q := q) (R := R) h α) =
      longCodeFourierCoeff (q := q) (R := R) (fun x => conj (h x)) (-α) := by
  unfold longCodeFourierCoeff
  simp [map_mul, longCodeChar_neg_eq_conj]

theorem longCodeFourierCoeffReal_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (h : LongCodeRealFunc q R) (α : LongCodePoint q R) :
    longCodeFourierCoeffReal (q := q) (R := R) h (-α) =
      conj (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
  change longCodeFourierCoeff (q := q) (R := R) (fun x => (h x : ℂ)) (-α) =
    conj (longCodeFourierCoeff (q := q) (R := R) (fun x => (h x : ℂ)) α)
  simpa [longCodeFourierCoeffReal, longCodeComplexify] using
    (conj_longCodeFourierCoeff_eq_neg (q := q) (R := R) (fun x => (h x : ℂ)) α).symm

theorem longCodeFourierCoeffReal_normSq_neg
    {q R : ℕ} [NeZero q]
    (h : LongCodeRealFunc q R) (α : LongCodePoint q R) :
    Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h (-α)) =
      Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α) := by
  rw [longCodeFourierCoeffReal_neg_eq_conj]
  simp

theorem longCodePaperRealRep_neg_eq
    {q : ℕ} [NeZero q] {a : LongCodeValue q} (ha : a ≠ 0) :
    longCodePaperRealRep (show -a ≠ 0 by simpa using neg_ne_zero.mpr ha) =
      longCodePaperRealRep ha := by
  have hneg : -a ≠ 0 := by
    simpa using neg_ne_zero.mpr ha
  apply Subtype.ext
  rcases (longCodePaperRealRep_eq_or_neg_eq (q := q) (a := -a) hneg) with h | h
  · rcases (longCodePaperRealRep_eq_or_neg_eq (q := q) (a := a) ha) with ha' | ha'
    · have hnegEq :
          (longCodePaperRealRep hneg).1 = -(longCodePaperRealRep ha).1 := by
        calc
          (longCodePaperRealRep hneg).1 = -a := by simpa using h.symm
          _ = -(longCodePaperRealRep ha).1 := by simpa using congrArg Neg.neg ha'
      exact congrArg Subtype.val (longCodePaperRealLabel.eq_of_neg_eq (q := q) hnegEq)
    · calc
        (longCodePaperRealRep hneg).1 = -a := by simpa using h.symm
        _ = (longCodePaperRealRep ha).1 := by simpa using congrArg Neg.neg ha'
  · have hpos : a = (longCodePaperRealRep hneg).1 := by
      simpa using congrArg Neg.neg h
    rcases (longCodePaperRealRep_eq_or_neg_eq (q := q) (a := a) ha) with ha' | ha'
    · calc
        (longCodePaperRealRep hneg).1 = a := hpos.symm
        _ = (longCodePaperRealRep ha).1 := by simpa using ha'
    · have hnegEq :
          (longCodePaperRealRep hneg).1 = -(longCodePaperRealRep ha).1 := by
        calc
          (longCodePaperRealRep hneg).1 = a := hpos.symm
          _ = -(longCodePaperRealRep ha).1 := by simpa using ha'
      exact congrArg Subtype.val (longCodePaperRealLabel.eq_of_neg_eq (q := q) hnegEq)

theorem longCodeCoordBlockPred_neg
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (α : LongCodePoint q R) :
    ((-α) i ≠ 0 ∧ longCodeDegree (q := q) (-α) ≤ d) ↔
      (α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d) := by
  rw [longCodeDegree_neg]
  constructor
  · intro hα
    constructor
    · simpa using neg_ne_zero.mp hα.1
    · exact hα.2
  · intro hα
    constructor
    · simpa using neg_ne_zero.mpr hα.1
    · exact hα.2

theorem longCodeCoordBlockFilter_mem_neg
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (α : LongCodePoint q R) :
    (-α) ∈ Finset.univ.filter
        (fun β : LongCodePoint q R => β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d) ↔
      α ∈ Finset.univ.filter
        (fun β : LongCodePoint q R => β i ≠ 0 ∧ longCodeDegree (q := q) β ≤ d) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact longCodeCoordBlockPred_neg (q := q) d i α

end

end
end UniqueGames
