import UniqueGames.ConstantRegime.RealChain.Basis.Tensorized
import UniqueGames.LongCodeMOO.RealChain.Conjugation

/-!
# UniqueGames.ConstantRegime.RealChain.Basis.Symmetry

Reality lemmas for corrected real-chain basis sums on the symmetric coefficient class.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem conj_longCodePaperRealChainBasisSumC
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (k : ℕ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.conj
      (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y)
      =
    longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y := by
  unfold longCodePaperRealChainBasisSumC
  rw [Complex.conj_sum]
  refine Finset.sum_bij (fun β _ => -β) ?_ ?_ ?_ ?_
  · intro β hβ
    simpa [hs β] using hβ
  · intro β hβ β' hβ' hEq
    simpa using congrArg Neg.neg hEq
  · intro β hβ
    refine ⟨-β, ?_, by simp⟩
    simpa [hs β] using hβ
  · intro β hβ
    calc
      Complex.conj (c β * longCodePaperRealChainBasisC (q := q) (R := R) k β x y)
          = Complex.conj (c β) * Complex.conj
              (longCodePaperRealChainBasisC (q := q) (R := R) k β x y) := by
                rw [Complex.conj_mul]
      _ = c (-β) * Complex.conj
            (longCodePaperRealChainBasisC (q := q) (R := R) k β x y) := by
              rw [hc]
      _ = c (-β) * longCodePaperRealChainBasisC (q := q) (R := R) k (-β) x y := by
            rw [longCodePaperRealChainBasisC_neg_eq_conj]

theorem longCodePaperRealChainBasisSumC_im_eq_zero
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (k : ℕ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y).im = 0 := by
  have h := congrArg Complex.im
    (conj_longCodePaperRealChainBasisSumC (q := q) (R := R) s hs c hc k x y)
  have h' :
      -(longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y).im =
        (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y).im := by
    simpa using h
  linarith

theorem abs_longCodePaperRealChainBasisSumC_eq_abs_re
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (k : ℕ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.abs
      (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y)
      =
    |Complex.re
      (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y)| := by
  let z := longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y
  have him : z.im = 0 := by
    dsimp [z]
    exact longCodePaperRealChainBasisSumC_im_eq_zero (q := q) (R := R) s hs c hc k x y
  have hz : z = (z.re : ℂ) := by
    apply Complex.ext
    · simp [z]
    · simp [him, z]
  change Complex.abs z = |Complex.re z|
  rw [hz]
  simp

end

end UniqueGames.ConstantRegime
