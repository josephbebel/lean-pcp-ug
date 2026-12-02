import UniqueGames.LongCodeMOO.RealChain.Ensemble.GaussianFactorMoments
import UniqueGames.LongCodeMOO.RealChain.Conjugation

/-!
# UniqueGames.ConstantRegime.RealChain.DiscreteReality

Reality of the corrected real-basis chain's active discrete block.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

def longCodePaperRealChainDiscreteBlockC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter
      (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β =>
      longCodePaperRealChainRestCoeffC (q := q) (R := R) γ k h β x y *
        longCodePaperDiscreteFactor (q := q) (R := R) β k x)

theorem conj_longCodePaperRealChainDiscreteBlockC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    conj (longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d k h x y)
      =
    longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d k h x y := by
  classical
  unfold longCodePaperRealChainDiscreteBlockC
  rw [map_sum]
  refine Finset.sum_bij (fun β _ => -β) ?_ ?_ ?_ ?_
  · intro β hβ
    have hk0 : β k ≠ 0 := (Finset.mem_filter.mp hβ).2.1
    have hd : longCodeDegree (q := q) β ≤ d := (Finset.mem_filter.mp hβ).2.2
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    exact ⟨by simpa using neg_ne_zero.mpr hk0, by simpa [longCodeDegree_neg] using hd⟩
  · intro β₁ hβ₁ β₂ hβ₂ hEq
    simpa using congrArg Neg.neg hEq
  · intro β hβ
    have hk0 : β k ≠ 0 := (Finset.mem_filter.mp hβ).2.1
    have hd : longCodeDegree (q := q) β ≤ d := (Finset.mem_filter.mp hβ).2.2
    refine ⟨-β, ?_, by simp⟩
    refine Finset.mem_filter.mpr ⟨by simp, ?_⟩
    exact ⟨by simpa using neg_ne_zero.mpr hk0, by simpa [longCodeDegree_neg] using hd⟩
  · intro β hβ
    rw [map_mul, longCodePaperRealChainRestCoeffC_neg_eq_conj,
      longCodePaperDiscreteFactor_neg_eq_conj]

theorem longCodePaperRealChainDiscreteBlockC_im_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    (longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d k h x y).im = 0 := by
  have him :=
    congrArg Complex.im
      (conj_longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d k h x y)
  have him' :
      -(longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d k h x y).im
        =
      (longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d k h x y).im := by
    simpa using him
  nlinarith [him']

theorem longCodePaperRealChainDiscreteBlock_sq_eq_normSq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    (longCodePaperRealChainDiscreteBlock (q := q) (R := R) γ d k h x y) ^ (2 : ℕ)
      =
    Complex.normSq (longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d k h x y) := by
  unfold longCodePaperRealChainDiscreteBlock
  have him :
      (longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d k h x y).im = 0 :=
    longCodePaperRealChainDiscreteBlockC_im_eq_zero (q := q) (R := R) γ d k h x y
  let z := longCodePaperRealChainDiscreteBlockC (q := q) (R := R) γ d k h x y
  have himz : z.im = 0 := by
    simpa [z] using him
  change z.re ^ (2 : ℕ) = Complex.normSq z
  change z.re ^ (2 : ℕ) = z.re * z.re + z.im * z.im
  rw [himz]
  ring

end

end UniqueGames.ConstantRegime
