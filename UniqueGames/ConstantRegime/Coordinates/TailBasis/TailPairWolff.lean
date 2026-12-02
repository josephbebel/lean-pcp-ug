import UniqueGames.ConstantRegime.Coordinates.Direct.TailPairCubicReduction
import UniqueGames.ConstantRegime.RealChain.SymmetricReconstruction
import UniqueGames.ConstantRegime.RealChain.Basis.TensorizedWolff
import UniqueGames.ConstantRegime.RealChain.Basis.SymmWolff

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.TailPairWolff

Unconditional Wolff-stage theorem on the exact paired full-support coefficient class.

The result concerns the symmetric real-chain expression, which alone does not establish the
coordinate cubic bound.  The proof:

* starts from the paired full-support support/coefficients attached to one active label `a`;
* reconstructs the corresponding sparse real function;
* applies the Wolff real-chain stage theorem;
* rewrites the resulting stage polynomial as the paired weighted basis sum.

The output is an unconditional averaged cubic bound on the paired full-support basis sum whose
`L²` side is exactly the paired weighted coefficient square mass.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Unweighted paired full-support coefficient family. The stage polynomial supplies the
`(1 - γ)^{deg}` factor later. -/
def longCodePaperCoordinateTailPairRawCoeffC
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q) :
    LongCodePoint q (R + 1) → ℂ :=
  fun α =>
    if α k = a.1 ∨ α k = -a.1 then
      longCodeFourierCoeffReal (q := q) (R := R + 1) h α
    else
      0

theorem longCodePaperCoordinateTailPairRawCoeffC_conjSymmetric
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q) :
    LongCodePointConjSymmetric
      (longCodePaperCoordinateTailPairRawCoeffC (q := q) (R := R) k h a) := by
  intro α
  unfold longCodePaperCoordinateTailPairRawCoeffC
  by_cases hα : α k = a.1 ∨ α k = -a.1
  · have hαneg : (-α) k = a.1 ∨ (-α) k = -a.1 := by
      rcases hα with hk | hk
      · right
        simpa using congrArg Neg.neg hk
      · left
        simpa using congrArg Neg.neg hk
    rw [ite_eq_left hαneg, ite_eq_left hα]
    simpa using longCodeFourierCoeffReal_neg_eq_conj
      (q := q) (R := R + 1) h α
  · have hαneg : ¬ ((-α) k = a.1 ∨ (-α) k = -a.1) := by
      intro hneg
      apply hα
      rcases hneg with hk | hk
      · right
        simpa using congrArg Neg.neg hk
      · left
        simpa using congrArg Neg.neg hk
    rw [ite_eq_right hαneg, ite_eq_right hα]
    simp

theorem longCodePaperCoordinateTailPairSupport_degree_le
    {q R : ℕ} [NeZero q]
    (d : ℕ)
    (k : Fin (R + 1))
    (a : LongCodePaperGaussianLabel q)
    {α : LongCodePoint q (R + 1)}
    (hα : α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a) :
    longCodeDegree (q := q) α ≤ d := by
  exact (Finset.mem_filter.mp hα).2.2

theorem longCodePaperCoordinateTailPairWeightedRawCoeffC_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (α : LongCodePoint q (R + 1)) :
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) α) *
        longCodePaperCoordinateTailPairRawCoeffC (q := q) (R := R) k h a α)
      =
    longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α := by
  unfold longCodePaperCoordinateTailPairRawCoeffC longCodePaperCoordinateTailPairCoeffC
  by_cases hα : α k = a.1 ∨ α k = -a.1
  · have hα0 : α k ≠ 0 := by
      rcases hα with hk | hk
      · simpa [hk] using a.2
      · simpa [hk] using neg_ne_zero.mpr a.2
    rw [ite_eq_left hα, ite_eq_left hα]
    have hsplit :
        longCodePointInsertAt (q := q) k (α k) (longCodePointTail (q := q) k α) = α := by
      simp
    have hdeg :
        longCodeDegree (q := q) α
          =
        longCodeDegree (q := q) (longCodePointTail (q := q) k α) + 1 := by
      simpa [hsplit] using
        (longCodeDegree_insertAt_nonzero (q := q) (R := R) k (α k) hα0
          (longCodePointTail (q := q) k α))
    rw [hdeg]
    simp [longCodePaperCoordinateTailCoeffC, hα0, hsplit, pow_succ, mul_assoc, mul_comm]
  · simp [hα]

theorem avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_tailPairCoeff_le_wolff
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q) :
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
              (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a) k.1
              (fun α =>
                longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
              x y) ^ (3 : ℕ)))
      ≤
    (8 * Real.sqrt q) ^ d *
      (∑ α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a,
        Complex.normSq
          (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α))
        ^ (3 / 2 : ℝ) := by
  let s : Finset (LongCodePoint q (R + 1)) :=
    longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a
  let c : LongCodePoint q (R + 1) → ℂ := fun α =>
    longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α
  have hs : LongCodePointNegClosed s :=
    longCodePaperCoordinateTailPairSupport_negClosed (q := q) (R := R) d k a
  have hsdeg : ∀ α ∈ s, longCodeDegree (q := q) α ≤ d := by
    intro α hα
    exact longCodePaperCoordinateTailPairSupport_degree_le (q := q) (R := R) d k a hα
  have hc : LongCodePointConjSymmetric c :=
    longCodePaperCoordinateTailPairCoeffC_conjSymmetric (q := q) (R := R) γ k h a
  simpa [s, c, Finset.sum_filter] using
    (avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_le_wolff_of_symm
      (q := q) (R := R + 1) d k.1 (Nat.le_of_lt k.2) s hs hsdeg c hc)

end

end UniqueGames.ConstantRegime
