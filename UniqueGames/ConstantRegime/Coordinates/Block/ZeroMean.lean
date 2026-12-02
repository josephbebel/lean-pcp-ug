import UniqueGames.LongCodeMOO.GaussianLastBlock.Mean
import UniqueGames.LongCodeMOO.Invariance.Mean

/-!
# UniqueGames.ConstantRegime.Coordinates.Block.ZeroMean

Actual zero-mean facts for the local MOO block variables.

These are genuine ingredients for the first-order cancellation step in the invariance proof:

* the smoothed discrete coordinate block has mean `0`;
* the Gaussian last-support block has Gaussian mean `0`.

They do not yet prove the full mixed-prefix first-moment cancellation, but they are the
correct first concrete moment facts needed for that step.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem longCodeMean_smoothedLowDegreeCoordBlock_eq_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    longCodeMean (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h) = 0 := by
  unfold longCodeSmoothedLowDegreeCoordBlock
  rw [longCodeMean_re_eq_re_longCodeFourierCoeff_zero]
  rw [longCodeFourierCoeff_smoothedLowDegreeCoordBlockC]
  simp

theorem gaussianMean_longCodeCanonicalGaussianLastCoordBlock_eq_zero
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Gaussian.gaussianMean
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d i h) = 0 := by
  unfold longCodeCanonicalGaussianLastCoordBlock
  apply gaussianMean_mooFiniteHermiteSum
  intro u hu
  cases u with
  | none =>
      simp at hu
  | some v =>
      exact longCodeCanonicalGaussianMultiIndex_ne_zero (q := q) (R := R) d v

end

end UniqueGames.ConstantRegime
