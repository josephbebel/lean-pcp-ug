import UniqueGames.LongCodeMOO.Smoothed.CoordinateBlock
import UniqueGames.LongCodeMOO.GaussianCoordinate.Block

/-!
# UniqueGames.ConstantRegime.Coordinates.Block.Comparison

Direct comparison between the discrete smoothed coordinate block and the canonical Gaussian
coordinate block.

The eventual single-swap proof needs both sides to be controlled by the same influence term.
This file packages those exact comparisons at the level of second moments.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

theorem avg_sq_smoothedCoordBlock_add_gaussianCoordBlock_le_two_mul_weightedInfluence
    {q R : ℕ} [NeZero q] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2) +
      gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        ((1 - γ) ^ 2)
        (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h)
      ≤
    2 * longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
  have hdisc :=
    avg_sq_longCodeSmoothedLowDegreeCoordBlock_le_weightedInfluence
      (q := q) (R := R) γ d i h
  have hgauss :=
    gaussianNoiseStability_longCodeCanonicalGaussianCoordBlock
      (q := q) (R := R) (((1 - γ) ^ 2))
      (by
        constructor
        · positivity
        · have hsub : 0 ≤ 1 - γ := by linarith
          nlinarith)
      d i h
  rw [hgauss]
  linarith

theorem avg_sq_smoothedCoordBlock_add_gaussianCoordBlock_le_two_mul_influence
    {q R : ℕ} [NeZero q] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2) +
      gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        1
        (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h)
      ≤
    2 * longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  have hdisc :=
    avg_sq_longCodeSmoothedLowDegreeCoordBlock_le_influence
      (q := q) (R := R) hγ0 hγ1 d i h
  have hgauss :=
    gaussianNoiseStability_one_longCodeCanonicalGaussianCoordBlock
      (q := q) (R := R) d i h
  rw [hgauss]
  linarith

end

end UniqueGames.ConstantRegime
