import UniqueGames.ConstantRegime.Coordinates.Direct.SecondMoment

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.Core.ReviewSecondMoment

This file records the concrete second-moment conclusion from the paper review of
`Invariance/MOO/journal-moo.tex`.

The MOO proof does not use the mixed-prefix `last support = i` decomposition.  It uses the full
overlapping `i`-block and compares the discrete and Gaussian sides through the same weighted
influence term.  For the smoothed long-code polynomial, the natural common quantity is
`longCodeLowDegreeWeightedInfluence ((1 - γ)^2)`.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

theorem avg_fiberSecondMoment_longCodeSmoothedLowDegreeCoordBlock_le_gaussianNoiseStability
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
          (Function.update x i a)) ^ 2))
      ≤
    gaussianNoiseStability
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      ((1 - γ) ^ 2)
      (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h) := by
  have hdisc :
      Probability.avg (fun x : LongCodePoint q R =>
        Probability.avg (fun a : LongCodeValue q =>
          (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a)) ^ 2))
        ≤
      longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
    rw [avg_fiberSecondMoment_longCodeSmoothedLowDegreeCoordBlock_eq_avg_sq
      (q := q) (R := R) γ d i h]
    exact avg_sq_longCodeSmoothedLowDegreeCoordBlock_le_weightedInfluence
      (q := q) (R := R) γ d i h
  have hgauss :
      gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        ((1 - γ) ^ 2)
        (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h)
        =
      longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
    exact gaussianNoiseStability_longCodeCanonicalGaussianCoordBlock
      (q := q) (R := R) ((1 - γ) ^ 2)
      (by
        constructor
        · positivity
        · have hsub : 0 ≤ 1 - γ := by linarith
          nlinarith)
      d i h
  rw [hgauss]
  exact hdisc

theorem avg_sq_smoothedCoordBlock_le_gaussianNoiseStability
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      ≤
    gaussianNoiseStability
      (longCodeCanonicalGaussianDim (q := q) (R := R) d)
      ((1 - γ) ^ 2)
      (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h) := by
  rw [← avg_fiberSecondMoment_longCodeSmoothedLowDegreeCoordBlock_eq_avg_sq
    (q := q) (R := R) γ d i h]
  exact avg_fiberSecondMoment_longCodeSmoothedLowDegreeCoordBlock_le_gaussianNoiseStability
    (q := q) (R := R) hγ0 hγ1 d i h

end

end UniqueGames.ConstantRegime
