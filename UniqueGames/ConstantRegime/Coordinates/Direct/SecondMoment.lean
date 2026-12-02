import UniqueGames.ConstantRegime.Coordinates.Direct.ActualStep
import UniqueGames.ConstantRegime.Coordinates.Block.Comparison

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.SecondMoment

Exact second-moment identities for the direct one-coordinate MOO step.

The direct coordinate route uses the actual free/block decomposition, not the older mixed-prefix
chain.  On the discrete side, the quadratic term reduces to a fiberwise second moment; this file
shows that the global average of that fiberwise second moment is exactly the ordinary block
second moment.  Combined with the existing Gaussian block formula, both sides are controlled by
the same low-degree influence.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

theorem avg_fiberSecondMoment_longCodeSmoothedLowDegreeCoordBlock_eq_avg_sq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
          (Function.update x i a)) ^ 2))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2) := by
  simpa using
    (avg_avg_update_eq_avg (q := q) (R := R) i
      (f := fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2))

theorem avg_fiberSecondMoment_longCodeSmoothedLowDegreeCoordBlock_le_influence
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
          (Function.update x i a)) ^ 2))
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  rw [avg_fiberSecondMoment_longCodeSmoothedLowDegreeCoordBlock_eq_avg_sq
    (q := q) (R := R) γ d i h]
  exact avg_sq_longCodeSmoothedLowDegreeCoordBlock_le_influence
    (q := q) (R := R) hγ0 hγ1 d i h

theorem avg_fiberSecondMoment_add_gaussianCoordBlock_le_two_mul_influence
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
      Probability.avg (fun a : LongCodeValue q =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
          (Function.update x i a)) ^ 2)) +
      gaussianNoiseStability
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        1
        (longCodeCanonicalGaussianCoordBlock (q := q) (R := R) d i h)
      ≤
    2 * longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  rw [avg_fiberSecondMoment_longCodeSmoothedLowDegreeCoordBlock_eq_avg_sq
    (q := q) (R := R) γ d i h]
  exact avg_sq_smoothedCoordBlock_add_gaussianCoordBlock_le_two_mul_influence
    (q := q) (R := R) hγ0 hγ1 d i h

end

end UniqueGames.ConstantRegime
