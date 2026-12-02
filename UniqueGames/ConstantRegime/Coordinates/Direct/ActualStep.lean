import UniqueGames.ConstantRegime.Coordinates.Direct.Step
import UniqueGames.LongCodeMOO.Coordinates.Fiber.Mean

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.ActualStep

Actual direct one-coordinate cancellation statements for the long-code free/block decomposition.

The Gaussian free-part theorem already lives in
`UniqueGames.ConstantRegime.LongCodeMOO.GaussianCoordinate.Fiber`; this file keeps only the discrete
specializations to avoid a duplicate wrapper theorem.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem avg_longCodeDirectCoordLinearDiscreteTerm_freePart_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) :
    Probability.avg
      (longCodeDirectCoordLinearDiscreteTerm
        (q := q) (R := R) γ d i h Ψ
        (longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h)) = 0 := by
  apply avg_longCodeDirectCoordLinearDiscreteTerm_eq_zero
    (q := q) (R := R) γ d i h Ψ
    (longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h)
  intro x a
  exact longCodeSmoothedLowDegreeCoordFreePart_update
    (q := q) (R := R) γ d i h x a

theorem avg_longCodeDirectCoordQuadraticDiscreteTerm_freePart_eq_avg_fiberSecondMoment
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) :
    Probability.avg
      (longCodeDirectCoordQuadraticDiscreteTerm
        (q := q) (R := R) γ d i h Ψ
        (longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      (iteratedDeriv 2 Ψ
        (longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h x) / 2) *
        Probability.avg (fun a : LongCodeValue q =>
          (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h
            (Function.update x i a)) ^ 2)) := by
  apply avg_longCodeDirectCoordQuadraticDiscreteTerm_eq_avg_fiberSecondMoment
    (q := q) (R := R) γ d i h Ψ
    (longCodeSmoothedLowDegreeCoordFreePart (q := q) (R := R) γ d i h)
  intro x a
  exact longCodeSmoothedLowDegreeCoordFreePart_update
    (q := q) (R := R) γ d i h x a

end

end UniqueGames.ConstantRegime
