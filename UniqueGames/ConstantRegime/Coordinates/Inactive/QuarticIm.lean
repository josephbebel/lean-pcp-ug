import UniqueGames.ConstantRegime.Coordinates.Inactive.Quartic

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.QuarticIm

Pointwise bound on the inactive-slice weighted base-deviation mass by:

* three times the quartic discrete-evaluation term;
* the weighted discrete imaginary-mass term.

The bound follows from the real-second-moment decomposition and its quartic estimate.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_le_three_mul_quarticEval_add_discreteImMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
        (q := q) (R := R) γ d k h x yr
      ≤
    3 *
      longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
        (q := q) (R := R) γ d k h x yr +
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
        (q := q) (R := R) γ d k h x yr := by
  rw [longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_eq_realSecondMoment_add_discreteImMass]
  have hreal :=
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand_le_three_mul_quarticEval
      (q := q) (R := R) γ d k h x yr
  linarith

end

end UniqueGames.ConstantRegime
