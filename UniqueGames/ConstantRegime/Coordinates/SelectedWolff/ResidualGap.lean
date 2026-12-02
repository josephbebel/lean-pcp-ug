import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.RealCentered

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ResidualGap

Lower the current residual bridge to the exact centered-gap surface.

After the corrected real-chain centered cube lower bound is isolated, the only remaining local
issue is the pointwise gap between:

* the full active-label centered cube increment, and
* the corrected real centered cube increment.

This file records that exact gap integrand and shows that the previous residual bridge target is
equivalent to bounding this gap from below by `3 * residualWeighted`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- The exact pointwise gap between the full centered increment and the corrected real centered
increment on the inactive slice. -/
def longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
      (q := q) (R := R) γ d i h x yr -
    longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
      (q := q) (R := R) γ d i h x yr

lemma
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand_eq_real_add_residualGap
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) γ d i h x yr
      =
    longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) γ d i h x yr +
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand
        (q := q) (R := R) γ d i h x yr := by
  unfold
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand
  ring

/-- The exact centered-gap theorem below the previous residual bridge surface. -/
def MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapBridgeAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
  ∀ d : ℕ, ∀ τ : ℝ,
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ i : Fin R,
        ∀ x : LongCodePoint q R,
          ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            3 *
                longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ≤
            longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualBridgeAtWolffGamma_of_residualGapBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapBridgeAtWolffGamma
        q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualBridgeAtWolffGamma
      q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i x yr
  have hsplit :
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        =
      longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr +
        longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    exact
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand_eq_real_add_residualGap
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
  have hgap_le :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ≤
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    exact hgap d τ hτ0 hτ1 h hh0 hh1 hmean hinf i x yr
  rw [hsplit]
  linarith

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_residualGapBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapBridgeAtWolffGamma
        q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma
      q := by
  apply
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_residualBridge
  exact
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualBridgeAtWolffGamma_of_residualGapBridge
      hgap

end

end UniqueGames.ConstantRegime
