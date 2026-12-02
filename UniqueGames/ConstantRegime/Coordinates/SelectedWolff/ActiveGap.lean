import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ResidualGap
import UniqueGames.ConstantRegime.Coordinates.Active.GaussianEval

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveGap

Rewrite the centered residual gap as the raw active-Gaussian bridge discrepancy.

The previous reduction exposed the exact pointwise gap

`full centered increment - corrected real centered increment`.

This file removes the common-part subtraction entirely: the same quantity is exactly the
difference between the old active-label Gaussian cube average and the corrected real active
Gaussian cube average on the inactive slice.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- The raw active-Gaussian cube gap on the inactive slice:
old label-Gaussian cube average minus corrected real active-Gaussian cube average. -/
def longCodePaperCoordinateInactiveActiveGaussianCubeResidualGapIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let A := longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d i h x z0
  (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
        (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) -
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y =>
        |(B - 1 / (q : ℝ)) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealActiveCoeff (q := q) A) y| ^ (3 : ℕ))

lemma longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand_eq_activeGaussianCubeResidualGapIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand
        (q := q) (R := R) γ d i h x yr
      =
    longCodePaperCoordinateInactiveActiveGaussianCubeResidualGapIntegrand
        (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let A := longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d i h x z0
  have hsplit :=
    longCodePaperCoordinateRealGaussianEval_split_activeCoeff
      (q := q) (R := R) γ d i h
      (fun t : ℝ => |t - 1 / (q : ℝ)| ^ (3 : ℕ))
      x yr
  have hsplit' :
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun y =>
            (fun t : ℝ => |t - 1 / (q : ℝ)| ^ (3 : ℕ))
              (longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0 +
                longCodePaperRealGaussianBlock (q := q)
                  (longCodePaperCoordinateDiscreteRealCoeff
                    (q := q) (R := R) γ d i h x z0) y))
        =
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
          (fun y =>
            |(B - 1 / (q : ℝ)) +
                longCodePaperRealGaussianBlock (q := q)
                  (longCodePaperRealActiveCoeff (q := q) A) y| ^ (3 : ℕ)) := by
    simpa [z0, B, A, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsplit
  unfold longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand
  unfold longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
  unfold longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
  unfold longCodePaperCoordinateInactiveActiveGaussianCubeResidualGapIntegrand
  unfold longCodePaperCoordinateRealGaussianEval
  rw [hsplit']
  simp [z0, B, A]

/-- The exact active-Gaussian bridge theorem below the centered-gap surface. -/
def MooUniformQaryPaperCoordinateInactiveActiveGaussianCubeResidualGapBridgeAtWolffGamma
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
            longCodePaperCoordinateInactiveActiveGaussianCubeResidualGapIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapBridgeAtWolffGamma_of_activeGaussianCubeResidualGapBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveActiveGaussianCubeResidualGapBridgeAtWolffGamma q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapBridgeAtWolffGamma
      q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i x yr
  rw [longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapIntegrand_eq_activeGaussianCubeResidualGapIntegrand
    (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr]
  exact hgap d τ hτ0 hτ1 h hh0 hh1 hmean hinf i x yr

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_activeGaussianCubeResidualGapBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveActiveGaussianCubeResidualGapBridgeAtWolffGamma q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma
      q := by
  apply
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_residualGapBridge
  exact
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualGapBridgeAtWolffGamma_of_activeGaussianCubeResidualGapBridge
      hgap

end

end UniqueGames.ConstantRegime
