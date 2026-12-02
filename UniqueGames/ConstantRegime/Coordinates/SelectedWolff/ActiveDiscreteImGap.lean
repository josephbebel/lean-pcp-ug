import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveAffineGap
import UniqueGames.ConstantRegime.Coordinates.Active.QuadraticGap

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveDiscreteImGap

Lower the current affine active-gap blocker to the exact discrete active imaginary-mass surface.

The previous file rewrote the residual centered bridge as the gap between:

* the explicit affine label-linear Gaussian cube average, and
* the corrected real active Gaussian cube average.

But the weighted term on the left is still written as an abstract residual

`|B - 1 / q| * (V - ∑ d_u^2)`.

This file identifies that residual exactly with the discrete active imaginary second mass
`I_disc`, so the remaining blocker is the pointwise affine-gap lower bound

`3 * |B - 1 / q| * I_disc ≤ affineGap`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Exact discrete active imaginary-mass surface below the selected Wolff-`γ` quadratic route. -/
def longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
      (q := q) (R := R) γ d i h x yr *
    longCodePaperCoordinateActiveDiscreteImSqMass
      (q := q) (R := R) γ d i h x z0

lemma longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    0 ≤ longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
      (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  have hbase_nonneg :
      0 ≤ longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := q) (R := R) γ d i h x yr := by
    exact longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
      (q := q) (R := R) γ d i h x yr
  have him_nonneg :
      0 ≤ longCodePaperCoordinateActiveDiscreteImSqMass
        (q := q) (R := R) γ d i h x z0 := by
    exact longCodePaperCoordinateActiveDiscreteImSqMass_nonneg
      (q := q) (R := R) γ d i h x z0
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
  dsimp [z0]
  exact mul_nonneg hbase_nonneg him_nonneg

lemma longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand_eq_discreteImWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
        (q := q) (R := R) γ d i h x yr
      =
    longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
        (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  have hmass :
      ∑ u : LongCodePaperRealCoord q,
          (longCodePaperCoordinateDiscreteRealCoeff
            (q := q) (R := R) γ d i h x z0 u) ^ (2 : ℕ) +
        longCodePaperCoordinateActiveDiscreteImSqMass
          (q := q) (R := R) γ d i h x z0
        =
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d i h x z0 := by
    calc
      ∑ u : LongCodePaperRealCoord q,
          (longCodePaperCoordinateDiscreteRealCoeff
            (q := q) (R := R) γ d i h x z0 u) ^ (2 : ℕ) +
        longCodePaperCoordinateActiveDiscreteImSqMass
          (q := q) (R := R) γ d i h x z0
        =
      Probability.avg (fun a : LongCodeValue q =>
          (longCodePaperCoordinateDiscreteBlock
            (q := q) (R := R) γ d i h (Function.update x i a) z0) ^ (2 : ℕ)) +
        longCodePaperCoordinateActiveDiscreteImSqMass
          (q := q) (R := R) γ d i h x z0 := by
            rw [← avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_sum_sq_realCoeff
              (q := q) (R := R) γ d i h x z0]
      _ =
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d i h x z0 := by
          exact
            avg_sq_longCodePaperCoordinateDiscreteBlock_update_add_activeDiscreteImSqMass_eq_activeLabelNormSqMass
              (q := q) (R := R) γ d i h x z0
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
  dsimp [z0]
  rw [← hmass]
  ring

/-- The exact discrete-imaginary-mass bridge below the affine active-gap surface. -/
def MooUniformQaryPaperCoordinateInactiveActiveAffineCubeDiscreteImBridgeAtWolffGamma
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
                longCodePaperCoordinateInactiveBaseAbsDeviationDiscreteImWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ≤
            longCodePaperCoordinateInactiveActiveAffineCubeResidualGapIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr

theorem
    mooUniformQaryPaperCoordinateInactiveActiveAffineCubeResidualGapBridgeAtWolffGamma_of_discreteImBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveActiveAffineCubeDiscreteImBridgeAtWolffGamma q) :
    MooUniformQaryPaperCoordinateInactiveActiveAffineCubeResidualGapBridgeAtWolffGamma q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i x yr
  rw [longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand_eq_discreteImWeightedIntegrand
    (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr]
  exact hgap d τ hτ0 hτ1 h hh0 hh1 hmean hinf i x yr

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_discreteImBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveActiveAffineCubeDiscreteImBridgeAtWolffGamma q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma
      q := by
  apply
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_activeAffineCubeResidualGapBridge
  exact
    mooUniformQaryPaperCoordinateInactiveActiveAffineCubeResidualGapBridgeAtWolffGamma_of_discreteImBridge
      hgap

end

end UniqueGames.ConstantRegime
