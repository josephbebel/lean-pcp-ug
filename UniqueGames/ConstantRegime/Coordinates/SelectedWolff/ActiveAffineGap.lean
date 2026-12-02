import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveGap
import UniqueGames.ConstantRegime.Coordinates.GaussianResamplingReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.ActiveAffineGap

Rewrite the active Gaussian cube gap as an explicit affine label-linear versus corrected real
Gaussian comparison.

The previous reduction isolated the blocker as a pointwise gap between:

* the old active-label Gaussian cube average, and
* the corrected real active Gaussian cube average.

This file lowers that one step further by expanding the old active-label side using the split
paper-coordinate affine form on the inactive slice.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- The explicit affine-label active cube gap on the inactive slice. -/
def longCodePaperCoordinateInactiveActiveAffineCubeResidualGapIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let A : LongCodePaperGaussianLabel q → ℝ := fun a =>
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d i h a x z0
  let Ar := longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d i h x z0
  (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      |(B - 1 / (q : ℝ)) + ∑ a : LongCodePaperGaussianLabel q, A a * ya a| ^ (3 : ℕ)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) -
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun y =>
        |(B - 1 / (q : ℝ)) +
            longCodePaperRealGaussianBlock (q := q)
              (longCodePaperRealActiveCoeff (q := q) Ar) y| ^ (3 : ℕ))

lemma longCodePaperCoordinateInactiveActiveGaussianCubeResidualGapIntegrand_eq_activeAffineCubeResidualGapIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveActiveGaussianCubeResidualGapIntegrand
        (q := q) (R := R) γ d i h x yr
      =
    longCodePaperCoordinateInactiveActiveAffineCubeResidualGapIntegrand
        (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let A : LongCodePaperGaussianLabel q → ℝ := fun a =>
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d i h a x z0
  let Ar := longCodePaperCoordinateActiveCoeffC (q := q) (R := R) γ d i h x z0
  have hleft :
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)))
        =
      (∫ ya : LongCodePaperGaussianLabel q → ℝ,
        |(B - 1 / (q : ℝ)) + ∑ a : LongCodePaperGaussianLabel q, A a * ya a| ^ (3 : ℕ)
        ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) := by
    refine integral_congr_ae ?_
    filter_upwards with ya
    have hpoint :
        longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d i h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
          =
        B + ∑ a : LongCodePaperGaussianLabel q, A a * ya a := by
      simpa [z0, B, A] using
        (longCodePaperCoordinateGaussianPointwise_splitAssemble_eq
          (q := q) (R := R) γ d i h
          id
          x ya yr)
    unfold longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
    rw [hpoint]
    simp [sub_eq_add_neg, add_assoc, add_comm]
  unfold longCodePaperCoordinateInactiveActiveGaussianCubeResidualGapIntegrand
  unfold longCodePaperCoordinateInactiveActiveAffineCubeResidualGapIntegrand
  rw [hleft]

/-- The exact affine active-Gaussian bridge theorem below the raw active Gaussian surface. -/
def MooUniformQaryPaperCoordinateInactiveActiveAffineCubeResidualGapBridgeAtWolffGamma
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
            longCodePaperCoordinateInactiveActiveAffineCubeResidualGapIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr

theorem
    mooUniformQaryPaperCoordinateInactiveActiveGaussianCubeResidualGapBridgeAtWolffGamma_of_activeAffineCubeResidualGapBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveActiveAffineCubeResidualGapBridgeAtWolffGamma q) :
    MooUniformQaryPaperCoordinateInactiveActiveGaussianCubeResidualGapBridgeAtWolffGamma q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i x yr
  rw [longCodePaperCoordinateInactiveActiveGaussianCubeResidualGapIntegrand_eq_activeAffineCubeResidualGapIntegrand
    (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr]
  exact hgap d τ hτ0 hτ1 h hh0 hh1 hmean hinf i x yr

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_activeAffineCubeResidualGapBridge
    {q : ℕ} [NeZero q]
    (hgap :
      MooUniformQaryPaperCoordinateInactiveActiveAffineCubeResidualGapBridgeAtWolffGamma q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma
      q := by
  apply
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_activeGaussianCubeResidualGapBridge
  exact
    mooUniformQaryPaperCoordinateInactiveActiveGaussianCubeResidualGapBridgeAtWolffGamma_of_activeAffineCubeResidualGapBridge
      hgap

end

end UniqueGames.ConstantRegime
