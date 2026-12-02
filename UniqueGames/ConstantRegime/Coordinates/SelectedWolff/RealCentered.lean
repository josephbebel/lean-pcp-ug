import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Centered
import UniqueGames.ConstantRegime.RealChain.Ensemble.Averaged
import UniqueGames.ConstantRegime.RealChain.Gaussian.CenteredCubeLower

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.RealCentered

Lower the current centered quadratic local theorem to the corrected real square-mass surface.

The proved analytic content is the corrected real-chain centered cube lower bound on the inactive
slice. What remains open is not that real inequality, but the residual bridge from the corrected
real square mass to the full active label `normSq` mass still used by the current paper-coordinate
weighted integrand.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Corrected real weighted inactive integrand on the zero-active slice. -/
def longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
      (q := q) (R := R) γ d i h x yr *
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff
        (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr) u) ^ (2 : ℕ)

/-- Residual inactive weighted integrand: the exact gap between the current label-mass surface and
the corrected real square-mass surface. -/
def longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
      (q := q) (R := R) γ d i h x yr -
    longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
      (q := q) (R := R) γ d i h x yr

/-- Centered cube increment for the corrected real active Gaussian model on the inactive slice. -/
def longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  longCodePaperCoordinateRealGaussianEval
      (q := q) (R := R) γ d i h
      (fun t : ℝ => |t - 1 / (q : ℝ)| ^ (3 : ℕ))
      x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr) -
    longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
      (q := q) (R := R) γ d i h x yr

lemma longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand_eq_real_add_residual
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
        (q := q) (R := R) γ d i h x yr
      =
    longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
        (q := q) (R := R) γ d i h x yr +
      longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
        (q := q) (R := R) γ d i h x yr := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
  ring

lemma longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    0 ≤ longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
      (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  have hbase_nonneg :
      0 ≤ longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := q) (R := R) γ d i h x yr := by
    exact longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
      (q := q) (R := R) γ d i h x yr
  have hsq_le :
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff
          (q := q) (R := R) γ d i h x z0 u) ^ (2 : ℕ)
        ≤
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d i h x z0 := by
    exact sum_sq_longCodePaperCoordinateDiscreteRealCoeff_le_activeLabelNormSqMass
      (q := q) (R := R) γ d i h x z0
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
  have hdiff :
      0 ≤
        longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d i h x z0 -
        ∑ u : LongCodePaperRealCoord q,
          (longCodePaperCoordinateDiscreteRealCoeff
            (q := q) (R := R) γ d i h x z0 u) ^ (2 : ℕ) := by
    linarith
  have hrew :
      longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
          (q := q) (R := R) γ d i h x yr *
        longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d i h x z0 -
        longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
          (q := q) (R := R) γ d i h x yr *
        ∑ u : LongCodePaperRealCoord q,
          (longCodePaperCoordinateDiscreteRealCoeff
            (q := q) (R := R) γ d i h x z0 u) ^ (2 : ℕ)
      =
      longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
          (q := q) (R := R) γ d i h x yr *
        (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h x z0 -
          ∑ u : LongCodePaperRealCoord q,
            (longCodePaperCoordinateDiscreteRealCoeff
              (q := q) (R := R) γ d i h x z0 u) ^ (2 : ℕ)) := by
    ring
  rw [hrew]
  exact mul_nonneg hbase_nonneg hdiff

lemma three_mul_longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    3 *
        longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
          (q := q) (R := R) γ d i h x yr
      ≤
    longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
      (q := q) (R := R) γ d i h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr
  let B :=
    longCodePaperCoordinateBase (q := q) (R := R) γ d i h x z0
  let c :=
    longCodePaperCoordinateDiscreteRealCoeff (q := q) (R := R) γ d i h x z0
  have hgauss :=
    gaussianMean_abs_const_add_longCodePaperRealGaussianBlock_pow_three_ge_abs_cube_add_three_mul_sq
      (q := q) (a0 := B - 1 / (q : ℝ)) c
  have hleft :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
            (q := q) (R := R) γ d i h x yr
        =
      3 * |B - 1 / (q : ℝ)| *
        (∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ)) := by
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
    simp [z0, B, c]
    ring
  have hright :
      longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
          (q := q) (R := R) γ d i h x yr
        =
      Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
        (fun y =>
          |(B - 1 / (q : ℝ)) + longCodePaperRealGaussianBlock (q := q) c y| ^ (3 : ℕ)) -
        |B - 1 / (q : ℝ)| ^ (3 : ℕ) := by
    unfold longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
    unfold longCodePaperCoordinateRealGaussianEval
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
    simp [z0, B, c]
    congr 1 with y
    ring_nf
  rw [hleft, hright]
  linarith

/-- The exact residual local bridge still needed below the current centered quadratic surface. -/
def MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualBridgeAtWolffGamma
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
            longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr +
              3 *
                longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ≤
            longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma_of_residualBridge
    {q : ℕ} [NeZero q]
    (hbridge :
      MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementResidualBridgeAtWolffGamma
        q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i x yr
  have hreal :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ≤
      longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    exact three_mul_longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand_le
      (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
  have hres :
      longCodePaperCoordinateInactiveRealCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr +
        3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ≤
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    exact hbridge d τ hτ0 hτ1 h hh0 hh1 hmean hinf i x yr
  have hsplit :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        =
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationRealWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr +
        3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationResidualWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    rw [longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand_eq_real_add_residual
      (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr]
    ring
  rw [hsplit]
  linarith

end

end UniqueGames.ConstantRegime
