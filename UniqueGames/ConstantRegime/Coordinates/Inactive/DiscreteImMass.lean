import UniqueGames.ConstantRegime.Coordinates.Inactive.BaseDeviationDecomposition
import UniqueGames.ConstantRegime.Coordinates.Quadratic.Reduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.DiscreteImMass

Weighted reduction for the discrete imaginary-mass part of the inactive-slice base-deviation
frontier.

The decomposition file isolates the weighted discrete imaginary-mass term

`((B_i - 1 / q)^2) * I_i^{disc}`.

This file records the direct pointwise domination by the full weighted base-deviation mass
`((B_i - 1 / q)^2) * V_i`, using the already-proved local inequality
`I_i^{disc} ≤ V_i`. So the imaginary-mass term is not a separate higher-level frontier; it is
already subordinate to the same weighted inactive-slice mass theorem.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

lemma longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    0 ≤
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
        (q := q) (R := R) γ d k h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  have hsq_nonneg : 0 ≤ (B - 1 / (q : ℝ)) ^ (2 : ℕ) := by positivity
  have him_nonneg :
      0 ≤ longCodePaperCoordinateActiveDiscreteImSqMass
        (q := q) (R := R) γ d k h x z0 := by
    exact longCodePaperCoordinateActiveDiscreteImSqMass_nonneg
      (q := q) (R := R) γ d k h x z0
  unfold longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
  dsimp [z0, B]
  exact mul_nonneg hsq_nonneg him_nonneg

theorem longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand_le_baseDeviationMassIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
        (q := q) (R := R) γ d k h x yr
      ≤
    longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
      (q := q) (R := R) γ d k h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  have hsq_nonneg : 0 ≤ (B - 1 / (q : ℝ)) ^ (2 : ℕ) := by positivity
  have him_le :
      longCodePaperCoordinateActiveDiscreteImSqMass
          (q := q) (R := R) γ d k h x z0
        ≤
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d k h x z0 := by
    exact longCodePaperCoordinateActiveDiscreteImSqMass_le_activeLabelNormSqMass
      (q := q) (R := R) γ d k h x z0
  unfold longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
  unfold longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
  dsimp [z0, B]
  exact mul_le_mul_of_nonneg_left him_le hsq_nonneg

theorem avg_integral_longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand_le_baseDeviationMass
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (hdev_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
              (q := q) (R := R) γ d k h x yr)
          (Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) :
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)))
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) := by
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)
  refine Slice.avg_le_avg_of_mono ?_
  intro x _
  exact MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun yr =>
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand_nonneg
        (q := q) (R := R) γ d k h x yr))
    (hdev_int x)
    (Filter.Eventually.of_forall (fun yr =>
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand_le_baseDeviationMassIntegrand
        (q := q) (R := R) γ d k h x yr))

end

end UniqueGames.ConstantRegime
