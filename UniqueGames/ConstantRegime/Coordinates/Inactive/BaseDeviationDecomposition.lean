import UniqueGames.ConstantRegime.Coordinates.Active.QuadraticGap
import UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryDeviation

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.BaseDeviationDecomposition

Exact decomposition of the inactive-slice weighted base-deviation mass.

The current q-linked quadratic frontier is the inactive-slice integral of

`((B_i(x, y_r) - 1 / q)^2) * V_i(x, y_r)`,

where `V_i` is the corrected active label square mass. This file records the exact pointwise
identity behind that quantity:

* a weighted real second moment coming from the real part of the discrete active block;
* a weighted discrete imaginary-mass correction.

So the remaining theorem is not a boundary-probability estimate. It is the control of these two
weighted inactive-slice terms.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- The real-part contribution to the weighted inactive-slice base-deviation mass. -/
def longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  (B - 1 / (q : ℝ)) ^ (2 : ℕ) *
    Probability.avg (fun a : LongCodeValue q =>
      (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z0) ^ (2 : ℕ))

/-- The discrete imaginary-mass contribution to the weighted inactive-slice base-deviation
mass. -/
def longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  (B - 1 / (q : ℝ)) ^ (2 : ℕ) *
    longCodePaperCoordinateActiveDiscreteImSqMass (q := q) (R := R) γ d k h x z0

theorem longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_eq_realSecondMoment_add_discreteImMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
        (q := q) (R := R) γ d k h x yr
      =
    longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr +
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
        (q := q) (R := R) γ d k h x yr := by
  let z0 :=
    longCodePaperGaussianSplitAssemble (q := q) (R := R) k (fun _ => 0) yr
  let B := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z0
  have hmass :
      longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d k h x z0
        =
      Probability.avg (fun a : LongCodeValue q =>
          (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
            (Function.update x k a) z0) ^ (2 : ℕ)) +
        longCodePaperCoordinateActiveDiscreteImSqMass
          (q := q) (R := R) γ d k h x z0 := by
    symm
    exact avg_sq_longCodePaperCoordinateDiscreteBlock_update_add_activeDiscreteImSqMass_eq_activeLabelNormSqMass
      (q := q) (R := R) γ d k h x z0
  unfold longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
  unfold longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
  unfold longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
  dsimp [z0, B]
  rw [hmass]
  ring

theorem integral_longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_eq_realSecondMoment_add_discreteImMass
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (hreal_int :
      Integrable
        (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
          longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
            (q := q) (R := R) γ d k h x yr)
        (Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)))
    (himag_int :
      Integrable
        (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
          longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
            (q := q) (R := R) γ d k h x yr)
        (Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) :
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
        (q := q) (R := R) γ d k h x yr
      ∂(Measure.pi
        (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))
      =
    (∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr
      ∂(Measure.pi
        (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) +
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
        (q := q) (R := R) γ d k h x yr
      ∂(Measure.pi
        (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)) := by
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)
  calc
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
        (q := q) (R := R) γ d k h x yr
      ∂μr
      =
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      (longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
          (q := q) (R := R) γ d k h x yr +
        longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
          (q := q) (R := R) γ d k h x yr)
      ∂μr := by
        refine integral_congr_ae ?_
        filter_upwards with yr
        exact
          longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_eq_realSecondMoment_add_discreteImMass
            (q := q) (R := R) γ d k h x yr
    _ =
    (∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
        (q := q) (R := R) γ d k h x yr
      ∂μr) +
    ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
      longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
        (q := q) (R := R) γ d k h x yr
      ∂μr := by
        rw [MeasureTheory.integral_add hreal_int himag_int]

theorem avg_integral_longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_eq_realSecondMoment_add_discreteImMass
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (hreal_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
              (q := q) (R := R) γ d k h x yr)
          (Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)))
    (himag_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
              (q := q) (R := R) γ d k h x yr)
          (Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) :
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) +
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) := by
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      (∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) +
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        exact
          integral_longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_eq_realSecondMoment_add_discreteImMass
            (q := q) (R := R) γ d k h x (hreal_int x) (himag_int x)
    _ =
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationRealSecondMomentIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) +
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) := by
        rw [Probability.avg_add]

end

end UniqueGames.ConstantRegime
