import UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryDeviation
import UniqueGames.ConstantRegime.Coordinates.Inactive.QuarticIm
import UniqueGames.ConstantRegime.Coordinates.Quadratic.QLinked

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.QuarticImAveraged

Averaged reduction of the `q`-linked weighted base-deviation theorem to two subterms:

* the quartic discrete-evaluation term;
* the weighted discrete imaginary-mass term.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Three times the quartic discrete evaluation plus the weighted imaginary mass. -/
def longCodePaperCoordinateInactiveBaseDeviationQuarticImUpperIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  3 *
    longCodePaperCoordinateInactiveBaseDeviationQuarticEvalIntegrand
      (q := q) (R := R) γ d k h x yr +
    longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
      (q := q) (R := R) γ d k h x yr

theorem avg_integral_longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_le_quarticImUpper
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (hupper_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            longCodePaperCoordinateInactiveBaseDeviationQuarticImUpperIntegrand
              (q := q) (R := R) γ d k h x yr)
          (Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) :
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)))
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R k → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationQuarticImUpperIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) := by
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1)
  refine Slice.avg_le_avg_of_mono ?_
  intro x _
  exact MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun yr =>
      longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_nonneg
        (q := q) (R := R) γ d k h x yr))
    (hupper_int x)
    (Filter.Eventually.of_forall (fun yr =>
      longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_le_three_mul_quarticEval_add_discreteImMass
        (q := q) (R := R) γ d k h x yr))

/-- Integrability of the quartic-plus-imaginary-mass upper integrand under the stated
`q`-linked parameter restrictions. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationQuarticImInactiveIntegrableConcreteQLinkedLam
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 → lam / Real.sqrt 3 < 1 / (q : ℝ) →
      ∀ i : Fin R,
        ∀ x : LongCodePoint q R,
          Integrable
            (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
              longCodePaperCoordinateInactiveBaseDeviationQuarticImUpperIntegrand
                (q := q) (R := R) γ d i h x yr)
            (Measure.pi
              (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))

/-- Combined averaged bound for the quartic-plus-imaginary-mass integrand. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationQuarticImInactiveBoundConcreteQLinkedLam
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationQuarticImInactiveIntegrableConcreteQLinkedLam q ∧
    ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
      0 < γ →
      γ < 1 →
      0 < τ →
      τ < 1 / 2 →
      ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
        (∀ x, 0 ≤ h x) →
        (∀ x, h x ≤ 1) →
        longCodeMean h = 1 / q →
        (∀ i : Fin R,
          longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
        ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 → lam / Real.sqrt 3 < 1 / (q : ℝ) →
        ∀ i : Fin R,
          Probability.avg (fun x : LongCodePoint q R =>
            ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
              longCodePaperCoordinateInactiveBaseDeviationQuarticImUpperIntegrand
                (q := q) (R := R) γ d i h x yr
              ∂(Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
            ≤
          (1 / (q : ℝ) - lam / Real.sqrt 3) ^ (2 : ℕ) *
            (((1 : ℝ) / 6) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

theorem mooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam_of_quarticIm
    {q : ℕ} [NeZero q]
    (hintcorr :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hdev_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveIntegrableConcreteQLinkedLam q)
    (hquarticIm :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationQuarticImInactiveBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam q := by
  rcases hquarticIm with ⟨hupper_int, hupper⟩
  refine ⟨hintcorr, hdev_int, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  have hupper_i :=
    hupper γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
          (q := q) (R := R) γ d i h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationQuarticImUpperIntegrand
          (q := q) (R := R) γ d i h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) := by
          exact
            avg_integral_longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_le_quarticImUpper
              (q := q) (R := R) γ d i h
              (hupper_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter
                hlam_gap i)
    _ ≤
    (1 / (q : ℝ) - lam / Real.sqrt 3) ^ (2 : ℕ) *
      (((1 : ℝ) / 6) *
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := hupper_i

end

end UniqueGames.ConstantRegime
