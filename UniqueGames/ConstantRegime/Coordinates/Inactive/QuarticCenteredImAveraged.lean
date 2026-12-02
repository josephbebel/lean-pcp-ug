import UniqueGames.ConstantRegime.Coordinates.Inactive.QuarticCentered
import UniqueGames.ConstantRegime.Coordinates.Quadratic.QLinked

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.QuarticCenteredImAveraged

Sharper averaged reduction of the `q`-linked weighted base-deviation theorem.

The full quartic discrete evaluation contains the pure base term
`((B - 1 / q)^4) / 6`, which is unrelated to the active coordinate `i`.
Subtracting that term gives the upper integrand

`3 * (QuarticEval - QuarticBase) + DiscreteImMass`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- The centered-quartic-plus-imaginary-mass upper integrand. -/
def longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredImUpperIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R k → ℝ) : ℝ :=
  3 *
    longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredIntegrand
      (q := q) (R := R) γ d k h x yr +
    longCodePaperCoordinateInactiveBaseDeviationDiscreteImMassIntegrand
      (q := q) (R := R) γ d k h x yr

theorem avg_integral_longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_le_quarticCenteredImUpper
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (hupper_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun yr : longCodePaperGaussianInactiveIndex q R k → ℝ =>
            longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredImUpperIntegrand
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
        longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredImUpperIntegrand
          (q := q) (R := R) γ d k h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R k => gaussianReal 0 1))) := by
  refine Slice.avg_le_avg_of_mono ?_
  intro x _
  exact MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun yr =>
      longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_nonneg
        (q := q) (R := R) γ d k h x yr))
    (hupper_int x)
    (Filter.Eventually.of_forall (fun yr =>
      longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_le_three_mul_quarticCentered_add_discreteImMass
        (q := q) (R := R) γ d k h x yr))

/-- Integrability of the centered-quartic-plus-imaginary-mass upper integrand under the
stated `q`-linked parameter restrictions. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationQuarticCenteredImInactiveIntegrableConcreteQLinkedLam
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
              longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredImUpperIntegrand
                (q := q) (R := R) γ d i h x yr)
            (Measure.pi
              (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))

/-- Combined averaged bound for the centered-quartic-plus-imaginary-mass integrand. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationQuarticCenteredImInactiveBoundConcreteQLinkedLam
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationQuarticCenteredImInactiveIntegrableConcreteQLinkedLam q ∧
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
              longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredImUpperIntegrand
                (q := q) (R := R) γ d i h x yr
              ∂(Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
            ≤
          (1 / (q : ℝ) - lam / Real.sqrt 3) ^ (2 : ℕ) *
            (((1 : ℝ) / 6) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

theorem mooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam_of_quarticCenteredIm
    {q : ℕ} [NeZero q]
    (hintcorr :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hdev_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveIntegrableConcreteQLinkedLam q)
    (hquarticCenteredIm :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationQuarticCenteredImInactiveBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam q := by
  rcases hquarticCenteredIm with ⟨hupper_int, hupper⟩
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
        longCodePaperCoordinateInactiveBaseDeviationQuarticCenteredImUpperIntegrand
          (q := q) (R := R) γ d i h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) := by
          exact
            avg_integral_longCodePaperCoordinateInactiveBaseDeviationMassIntegrand_le_quarticCenteredImUpper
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
