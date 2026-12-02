import UniqueGames.ConstantRegime.Coordinates.Inactive.AbsDeviationCubeConditional
import UniqueGames.ConstantRegime.Coordinates.Quadratic.QLinked
import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicWolff

/-!
# UniqueGames.ConstantRegime.Coordinates.Quadratic.Wolff

Fixed-`γ` specialization of the concrete explicit-`zeta` quadratic Route B chain at the
Wolff-aligned smoothing parameter

`γ = mooPaperWolffGamma q = 1 - mooPaperWolffEta q`.

The fixed-`γ` witness/verifier endgame consumes the quadratic theorem at this single
smoothing parameter. This file derives the fixed-`γ` statements from their all-`γ`
counterparts, retaining the stated restrictions on `lam`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Fixed-`γ` full local cube theorem at the Wolff-aligned smoothing parameter. -/
def MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamAtWolffGamma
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
      ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 → lam / Real.sqrt 3 < 1 / (q : ℝ) →
      ∀ i : Fin R,
        (∀ x : LongCodePoint q R,
          Integrable
            (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
              longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x z)
            (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) ∧
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x z))
          ≤
        (((1 : ℝ) / 6) ^ (3 : ℕ)) *
          (Real.sqrt q + 2) ^ (2 : ℕ) *
          (1 / (q : ℝ) - lam / Real.sqrt 3) ^ (3 : ℕ) *
          ((8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

/-- Fixed-`γ` scalar inactive absolute-deviation cube theorem at the Wolff-aligned smoothing
parameter. -/
def MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamAtWolffGamma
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
      ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 → lam / Real.sqrt 3 < 1 / (q : ℝ) →
      ∀ i : Fin R,
        (∀ x : LongCodePoint q R,
          Integrable
            (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
              longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr)
            (Measure.pi
              (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) ∧
        Probability.avg (fun x : LongCodePoint q R =>
          ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
            ∂(Measure.pi
              (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
          ≤
        (((1 : ℝ) / 6) ^ (3 : ℕ)) *
          (Real.sqrt q + 2) ^ (2 : ℕ) *
          (1 / (q : ℝ) - lam / Real.sqrt 3) ^ (3 : ℕ) *
          ((8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

/-- Fixed-`γ` quadratic-gap theorem at the Wolff-aligned smoothing parameter. -/
def MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma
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
      ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 → lam / Real.sqrt 3 < 1 / (q : ℝ) →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) (mooPaperWolffGamma q) d i h (mooExplicitZetaWitness lam) x -
            longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) (mooPaperWolffGamma q) d i h (mooExplicitZetaWitness lam) x|)
          ≤
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          ((1 : ℝ) / 6) *
            (8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem
    mooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamAtWolffGamma_of_general
    {q : ℕ} [NeZero q]
    (hlocal :
      MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamAtWolffGamma q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  simpa using
    hlocal (mooPaperWolffGamma q) d τ
      (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
      hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i

theorem
    mooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamAtWolffGamma_of_general
    {q : ℕ} [NeZero q]
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamAtWolffGamma q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  simpa using
    hdev (mooPaperWolffGamma q) d τ
      (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
      hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i

theorem
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma_of_general
    {q : ℕ} [NeZero q]
    (hquad :
      MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirectAtWolffGamma q := by
  intro d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  simpa using
    hquad (mooPaperWolffGamma q) d τ
      (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
      hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i

end

end UniqueGames.ConstantRegime
