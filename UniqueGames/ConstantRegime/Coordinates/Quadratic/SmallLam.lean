import UniqueGames.ConstantRegime.LongCodeMOO.Soundness.HonestSmallLam
import UniqueGames.ConstantRegime.Coordinates.Quadratic.Reduction

/-!
# UniqueGames.ConstantRegime.Coordinates.Quadratic.SmallLam

Specialized Route B quadratic reduction at the concrete explicit-`zeta` derivative scale
`40 * sqrt 3 / λ`, restricted to the small-`lam` regime `0 < lam ≤ 1 / 4`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Pointwise integrability hypotheses for the small-`lam` concrete explicit-`zeta`
quadratic route. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam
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
      ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 →
      ∀ i : Fin R,
        ∀ x : LongCodePoint q R,
          Integrable
            (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
              longCodePaperCoordinateDiscreteQuadraticApprox
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
            (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) ∧
          Integrable
            (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
              longCodePaperCoordinateOldGaussianQuadraticIntegrand
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
            (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) ∧
          Integrable
            (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
              longCodePaperCoordinateQuadraticGapMajorant
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
            (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) ∧
          Integrable
            (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
              longCodePaperCoordinateCorrectedQuadraticMassIntegrand
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
            (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))

/-- Honest weighted corrected-mass theorem at the concrete explicit-`zeta` derivative scale in
the mainline small-`lam` regime. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteSmallLamDirect
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q ∧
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
        ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 →
        ∀ i : Fin R,
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperGaussianDim q R)
              (fun z =>
                longCodePaperCoordinateCorrectedQuadraticMassIntegrand
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z))
            ≤
          (mooExplicitZetaWitnessThirdDerivConst / lam) *
            ((1 : ℝ) / 6) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

/-- Route B quadratic-gap input at the concrete explicit-`zeta` derivative scale in the
mainline small-`lam` regime. -/
def MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteSmallLamDirect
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
      ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 →
      ∀ i : Fin R,
        Probability.avg (fun x : LongCodePoint q R =>
          |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
            longCodePaperCoordinateGaussianQuadraticApprox
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|)
          ≤
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          ((1 : ℝ) / 6) *
            (8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteSmallLamDirect_of_weightedCorrectedMassBound
    {q : ℕ} [NeZero q]
    (hweight :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteSmallLamDirect q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteSmallLamDirect q := by
  rcases hweight with ⟨hintcorr, hweight⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter i
  have hintcorr_i :=
    hintcorr γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
        longCodePaperCoordinateGaussianQuadraticApprox
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x|)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x _
          rcases hintcorr_i x with ⟨hdisc_int, hold_int, hmajor_int, hweight_int⟩
          have hmajor_pt :
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  longCodePaperCoordinateQuadraticGapMajorant
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
                ≤
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  longCodePaperCoordinateCorrectedQuadraticMassIntegrand
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z) := by
            exact gaussianMean_mono_of_integrable _ hmajor_int hweight_int
              (fun z =>
                longCodePaperCoordinateQuadraticGapMajorant_le_correctedQuadraticMassIntegrand
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
          exact
            le_trans
              (by
                change
                  |longCodePaperCoordinateDiscreteGaussianQuadraticApprox
                      (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x -
                    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                      (fun z =>
                        longCodePaperCoordinateOldGaussianQuadraticIntegrand
                          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)|
                    ≤
                  Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                    (fun z =>
                      longCodePaperCoordinateQuadraticGapMajorant
                        (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
                exact
                  abs_longCodePaperCoordinateDiscreteGaussianQuadraticApprox_sub_gaussianMean_oldGaussianIntegrand_le_quadraticGapMajorant
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x
                    hdisc_int hold_int hmajor_int)
              hmajor_pt
    _ ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 6) *
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          exact
            hweight γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i

end

end UniqueGames.ConstantRegime
