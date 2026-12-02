import UniqueGames.LongCodeMOO.Coordinates.Join23
import UniqueGames.ConstantRegime.Coordinates.Active.QuadraticGap

/-!
# UniqueGames.ConstantRegime.Coordinates.Quadratic.Reduction

Conditional quadratic reduction from the exact corrected-gap majorant to the corrected mass
term `|ζ''(B)| * V`.

An averaged bound on the corrected mass for the explicit-`ζ` family, together with the stated
integrability assumptions, implies the quadratic-gap bound. The weighted estimate is an input
to this reduction, not a conclusion proved here.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Cleaner corrected quadratic mass term: the active norm-square mass weighted by the absolute
second derivative at the concrete base point. -/
def longCodePaperCoordinateCorrectedQuadraticMassIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  |iteratedDeriv 2 Ψ
      (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z)| *
    longCodePaperCoordinateActiveLabelNormSqMass
      (q := q) (R := R) γ d k h x z

theorem longCodePaperCoordinateActiveLabelImSqMass_le_activeLabelNormSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateActiveLabelImSqMass
        (q := q) (R := R) γ d k h x z
      ≤
    longCodePaperCoordinateActiveLabelNormSqMass
      (q := q) (R := R) γ d k h x z := by
  have hsum_nonneg :
      0 ≤ ∑ a : LongCodePaperGaussianLabel q,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ) := by
    refine Finset.sum_nonneg ?_
    intro a _
    exact sq_nonneg _
  have hmass :=
    sum_sq_longCodePaperCoordinateGaussianLabelCoeff_add_imSqMass_eq_sum_normSq
      (q := q) (R := R) γ d k h x z
  have hmass' :
      ∑ a : LongCodePaperGaussianLabel q,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ) +
        longCodePaperCoordinateActiveLabelImSqMass
          (q := q) (R := R) γ d k h x z
        =
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d k h x z := by
    simpa [longCodePaperCoordinateActiveLabelNormSqMass] using hmass
  linarith

theorem longCodePaperCoordinateActiveDiscreteImSqMass_le_activeLabelNormSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateActiveDiscreteImSqMass
        (q := q) (R := R) γ d k h x z
      ≤
    longCodePaperCoordinateActiveLabelNormSqMass
      (q := q) (R := R) γ d k h x z := by
  have havg_nonneg :
      0 ≤ Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperCoordinateDiscreteBlock
          (q := q) (R := R) γ d k h
          (Function.update x k a) z) ^ (2 : ℕ)) := by
    exact Probability.avg_nonneg fun a => sq_nonneg _
  have hmass :=
    avg_sq_longCodePaperCoordinateDiscreteBlock_update_add_activeDiscreteImSqMass_eq_activeLabelNormSqMass
      (q := q) (R := R) γ d k h x z
  linarith

theorem longCodePaperCoordinateQuadraticGapMajorant_le_correctedQuadraticMassIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateQuadraticGapMajorant
        (q := q) (R := R) γ d k h Ψ x z
      ≤
    longCodePaperCoordinateCorrectedQuadraticMassIntegrand
      (q := q) (R := R) γ d k h Ψ x z := by
  let t :=
    iteratedDeriv 2 Ψ
      (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z)
  let Ilabel :=
    longCodePaperCoordinateActiveLabelImSqMass
      (q := q) (R := R) γ d k h x z
  let Idisc :=
    longCodePaperCoordinateActiveDiscreteImSqMass
      (q := q) (R := R) γ d k h x z
  let V :=
    longCodePaperCoordinateActiveLabelNormSqMass
      (q := q) (R := R) γ d k h x z
  have hlabel : Ilabel ≤ V := by
    dsimp [Ilabel, V]
    exact longCodePaperCoordinateActiveLabelImSqMass_le_activeLabelNormSqMass
      (q := q) (R := R) γ d k h x z
  have hdisc : Idisc ≤ V := by
    dsimp [Idisc, V]
    exact longCodePaperCoordinateActiveDiscreteImSqMass_le_activeLabelNormSqMass
      (q := q) (R := R) γ d k h x z
  have hsum : Ilabel + Idisc ≤ V + V := add_le_add hlabel hdisc
  have habs_nonneg : 0 ≤ |t / 2| := abs_nonneg _
  calc
    longCodePaperCoordinateQuadraticGapMajorant
        (q := q) (R := R) γ d k h Ψ x z
      = |t / 2| * (Ilabel + Idisc) := by
          simp [longCodePaperCoordinateQuadraticGapMajorant, t, Ilabel, Idisc]
    _ ≤ |t / 2| * (V + V) := by
          exact mul_le_mul_of_nonneg_left hsum habs_nonneg
    _ = |t| * V := by
          rw [show V + V = 2 * V by ring]
          rw [abs_div, abs_of_pos (by positivity : 0 < (2 : ℝ))]
          ring
    _ =
      longCodePaperCoordinateCorrectedQuadraticMassIntegrand
        (q := q) (R := R) γ d k h Ψ x z := by
          simp [longCodePaperCoordinateCorrectedQuadraticMassIntegrand, t, V]

/-- Pointwise integrability package for the corrected weighted mass route. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrable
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
      ∀ lam : ℝ, 0 < lam →
      ∀ M : ℝ,
        MooUniformThirdDerivBound (mooExplicitZetaWitness lam) M →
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

/-- Averaged bound on the corrected mass `|ζ''(B)| * V`, together with the pointwise
integrability assumptions needed to deduce the quadratic-gap bound. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundDirect
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrable q ∧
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
        ∀ lam : ℝ, 0 < lam →
        ∀ M : ℝ,
          MooUniformThirdDerivBound (mooExplicitZetaWitness lam) M →
          ∀ i : Fin R,
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  longCodePaperCoordinateCorrectedQuadraticMassIntegrand
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z))
              ≤
            M * ((1 : ℝ) / 6) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem mooUniformQaryPaperCoordinateExplicitZetaQuadraticMajorantBoundDirect_of_weightedCorrectedMassBound
    {q : ℕ} [NeZero q]
    (hweight :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundDirect q) :
    MooUniformQaryPaperCoordinateExplicitZetaQuadraticMajorantBoundDirect q := by
  rcases hweight with ⟨hintcorr, hweight⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam M hC3 i hint
  have hintcorr_i :=
    hintcorr γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam M hC3 i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateQuadraticGapMajorant
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z))
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x _
          rcases hintcorr_i x with ⟨_, _, hmajor_int, hweight_int⟩
          exact gaussianMean_mono_of_integrable _ hmajor_int hweight_int
            (fun z =>
              longCodePaperCoordinateQuadraticGapMajorant_le_correctedQuadraticMassIntegrand
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z)
    _ ≤
      M * ((1 : ℝ) / 6) *
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          exact hweight γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf
            lam hlam M hC3 i

theorem mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect_of_weightedCorrectedMassBound
    {q : ℕ} [NeZero q]
    (hweight :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundDirect q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect q := by
  rcases hweight with ⟨hint, hweight'⟩
  have hmajorInt :
      MooUniformQaryPaperCoordinateExplicitZetaQuadraticMajorantIntegrable q := by
    intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam M hC3 i x
    rcases hint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam M hC3 i x with
      ⟨hdisc_int, hold_int, hmajor_int, _⟩
    exact ⟨hdisc_int, hold_int, hmajor_int⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam M hC3 i
  exact
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundDirect_of_quadraticMajorantBound
      (q := q)
      (mooUniformQaryPaperCoordinateExplicitZetaQuadraticMajorantBoundDirect_of_weightedCorrectedMassBound
        (q := q) ⟨hint, hweight'⟩)
      hmajorInt
      γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam M hC3 i

end

end UniqueGames.ConstantRegime
