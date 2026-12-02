import UniqueGames.ConstantRegime.Coordinates.Inactive.Reduction
import UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryDeviation

/-!
# UniqueGames.ConstantRegime.Coordinates.Quadratic.QLinked

Conditional quadratic Route B reduction in the `q`-linked small-`lam` regime.

The premise is a weighted inactive-slice base-deviation estimate, retaining the active mass:

`((B_i(x, y_r) - 1 / q)^2) * V_i(x, y_r)`.

The geometric boundary reduction proved elsewhere gives

`1_boundary(B_i) * V_i ≤ gap⁻² * ((B_i - 1 / q)^2) * V_i`,

where `gap = 1 / q - lam / sqrt 3`. With the stated integrability assumptions, this estimate
implies the direct explicit-`ζ` quadratic-gap bound in the `q`-linked-`lam` regime.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Integrability for the weighted inactive-slice base-deviation mass in the
`q`-linked-`lam` regime. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveIntegrableConcreteQLinkedLam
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
              longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
                (q := q) (R := R) γ d i h x yr)
            (Measure.pi
              (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))

/-- The exact remaining quadratic frontier on the honest `q`-linked mainline:
an inactive-slice weighted base-deviation bound with the geometric gap built into the right-hand
side so it composes directly with the boundary reduction. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q ∧
    MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveIntegrableConcreteQLinkedLam q ∧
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
                longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
                  (q := q) (R := R) γ d i h x yr
                ∂(Measure.pi
                  (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
              ≤
            (1 / (q : ℝ) - lam / Real.sqrt 3) ^ (2 : ℕ) *
              (((1 : ℝ) / 6) *
                (8 * Real.sqrt q) ^ d *
                  (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

/-- The weighted corrected-mass theorem on the honest `q`-linked mainline, restricted to the
inactive slice. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLam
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
        ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 → lam / Real.sqrt 3 < 1 / (q : ℝ) →
        ∀ i : Fin R,
          Probability.avg (fun x : LongCodePoint q R =>
            ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
              longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
              ∂(Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
            ≤
          (mooExplicitZetaWitnessThirdDerivConst / lam) *
            ((1 : ℝ) / 6) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

/-- Full-space weighted corrected-mass theorem on the honest `q`-linked mainline. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect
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
        ∀ lam : ℝ, 0 < lam → lam ≤ (1 : ℝ) / 4 → lam / Real.sqrt 3 < 1 / (q : ℝ) →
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

/-- Route B quadratic-gap input on the honest `q`-linked mainline. -/
def MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect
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

theorem mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLam_of_weightedBaseDeviation
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLam q := by
  rcases hdev with ⟨hintcorr, hdev_int, hdev⟩
  refine ⟨hintcorr, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
  let gap : ℝ := 1 / (q : ℝ) - lam / Real.sqrt 3
  let c : ℝ := (mooExplicitZetaWitnessThirdDerivConst / lam) * (1 / gap) ^ (2 : ℕ)
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.2 hlam_gap
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
      dsimp [mooExplicitZetaWitnessThirdDerivConst]
      positivity
    have hconst_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst / lam := by
      exact div_nonneg hthird_nonneg (le_of_lt hlam)
    exact mul_nonneg hconst_nonneg (by positivity)
  have hdev_i :=
    hdev γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
        ∂μr)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        c * longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
              (q := q) (R := R) γ d i h x yr
        ∂μr) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x _
          have hdev_int_x :=
            hdev_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter
              hlam_gap i x
          have hmono :
              ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
                  ≤
                c * longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
                    (q := q) (R := R) γ d i h x yr := by
            intro yr
            have hconst_nonneg :
                0 ≤ mooExplicitZetaWitnessThirdDerivConst / lam := by
              have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
                dsimp [mooExplicitZetaWitnessThirdDerivConst]
                positivity
              exact div_nonneg hthird_nonneg (le_of_lt hlam)
            have hstep1 :
                longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
                  ≤
                (mooExplicitZetaWitnessThirdDerivConst / lam) *
                  longCodePaperCoordinateInactiveBoundaryMassIntegrand
                    (q := q) (R := R) γ d i h lam x yr := by
              exact
                longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_boundaryMass
                  (q := q) (R := R) γ d i h x lam hlam hlam_quarter yr
            have hstep2 :
                longCodePaperCoordinateInactiveBoundaryMassIntegrand
                    (q := q) (R := R) γ d i h lam x yr
                  ≤
                (1 / gap) ^ (2 : ℕ) *
                  longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
                    (q := q) (R := R) γ d i h x yr := by
              simpa [gap] using
                longCodePaperCoordinateInactiveBoundaryMassIntegrand_le_boundaryGapInvSq_mul_baseDeviationMass
                  (q := q) (R := R) hq γ d i h lam hlam_gap x yr
            calc
              longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                  (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
                ≤
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                longCodePaperCoordinateInactiveBoundaryMassIntegrand
                  (q := q) (R := R) γ d i h lam x yr := hstep1
              _ ≤
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                ((1 / gap) ^ (2 : ℕ) *
                  longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
                    (q := q) (R := R) γ d i h x yr) := by
                    gcongr
              _ = c * longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
                    (q := q) (R := R) γ d i h x yr := by
                    dsimp [c]
                    ring
          have hleft_nonneg :
              ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                0 ≤
                  longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                    (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr := by
            intro yr
            unfold longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            unfold longCodePaperCoordinateCorrectedQuadraticMassIntegrand
            exact mul_nonneg (abs_nonneg _)
              (longCodePaperCoordinateActiveLabelNormSqMass_nonneg
                (q := q) (R := R) γ d i h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr))
          exact
            MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall hleft_nonneg)
              (hdev_int_x.const_mul c)
              (Filter.Eventually.of_forall hmono)
    _ = Probability.avg (fun x : LongCodePoint q R =>
      c * ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
          (q := q) (R := R) γ d i h x yr
        ∂μr) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          rw [MeasureTheory.integral_const_mul]
    _ = c *
        Probability.avg (fun x : LongCodePoint q R =>
          ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
              (q := q) (R := R) γ d i h x yr
            ∂μr) := by
          simpa [c] using
            (Probability.avg_const_mul
              (f := fun x : LongCodePoint q R =>
                ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                  longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
                    (q := q) (R := R) γ d i h x yr
                  ∂μr) c)
    _ ≤ c *
        ((1 / (q : ℝ) - lam / Real.sqrt 3) ^ (2 : ℕ) *
          (((1 : ℝ) / 6) *
            (8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))) := by
          gcongr
    _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 6) *
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          let A : ℝ :=
            ((1 : ℝ) / 6) *
              (8 * Real.sqrt q) ^ d *
                (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))
          have hgap_sq : (1 / gap) ^ (2 : ℕ) * gap ^ (2 : ℕ) = 1 := by
            have : (1 / gap) ^ (2 : ℕ) * gap ^ (2 : ℕ) = ((1 / gap) * gap) * ((1 / gap) * gap) := by
              ring
            rw [this]
            field_simp [hgap_pos.ne']
          have hcancel :
              c * gap ^ (2 : ℕ) = mooExplicitZetaWitnessThirdDerivConst / lam := by
            dsimp [c]
            calc
              (mooExplicitZetaWitnessThirdDerivConst / lam) * (1 / gap) ^ (2 : ℕ) * gap ^ (2 : ℕ)
                =
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                ((1 / gap) ^ (2 : ℕ) * gap ^ (2 : ℕ)) := by ring
              _ = (mooExplicitZetaWitnessThirdDerivConst / lam) * 1 := by rw [hgap_sq]
              _ = mooExplicitZetaWitnessThirdDerivConst / lam := by ring
          dsimp [c, gap]
          calc
            c * ((1 / ↑q - lam / √3) ^ (2 : ℕ) * A)
              = (c * gap ^ (2 : ℕ)) * A := by
                  dsimp [gap]
                  ring
            _ = (mooExplicitZetaWitnessThirdDerivConst / lam) * A := by rw [hcancel]
            _ =
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                ((1 : ℝ) / 6) *
                  (8 * Real.sqrt q) ^ d *
                    (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
                  dsimp [A]
                  ring

theorem mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect_of_inactiveBound
    {q : ℕ} [NeZero q]
    (hinactive :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect q := by
  rcases hinactive with ⟨hint, hinactive⟩
  refine ⟨hint, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateCorrectedQuadraticMassIntegrand
            (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x z))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) := by
          refine avg_congr ?_
          intro x
          symm
          have h_int :=
            (hint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i x).2.2.2
          exact
            gaussianMean_longCodePaperCoordinateCorrectedQuadraticMassIntegrand_eq_split_of_integrable
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x h_int |>.symm
    _ ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 6) *
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          exact
            hinactive γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter
              hlam_gap i

theorem mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect_of_weightedCorrectedMassBound
    {q : ℕ} [NeZero q]
    (hweight :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect q := by
  rcases hweight with ⟨hintcorr, hweight⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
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
            hweight γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter
              hlam_gap i

theorem mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect_of_weightedBaseDeviation
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect q := by
  exact
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamDirect_of_weightedCorrectedMassBound
      (mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect_of_inactiveBound
        (mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLam_of_weightedBaseDeviation
          (q := q) hq hdev))

end

end UniqueGames.ConstantRegime
