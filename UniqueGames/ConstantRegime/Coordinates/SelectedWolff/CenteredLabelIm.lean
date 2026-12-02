import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.LabelImGap

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.CenteredLabelIm

Conditional selected-`lam`, fixed-`γ = mooPaperWolffGamma q` reduction using a
label-imaginary correction.

The centered increment only controls the real-label weighted mass. The combined quantity used
to bound the weighted corrected mass is

`centeredIncrement + 3 * labelImWeighted`.

This file proves the conditional reduction from a bound on this combined quantity. The proposed
averaged bound is false at `q = 3`, as shown in
`ConcreteDirectExplicitZetaQuadraticSelectedLamWolffGammaCenteredLabelImObstruction`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Combined local quantity including the label-imaginary correction:
the centered increment plus the explicit imaginary-label weighted term. -/
def longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
      (q := q) (R := R) γ d i h x yr +
    3 *
      longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
        (q := q) (R := R) γ d i h x yr

lemma three_mul_longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand_le_centeredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    3 *
        longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
          (q := q) (R := R) γ d i h x yr
      ≤
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
      (q := q) (R := R) γ d i h x yr := by
  have hreal :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
            (q := q) (R := R) γ d i h x yr
        ≤
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) γ d i h x yr := by
    exact
      three_mul_longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand_le
        (q := q) (R := R) γ d i h x yr
  have hsplit :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
            (q := q) (R := R) γ d i h x yr
        =
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
            (q := q) (R := R) γ d i h x yr
        +
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
            (q := q) (R := R) γ d i h x yr := by
    rw [longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand_eq_labelReal_add_labelIm
      (q := q) (R := R) γ d i h x yr]
    ring
  rw [hsplit]
  unfold
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
  linarith

/-- Proposed averaged combined bound for the selected-`lam`, fixed-`γ` weighted corrected-mass
theorem. -/
def MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedBoundConcreteQLinkedLamSelectedAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
  ∀ η : ℝ, 0 < η →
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
          (∀ x : LongCodePoint q R,
            Integrable
              (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
                longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr)
              (Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) ∧
          Probability.avg (fun x : LongCodePoint q R =>
            ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
              longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ∂(Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
            ≤
          (3 * (1 / (q : ℝ) -
              mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3)) *
            ((1 : ℝ) / 6) *
            ((8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

lemma longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_gapInvThird_mul_centeredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeighted
    {q R : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (lam : ℝ) (hlam : 0 < lam) (hlam_quarter : lam ≤ (1 : ℝ) / 4)
    (hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ))
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h
        (mooExplicitZetaWitness lam) x yr
      ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / (3 * (1 / (q : ℝ) - lam / Real.sqrt 3))) *
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
  let gap : ℝ := 1 / (q : ℝ) - lam / Real.sqrt 3
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.2 hlam_gap
  have hweighted_le :
      longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ≤
      (1 / (3 : ℝ)) *
        longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
    have hthree :=
      three_mul_longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand_le_centeredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
    nlinarith
  calc
    longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h
        (mooExplicitZetaWitness lam) x yr
      ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / gap) *
      longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
          simpa [gap] using
            longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_gapInv_mul_baseAbsDeviationWeighted
              (q := q) (R := R) hq (mooPaperWolffGamma q) d i h x lam hlam hlam_quarter
              hlam_gap yr
    _ ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / gap) *
      ((1 / (3 : ℝ)) *
        longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr) := by
            have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
              dsimp [mooExplicitZetaWitnessThirdDerivConst]
              positivity
            have hconst_nonneg :
                0 ≤ (mooExplicitZetaWitnessThirdDerivConst / lam) * (1 / gap) := by
              exact mul_nonneg
                (div_nonneg hthird_nonneg (le_of_lt hlam))
                (one_div_nonneg.2 (le_of_lt hgap_pos))
            gcongr
    _ =
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / (3 * gap)) *
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
          field_simp [hgap_pos.ne']

theorem
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_centeredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedBound
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hcombined :
      MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedBoundConcreteQLinkedLamSelectedAtWolffGamma
        q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  refine ⟨hcorr_int, ?_⟩
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  let gap : ℝ := 1 / (q : ℝ) - lam / Real.sqrt 3
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using
      mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
  have hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ) := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.2 hlam_gap
  rcases hcombined η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf i with
    ⟨hcombined_int, hcombined_bound⟩
  have hconst_nonneg :
      0 ≤ (mooExplicitZetaWitnessThirdDerivConst / lam) * (1 / (3 * gap)) := by
    have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
      dsimp [mooExplicitZetaWitnessThirdDerivConst]
      positivity
    exact mul_nonneg
      (div_nonneg hthird_nonneg (le_of_lt hlam))
      (one_div_nonneg.2 (by positivity))
  have hinner :
      ∀ x : LongCodePoint q R,
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h
            (mooExplicitZetaWitness lam) x yr
          ∂μr
          ≤
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          (1 / (3 * gap)) *
          ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
            ∂μr := by
    intro x
    have hright_int :
        Integrable
          (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
            (mooExplicitZetaWitnessThirdDerivConst / lam) *
              (1 / (3 * gap)) *
              longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr)
          μr := by
      exact (hcombined_int x).const_mul _
    have hleft_nonneg :
        0 ≤ᵐ[μr] fun yr =>
          longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h
            (mooExplicitZetaWitness lam) x yr := by
      refine Filter.Eventually.of_forall ?_
      intro yr
      unfold longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
      exact mul_nonneg (abs_nonneg _)
        (longCodePaperCoordinateActiveLabelNormSqMass_nonneg
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr))
    have hpoint :
        ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h
              (mooExplicitZetaWitness lam) x yr
            ≤
          (mooExplicitZetaWitnessThirdDerivConst / lam) *
            (1 / (3 * gap)) *
            longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
      intro yr
      exact
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_gapInvThird_mul_centeredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeighted
          (q := q) (R := R) hq d i h x lam hlam hlam_quarter hlam_gap yr
    calc
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h
          (mooExplicitZetaWitness lam) x yr
        ∂μr
        ≤
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          (1 / (3 * gap)) *
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ∂μr := by
          exact MeasureTheory.integral_mono_of_nonneg hleft_nonneg hright_int
            (Filter.Eventually.of_forall hpoint)
      _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (3 * gap)) *
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ∂μr := by
          rw [MeasureTheory.integral_const_mul]
  simpa [lam, mul_assoc, mul_left_comm, mul_comm] using calc
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h
          (mooExplicitZetaWitness lam) x yr
        ∂μr)
      ≤
    Probability.avg (fun x : LongCodePoint q R =>
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (3 * gap)) *
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
          ∂μr) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x _
          exact hinner x
    _ =
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / (3 * gap)) *
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
          ∂μr) := by
          rw [Probability.avg_const_mul]
    _ ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / (3 * gap)) *
      ((3 * gap) * ((1 : ℝ) / 6) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left hcombined_bound hconst_nonneg
    _ =
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      ((1 : ℝ) / 6) *
      ((8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
          field_simp [hgap_pos.ne']

end

end UniqueGames.ConstantRegime
