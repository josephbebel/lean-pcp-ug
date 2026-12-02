import UniqueGames.ConstantRegime.Coordinates.Quadratic.QLinked
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Reduction

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Weighted

Selected-`lam`, fixed-`γ = mooPaperWolffGamma q` weighted corrected-mass surfaces.

The selected-`lam` endgame only needs the weighted corrected-mass route at the single parameter
chosen from the target accuracy `η`.  This file exposes those lower surfaces explicitly and
packages the short reductions from them to the selected quadratic-gap theorem.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Inactive-slice weighted corrected-mass theorem at fixed `γ = mooPaperWolffGamma q` and the
single selected `lam`. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q ∧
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
            Probability.avg (fun x : LongCodePoint q R =>
              ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h
                  (mooExplicitZetaWitness (mooExplicitZetaConcreteQLinkedLamSelected q η)) x yr
                ∂(Measure.pi
                  (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
              ≤
            (mooExplicitZetaWitnessThirdDerivConst /
                mooExplicitZetaConcreteQLinkedLamSelected q η) *
              ((1 : ℝ) / 6) *
                (8 * Real.sqrt q) ^ d *
                  (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

/-- Full-space weighted corrected-mass theorem at fixed `γ = mooPaperWolffGamma q` and the single
selected `lam`. -/
def MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma
    (q : ℕ) [NeZero q] : Prop :=
  MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q ∧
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
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  longCodePaperCoordinateCorrectedQuadraticMassIntegrand
                    (q := q) (R := R) (mooPaperWolffGamma q) d i h
                    (mooExplicitZetaWitness (mooExplicitZetaConcreteQLinkedLamSelected q η))
                    x z))
              ≤
            (mooExplicitZetaWitnessThirdDerivConst /
                mooExplicitZetaConcreteQLinkedLamSelected q η) *
              ((1 : ℝ) / 6) *
                (8 * Real.sqrt q) ^ d *
                  (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

theorem
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_general
    {q : ℕ} [NeZero q]
    (hinactive :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  rcases hinactive with ⟨hint, hinactive⟩
  refine ⟨hint, ?_⟩
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using
      mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
  have hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ) := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη
  simpa [lam] using
    hinactive (mooPaperWolffGamma q) d τ
      (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
      hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i

theorem
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma_of_general
    {q : ℕ} [NeZero q]
    (hweight :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamDirect q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  rcases hweight with ⟨hint, hweight⟩
  refine ⟨hint, ?_⟩
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using
      mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
  have hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ) := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη
  simpa [lam] using
    hweight (mooPaperWolffGamma q) d τ
      (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
      hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i

theorem
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma_of_inactiveBound
    {q : ℕ} [NeZero q]
    (hinactive :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  rcases hinactive with ⟨hint, hinactive⟩
  refine ⟨hint, ?_⟩
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let γ : ℝ := mooPaperWolffGamma q
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using
      mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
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
            (hint γ d τ (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
              hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i x).2.2.2
          exact
            gaussianMean_longCodePaperCoordinateCorrectedQuadraticMassIntegrand_eq_split_of_integrable
              (q := q) (R := R) γ d i h (mooExplicitZetaWitness lam) x h_int |>.symm
    _ ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 6) *
          (8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          simpa [γ, lam] using
            hinactive η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf i

theorem
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_weightedCorrectedMassBound
    {q : ℕ} [NeZero q]
    (hweight :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  rcases hweight with ⟨hintcorr, hweight⟩
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let γ : ℝ := mooPaperWolffGamma q
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using
      mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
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
          have hintcorr_i :=
            hintcorr γ d τ (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
              hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i x
          rcases hintcorr_i with ⟨hdisc_int, hold_int, hmajor_int, hweight_int⟩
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
          simpa [γ, lam] using
            hweight η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf i

end

end UniqueGames.ConstantRegime
