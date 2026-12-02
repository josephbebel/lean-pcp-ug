import UniqueGames.ConstantRegime.Coordinates.Inactive.AbsDeviationCube
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Weighted
import UniqueGames.ConstantRegime.Coordinates.Direct.CubicWolffReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Base

Selected-`lam`, fixed-`γ = mooPaperWolffGamma q` quadratic reduction from the inactive
weighted corrected-mass theorem to the selected inactive base cube theorem.

The weighted inactive integrand is the product

`|B - 1 / q| * V`,

so Hölder reduces it directly to:

* the selected inactive base cube theorem, and
* the existing fixed-`γ` active `V^(3/2)` moment package coming from the cubic side.

The implication uses these moment and integrability inputs directly, without a centered
increment or label-imaginary comparison. -/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

lemma avg_integral_activeLabelNormSqMass_rpow_threeHalves_split_le_of_combinedActiveMomentBoundAtWolffGamma
    {q : ℕ} [NeZero q]
    (hmoment : MooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma q)
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    {τ : ℝ} {d : ℕ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 2)
    {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R)
    (hh0 : ∀ x, 0 ≤ h x)
    (hh1 : ∀ x, h x ≤ 1)
    (hmean : longCodeMean h = 1 / q)
    (hinf : ∀ i : Fin R,
      longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ)
    (i : Fin R) :
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        (longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
          (3 / 2 : ℝ)
        ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
      ≤
    (1 / (Real.sqrt q + 2)) *
      ((8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
  have hmoment_i := hmoment d τ hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hsplit :
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            (longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x z) ^ (3 / 2 : ℝ)))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
            (3 / 2 : ℝ)
          ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) := by
    refine Probability.avg_eq_of_const ?_
    intro x
    exact
      gaussianMean_activeLabelNormSqMass_rpow_threeHalves_eq_split_of_integrable
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x
        (hV_full_int (mooPaperWolffGamma q) d τ
          (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
          hτ0 hτ1 h hh0 hh1 hmean hinf i x)
  rw [hsplit] at hmoment_i
  have hs_pos : 0 < Real.sqrt q + 2 := by positivity
  have hdiv :
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          (longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
            (3 / 2 : ℝ)
          ∂(Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
      ≤
    ((8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) /
      (Real.sqrt q + 2) := by
    exact (le_div_iff₀ hs_pos).2
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmoment_i)
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv

lemma avg_rpow_oneThird_twoThird_le_of_gap_avg_bounds
    {α : Type*} [Fintype α] [Nonempty α]
    (pMass vMoment : α → ℝ) (D gap s : ℝ)
    (hp_nonneg : ∀ x : α, 0 ≤ pMass x)
    (hv_nonneg : ∀ x : α, 0 ≤ vMoment x)
    (hD_nonneg : 0 ≤ D)
    (hgap_pos : 0 < gap)
    (hs_pos : 0 < s)
    (hprob :
      Probability.avg pMass ≤ (((1 : ℝ) / 6) ^ (3 : ℕ)) * s ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D))
    (hA :
      Probability.avg vMoment ≤ (1 / s) * D) :
    (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)
      ≤
    ((1 : ℝ) / 6) * (gap * D) := by
  have hpavg_nonneg : 0 ≤ Probability.avg pMass := Probability.avg_nonneg hp_nonneg
  have hvavg_nonneg : 0 ≤ Probability.avg vMoment := Probability.avg_nonneg hv_nonneg
  have hgap_nonneg : 0 ≤ gap := le_of_lt hgap_pos
  have hp_root :
      (Probability.avg pMass) ^ (1 / 3 : ℝ)
        ≤
      ((((1 : ℝ) / 6) ^ (3 : ℕ)) * s ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D)) ^ (1 / 3 : ℝ) := by
    exact Real.rpow_le_rpow hpavg_nonneg hprob (by positivity)
  have hv_root :
      (Probability.avg vMoment) ^ (2 / 3 : ℝ)
        ≤
      (((1 / s) * D) ^ (2 / 3 : ℝ)) := by
    exact Real.rpow_le_rpow hvavg_nonneg hA (by positivity)
  calc
    (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)
        ≤
      ((((1 : ℝ) / 6) ^ (3 : ℕ)) * s ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D)) ^ (1 / 3 : ℝ) *
        (((1 / s) * D) ^ (2 / 3 : ℝ)) := by
          gcongr
    _ = ((1 : ℝ) / 6) * (gap * D) := by
        have hs_nonneg : 0 ≤ s := le_of_lt hs_pos
        have hsq_nonneg : 0 ≤ s ^ (2 : ℕ) := by positivity
        have hgapD_nonneg : 0 ≤ gap ^ (3 : ℕ) * D := by
          exact mul_nonneg (pow_nonneg hgap_nonneg _) hD_nonneg
        have hconst_pow :
            (((1 : ℝ) / 6) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = (1 : ℝ) / 6 := by
          calc
            ((((1 : ℝ) / 6) ^ (3 : ℕ) : ℝ)) ^ (1 / 3 : ℝ)
                = (((1 : ℝ) / 6) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
                    rw [show (((1 : ℝ) / 6) ^ (3 : ℕ) : ℝ) = ((1 : ℝ) / 6) ^ (3 : ℝ) by
                      simp]
            _ = ((1 : ℝ) / 6) ^ ((3 : ℝ) * (1 / 3 : ℝ)) := by
                  rw [Real.rpow_mul (by positivity : 0 ≤ ((1 : ℝ) / 6))]
            _ = ((1 : ℝ) / 6) ^ (1 : ℝ) := by
                  congr 1
                  norm_num
            _ = (1 : ℝ) / 6 := by rw [Real.rpow_one]
        have hsq_pow :
            (((s ^ (2 : ℕ) : ℝ)) ^ (1 / 3 : ℝ)) = s ^ (2 / 3 : ℝ) := by
          calc
            (((s ^ (2 : ℕ) : ℝ)) ^ (1 / 3 : ℝ))
                = (s ^ (2 : ℝ)) ^ (1 / 3 : ℝ) := by
                    rw [show ((s ^ (2 : ℕ) : ℝ)) = s ^ (2 : ℝ) by
                      simp]
            _ = s ^ ((2 : ℝ) * (1 / 3 : ℝ)) := by
                  rw [Real.rpow_mul hs_nonneg]
            _ = s ^ (2 / 3 : ℝ) := by
                  congr 1
                  norm_num
        have hgap_pow :
            (gap ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = gap := by
          calc
            (gap ^ (3 : ℕ)) ^ (1 / 3 : ℝ)
                = gap ^ ((3 : ℝ) * (1 / 3 : ℝ)) := by
                    rw [show (gap ^ (3 : ℕ) : ℝ) = gap ^ (3 : ℝ) by
                      simp,
                      Real.rpow_mul hgap_nonneg]
            _ = gap ^ (1 : ℝ) := by
                  congr 1
                  norm_num
            _ = gap := by rw [Real.rpow_one]
        have hleft :
            ((((1 : ℝ) / 6) ^ (3 : ℕ)) * s ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D)) ^ (1 / 3 : ℝ)
              =
            ((1 : ℝ) / 6) * s ^ (2 / 3 : ℝ) * (gap * D ^ (1 / 3 : ℝ)) := by
          calc
            ((((1 : ℝ) / 6) ^ (3 : ℕ)) * s ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D)) ^ (1 / 3 : ℝ)
                = ((((1 : ℝ) / 6) ^ (3 : ℕ)) * s ^ (2 : ℕ)) ^ (1 / 3 : ℝ) *
                    ((gap ^ (3 : ℕ) * D) ^ (1 / 3 : ℝ)) := by
                      rw [Real.mul_rpow (by positivity) hgapD_nonneg]
            _ = ((((1 : ℝ) / 6) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) * ((s ^ (2 : ℕ)) ^ (1 / 3 : ℝ))) *
                    (((gap ^ (3 : ℕ)) ^ (1 / 3 : ℝ)) * D ^ (1 / 3 : ℝ)) := by
                      rw [Real.mul_rpow (by positivity) hsq_nonneg]
                      rw [Real.mul_rpow (pow_nonneg hgap_nonneg _) hD_nonneg]
            _ = ((1 : ℝ) / 6) * s ^ (2 / 3 : ℝ) * (gap * D ^ (1 / 3 : ℝ)) := by
                      rw [hconst_pow, hsq_pow, hgap_pow]
        have hright :
            (((1 / s) * D) ^ (2 / 3 : ℝ))
              = s ^ (-(2 / 3 : ℝ)) * D ^ (2 / 3 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hD_nonneg]
          rw [one_div, Real.inv_rpow hs_nonneg, Real.rpow_neg hs_nonneg]
        rw [hleft, hright]
        have hs_cancel :
            s ^ (2 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ)) = 1 := by
          calc
            s ^ (2 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))
                = s ^ ((2 / 3 : ℝ) + (-(2 / 3 : ℝ))) := by
                    rw [← Real.rpow_add hs_pos]
            _ = s ^ (0 : ℝ) := by congr 1; ring
            _ = 1 := by rw [Real.rpow_zero]
        have hD_cube :
            D ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) = D := by
          by_cases hD0 : D = 0
          · simp [hD0]
          · have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg (Ne.symm hD0)
            calc
              D ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ) = D ^ ((1 / 3 : ℝ) + (2 / 3 : ℝ)) := by
                rw [← Real.rpow_add hD_pos]
              _ = D ^ (1 : ℝ) := by
                    congr 1
                    norm_num
              _ = D := by rw [Real.rpow_one]
        calc
          ((1 : ℝ) / 6) * s ^ (2 / 3 : ℝ) * (gap * D ^ (1 / 3 : ℝ)) *
              (s ^ (-(2 / 3 : ℝ)) * D ^ (2 / 3 : ℝ))
              =
            ((1 : ℝ) / 6) * gap * (s ^ (2 / 3 : ℝ) * s ^ (-(2 / 3 : ℝ))) *
              (D ^ (1 / 3 : ℝ) * D ^ (2 / 3 : ℝ)) := by
                ring
          _ = ((1 : ℝ) / 6) * gap * D := by
                rw [hs_cancel, hD_cube]
                ring
          _ = ((1 : ℝ) / 6) * (gap * D) := by ring

theorem
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_baseAbsDeviationCube_and_combinedActiveMomentAtWolffGamma
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hmoment :
      MooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma q)
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  refine ⟨hcorr_int, ?_⟩
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  let pMass : LongCodePoint q R → ℝ := fun x =>
    ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
      longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
      ∂μr
  let vMoment : LongCodePoint q R → ℝ := fun x =>
    ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
      (longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
        (3 / 2 : ℝ)
      ∂μr
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using
      mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
  have hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ) := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη
  rcases hdev η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf i with
    ⟨hdev_int, hdev_bound⟩
  have hinner :
      ∀ x : LongCodePoint q R,
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h
            (mooExplicitZetaWitness lam) x yr
          ∂μr
          ≤
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
          ((pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ)) := by
    intro x
    let Δ : (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun yr =>
      longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
    let V : (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun yr =>
      longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)
    have hΔ_nonneg : 0 ≤ᵐ[μr] Δ := by
      refine Filter.Eventually.of_forall ?_
      intro yr
      exact longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
    have hV_nonneg : 0 ≤ᵐ[μr] V :=
      ae_nonneg_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x
    have hΔ_norm_int :
        Integrable (fun yr => ‖Δ yr‖ ^ (3 : ℝ)) μr := by
      refine (hdev_int x).congr ?_
      filter_upwards with yr
      have hΔ_pt : 0 ≤ Δ yr := by
        exact longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
      rw [Real.norm_of_nonneg hΔ_pt]
      simp [Δ, longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand]
    have hΔ_mem :
        MeasureTheory.MemLp Δ 3 μr := by
      exact
        memLp_three_of_integrable_norm_three_inactiveAbsDeviation μr Δ
          (measurable_longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x).aestronglyMeasurable
          hΔ_norm_int
    have hV_split_int :
        Integrable (fun yr => (V yr) ^ (3 / 2 : ℝ)) μr := by
      simpa [V] using
        integrable_longCodePaperCoordinateActiveLabelNormSqMass_rpow_threeHalves_split_zeroActive_of_integrable
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x
          (hV_full_int (mooPaperWolffGamma q) d τ
            (mooPaperWolffGamma_pos q) (mooPaperWolffGamma_lt_one q)
            hτ0 hτ1 h hh0 hh1 hmean hinf i x)
    have hV_norm_int :
        Integrable (fun yr => ‖V yr‖ ^ (3 / 2 : ℝ)) μr := by
      refine hV_split_int.congr ?_
      filter_upwards with yr
      have hV_pt : 0 ≤ V yr := by
        exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)
      rw [Real.norm_of_nonneg hV_pt]
    have hV_mem :
        MeasureTheory.MemLp V (ENNReal.ofReal (3 / 2 : ℝ)) μr := by
      exact
        memLp_threeHalves_of_integrable_norm_threeHalves μr V
          ((measurable_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x).aestronglyMeasurable)
          hV_norm_int
    have hweighted_int : Integrable (fun yr => Δ yr * V yr) μr := by
      have : ENNReal.HolderTriple (3 : ENNReal) (ENNReal.ofReal (3 / 2 : ℝ)) 1 :=
        ⟨by
          rw [show (3 : ENNReal) = ENNReal.ofReal (3 : ℝ) by norm_num,
            show (1 : ENNReal) = ENNReal.ofReal (1 : ℝ) by norm_num,
            ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (3 : ℝ)),
            ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (3 / 2 : ℝ)),
            ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (1 : ℝ)),
            ← ENNReal.ofReal_add (by positivity : 0 ≤ ((3 : ℝ)⁻¹))
                (by positivity : 0 ≤ ((3 / 2 : ℝ)⁻¹))]
          norm_num⟩
      change Integrable (Δ * V) μr
      exact
        MeasureTheory.MemLp.integrable_mul
          (p := (3 : ENNReal))
          (q := ENNReal.ofReal (3 / 2 : ℝ))
          hΔ_mem hV_mem
    calc
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h
          (mooExplicitZetaWitness lam) x yr
        ∂μr
        ≤
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
          longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ∂μr := by
          refine MeasureTheory.integral_mono_of_nonneg ?_ ?_ ?_
          · refine Filter.Eventually.of_forall ?_
            intro yr
            unfold longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            exact mul_nonneg (abs_nonneg _)
              (longCodePaperCoordinateActiveLabelNormSqMass_nonneg
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr))
          · exact hweighted_int.const_mul _
          · refine Filter.Eventually.of_forall ?_
            intro yr
            exact
              longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_gapInv_mul_baseAbsDeviationWeighted
                (q := q) (R := R) hq (mooPaperWolffGamma q) d i h x lam hlam hlam_quarter
                hlam_gap yr
      _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
          ∂μr := by
            rw [MeasureTheory.integral_const_mul]
      _ ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        ((pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ)) := by
          have hconst_nonneg :
              0 ≤
                (mooExplicitZetaWitnessThirdDerivConst / lam) *
                  (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) := by
            have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
              dsimp [mooExplicitZetaWitnessThirdDerivConst]
              positivity
            have hgap_pos : 0 < 1 / (q : ℝ) - lam / Real.sqrt 3 := by
              exact sub_pos.2 hlam_gap
            exact mul_nonneg
              (div_nonneg hthird_nonneg (le_of_lt hlam))
              (one_div_nonneg.2 (le_of_lt hgap_pos))
          gcongr
          have hweighted :
              ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
                ∂μr
                ≤
              (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, (Δ yr) ^ (3 : ℝ) ∂μr) ^
                (1 / 3 : ℝ) *
              (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, (V yr) ^ (3 / 2 : ℝ) ∂μr) ^
                (2 / 3 : ℝ) := by
            have hcongr :
                ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                  longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
                    (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
                  ∂μr
                  =
                ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, Δ yr * V yr ∂μr := by
              refine MeasureTheory.integral_congr_ae ?_
              refine Filter.Eventually.of_forall ?_
              intro yr
              simp [Δ, V, longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand]
            rw [hcongr]
            exact integral_mul_le_rpow_oneThird_twoThird
              (μ := μr) Δ V hΔ_nonneg hV_nonneg hΔ_mem hV_mem
          have hΔ_cube_eq :
              (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, (Δ yr) ^ (3 : ℝ) ∂μr)
                = pMass x := by
            dsimp [pMass, Δ]
            refine MeasureTheory.integral_congr_ae ?_
            refine Filter.Eventually.of_forall ?_
            intro yr
            simp [longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand]
          have hV_eq :
              (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, (V yr) ^ (3 / 2 : ℝ) ∂μr)
                = vMoment x := by
            rfl
          rw [← hΔ_cube_eq, ← hV_eq]
          exact hweighted
  have hpMass_nonneg : ∀ x : LongCodePoint q R, 0 ≤ pMass x := by
    intro x
    dsimp [pMass]
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun yr =>
        longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand_nonneg
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr))
  have hvMoment_nonneg : ∀ x : LongCodePoint q R, 0 ≤ vMoment x := by
    intro x
    dsimp [vMoment]
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun yr =>
        longCodePaperCoordinateActiveLabelNormSqMass_rpow_threeHalves_nonneg
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)))
  have hmain :
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h
            (mooExplicitZetaWitness lam) x yr
          ∂μr)
        ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        ((Probability.avg pMass) ^ (1 / 3 : ℝ) *
          (Probability.avg vMoment) ^ (2 / 3 : ℝ)) := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h
            (mooExplicitZetaWitness lam) x yr
          ∂μr)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        (mooExplicitZetaWitnessThirdDerivConst / lam) *
          (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
          ((pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ))) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x _
          exact hinner x
      _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        Probability.avg (fun x : LongCodePoint q R =>
          (pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ)) := by
            rw [Probability.avg_const_mul]
      _ ≤
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) *
        ((Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)) := by
            have hconst_nonneg :
                0 ≤
                  (mooExplicitZetaWitnessThirdDerivConst / lam) *
                    (1 / (1 / (q : ℝ) - lam / Real.sqrt 3)) := by
              have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
                dsimp [mooExplicitZetaWitnessThirdDerivConst]
                positivity
              exact mul_nonneg
                (div_nonneg hthird_nonneg (le_of_lt hlam))
                (one_div_nonneg.2 (le_of_lt (sub_pos.2 hlam_gap)))
            gcongr
            exact avg_mul_rpow_oneThird_twoThird_le pMass vMoment hpMass_nonneg hvMoment_nonneg
  let D : ℝ :=
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))
  let gap : ℝ := 1 / (q : ℝ) - lam / Real.sqrt 3
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.2 hlam_gap
  have hgap_nonneg : 0 ≤ gap := le_of_lt hgap_pos
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    have hInf_nonneg :
        0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
      exact longCodeLowDegreeInfluence_nonneg_mixedPrefix (q := q) (R := R) d i h
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hInf_nonneg _)
  have hA_bound :
      Probability.avg vMoment ≤ (1 / (Real.sqrt q + 2)) * D := by
    exact
      avg_integral_activeLabelNormSqMass_rpow_threeHalves_split_le_of_combinedActiveMomentBoundAtWolffGamma
        (q := q) hmoment hV_full_int hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hprob_bound :
      Probability.avg pMass ≤ (((1 : ℝ) / 6) ^ (3 : ℕ)) * (Real.sqrt q + 2) ^ (2 : ℕ) * (gap ^ (3 : ℕ) * D) := by
    simpa [pMass, D, gap, lam, mul_assoc, mul_left_comm, mul_comm] using hdev_bound
  have hroot_bound :
      (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)
        ≤
      ((1 : ℝ) / 6) * (gap * D) := by
    exact
      avg_rpow_oneThird_twoThird_le_of_gap_avg_bounds
        pMass vMoment D gap (Real.sqrt q + 2)
        hpMass_nonneg hvMoment_nonneg hD_nonneg hgap_pos (by positivity)
        hprob_bound hA_bound
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h
          (mooExplicitZetaWitness lam) x yr
      ∂μr)
      ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / gap) *
      ((1 : ℝ) / 6) * (gap * D) := by
          have hconst_nonneg :
              0 ≤ (mooExplicitZetaWitnessThirdDerivConst / lam) * (1 / gap) := by
            have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
              dsimp [mooExplicitZetaWitnessThirdDerivConst]
              positivity
            exact mul_nonneg
              (div_nonneg hthird_nonneg (le_of_lt hlam))
              (one_div_nonneg.2 hgap_nonneg)
          calc
            Probability.avg (fun x : LongCodePoint q R =>
              ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h
                  (mooExplicitZetaWitness lam) x yr
              ∂μr)
                ≤
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                (1 / gap) *
                ((Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)) := hmain
            _ ≤
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                (1 / gap) *
                (((1 : ℝ) / 6) * (gap * D)) := by
                  simpa [mul_assoc] using
                    (mul_le_mul_of_nonneg_left hroot_bound hconst_nonneg)
            _ =
              (mooExplicitZetaWitnessThirdDerivConst / lam) *
                (1 / gap) *
                ((1 : ℝ) / 6) * (gap * D) := by
                  ring
    _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        ((1 : ℝ) / 6) *
        (8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)) := by
          dsimp [D]
          field_simp [hgap_pos.ne']

theorem
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_baseAbsDeviationCube_and_recursiveCombinedActiveMomentAtWolffGamma
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q) :
    MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  exact
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_baseAbsDeviationCube_and_combinedActiveMomentAtWolffGamma
      (q := q) hq hcorr_int hV_full_int
      (mooUniformQaryPaperCoordinateCombinedActiveMomentBoundAtWolffGamma_recursive (q := q))
      hdev

theorem
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_baseAbsDeviationCube_and_recursiveCombinedActiveMomentAtWolffGamma
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hdev :
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  have hweightInactive :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_baseAbsDeviationCube_and_recursiveCombinedActiveMomentAtWolffGamma
      (q := q) hq hcorr_int hV_full_int hdev
  have hweight :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassBoundConcreteQLinkedLamSelectedAtWolffGamma_of_inactiveBound
      (q := q) hweightInactive
  exact
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_weightedCorrectedMassBound
      (q := q) hweight

end

end UniqueGames.ConstantRegime
