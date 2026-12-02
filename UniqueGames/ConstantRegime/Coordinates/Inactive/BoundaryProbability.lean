import UniqueGames.InfluenceList.FiberwiseProductInvariance
import UniqueGames.LongCodeMOO.Coordinates.Join23
import UniqueGames.ConstantRegime.Coordinates.Direct.CubicReduction
import UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryCore
import UniqueGames.ConstantRegime.Coordinates.Inactive.Boundary

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.BoundaryProbability

Conditional Hölder reduction for the inactive-slice explicit-`ζ` boundary mass.

The weighted boundary-mass estimate from
`UniqueGames.ConstantRegime.Coordinates.Inactive.Boundary`
follows conditionally from:

* an inactive boundary probability theorem for `B`,
* together with a `V^(3/2)` moment bound and the stated integrability hypotheses.

This route is obstructed: the boundary-probability premise is false for every `q ≥ 8`, as shown
in `ConcreteDirectExplicitZetaQuadraticInactiveBoundaryProbabilityObstruction` by the constant
function `h ≡ 1 / q`. Its influence is zero while its base lies in the boundary strip.
The Hölder implication for the weighted mass `1_boundary(B) * V` remains conditional.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Boundary-probability premise for the conditional Hölder reduction. This proposed bound is
false for `q ≥ 8`, by the constant-function counterexample in the obstruction module. -/
def MooUniformQaryPaperCoordinateExplicitZetaBoundaryProbabilityInactiveBoundConcreteSmallLam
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
          ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            longCodePaperCoordinateInactiveBoundaryIndicator
              (q := q) (R := R) γ d i h lam x yr
            ∂(Measure.pi
              (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
          ≤
        (((1 : ℝ) / 6) ^ (3 : ℕ)) *
          (Real.sqrt q + 2) ^ (2 : ℕ) *
            (8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))

lemma integrable_norm_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_threeHalves
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (μr : Measure (longCodePaperGaussianInactiveIndex q R i → ℝ))
    (hint :
      Integrable
        (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
          longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h x
            (longCodePaperGaussianSplitAssemble
              (q := q) (R := R) i (fun _ => 0) yr) ^ (3 / 2 : ℝ))
        μr) :
    Integrable
      (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
        ‖longCodePaperCoordinateActiveLabelNormSqMass
            (q := q) (R := R) γ d i h x
            (longCodePaperGaussianSplitAssemble
              (q := q) (R := R) i (fun _ => 0) yr)‖ ^ (3 / 2 : ℝ))
      μr := by
  refine hint.congr ?_
  filter_upwards with yr
  have hmass_nonneg :
      0 ≤
        longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble
            (q := q) (R := R) i (fun _ => 0) yr) := by
    exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
      (q := q) (R := R) γ d i h x
      (longCodePaperGaussianSplitAssemble
        (q := q) (R := R) i (fun _ => 0) yr)
  rw [Real.norm_of_nonneg hmass_nonneg]

lemma ae_nonneg_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    0 ≤ᵐ[Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)]
      (fun yr =>
        longCodePaperCoordinateActiveLabelNormSqMass
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble
            (q := q) (R := R) i (fun _ => 0) yr)) := by
  refine Filter.Eventually.of_forall ?_
  intro yr
  exact longCodePaperCoordinateActiveLabelNormSqMass_nonneg
    (q := q) (R := R) γ d i h x
    (longCodePaperGaussianSplitAssemble
      (q := q) (R := R) i (fun _ => 0) yr)

lemma ae_nonneg_longCodePaperCoordinateInactiveBoundaryIndicator
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (lam : ℝ) (x : LongCodePoint q R) :
    0 ≤ᵐ[Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)]
      (fun yr =>
        longCodePaperCoordinateInactiveBoundaryIndicator
          (q := q) (R := R) γ d i h lam x yr) := by
  refine Filter.Eventually.of_forall ?_
  intro yr
  exact longCodePaperCoordinateInactiveBoundaryIndicator_nonneg
    (q := q) (R := R) γ d i h lam x yr

theorem mooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveBoundConcreteSmallLam_of_boundaryProbability_and_inactiveMoment
    {q : ℕ} [NeZero q]
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hboundary_int :
      MooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveIntegrableConcreteSmallLam q)
    (hV_inactive_int :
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
          ∀ i : Fin R,
            ∀ x : LongCodePoint q R,
              Integrable
                (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
                  (longCodePaperCoordinateActiveLabelNormSqMass
                    (q := q) (R := R) γ d i h x
                    (longCodePaperGaussianSplitAssemble
                      (q := q) (R := R) i (fun _ => 0) yr)) ^ (3 / 2 : ℝ))
                (Measure.pi
                  (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hmoment : MooUniformQaryPaperCoordinateCombinedActiveMomentBound q)
    (hprob :
      MooUniformQaryPaperCoordinateExplicitZetaBoundaryProbabilityInactiveBoundConcreteSmallLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaBoundaryMassInactiveBoundConcreteSmallLam q := by
  refine ⟨hcorr_int, hboundary_int, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter i
  let μr :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
  let pMass : LongCodePoint q R → ℝ := fun x =>
    ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
      longCodePaperCoordinateInactiveBoundaryIndicator
        (q := q) (R := R) γ d i h lam x yr
      ∂μr
  let vMoment : LongCodePoint q R → ℝ := fun x =>
    ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
      (longCodePaperCoordinateActiveLabelNormSqMass
        (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)) ^
        (3 / 2 : ℝ)
      ∂μr
  have hinner :
      ∀ x : LongCodePoint q R,
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveBoundaryMassIntegrand
            (q := q) (R := R) γ d i h lam x yr
          ∂μr
          ≤
        (pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ) := by
    intro x
    let I : (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun yr =>
      longCodePaperCoordinateInactiveBoundaryIndicator
        (q := q) (R := R) γ d i h lam x yr
    have hI_nonneg : 0 ≤ᵐ[μr] I :=
      ae_nonneg_longCodePaperCoordinateInactiveBoundaryIndicator
        (q := q) (R := R) γ d i h lam x
    have hV_nonneg :
        0 ≤ᵐ[μr]
          (fun yr =>
            longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x
              (longCodePaperGaussianSplitAssemble
                (q := q) (R := R) i (fun _ => 0) yr)) :=
      ae_nonneg_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
        (q := q) (R := R) γ d i h x
    have hI_mem :
        MeasureTheory.MemLp I (ENNReal.ofReal (3 : ℝ)) μr := by
      change
        MeasureTheory.MemLp
          (fun yr =>
            longCodePaperCoordinateInactiveBoundaryIndicator
              (q := q) (R := R) γ d i h lam x yr)
          (ENNReal.ofReal (3 : ℝ)) μr
      exact
        memLp_three_longCodePaperCoordinateInactiveBoundaryIndicator
          (q := q) (R := R) γ d i h lam x
    have hV_mem :
        MeasureTheory.MemLp
          (fun yr =>
            longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x
              (longCodePaperGaussianSplitAssemble
                (q := q) (R := R) i (fun _ => 0) yr))
          (ENNReal.ofReal (3 / 2 : ℝ)) μr := by
      have hVpow_int :=
        integrable_norm_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_threeHalves
          (q := q) (R := R) γ d i h x μr
          (hV_inactive_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i x)
      exact
        memLp_threeHalves_of_integrable_norm_threeHalves
          (μ := μr)
          (f := fun yr =>
            longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x
              (longCodePaperGaussianSplitAssemble
                (q := q) (R := R) i (fun _ => 0) yr))
          ((measurable_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
            (q := q) (R := R) γ d i h x).aestronglyMeasurable)
          hVpow_int
    have hI_cube_le :
        ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          (I yr) ^ (3 : ℝ) ≤ I yr := by
      intro yr
      have hI_nonneg_pt :
          0 ≤ I yr := by
        change
          0 ≤
            longCodePaperCoordinateInactiveBoundaryIndicator
              (q := q) (R := R) γ d i h lam x yr
        exact
          longCodePaperCoordinateInactiveBoundaryIndicator_nonneg
            (q := q) (R := R) γ d i h lam x yr
      have hI_le_one_pt :
          I yr ≤ 1 := by
        change
          longCodePaperCoordinateInactiveBoundaryIndicator
              (q := q) (R := R) γ d i h lam x yr
            ≤
          1
        exact
          longCodePaperCoordinateInactiveBoundaryIndicator_le_one
            (q := q) (R := R) γ d i h lam x yr
      have hsq_le :
          I yr ^ 2 ≤ I yr := by
        exact sq_le_self_of_unit_interval hI_nonneg_pt hI_le_one_pt
      have hcube_nat :
          I yr ^ (3 : ℕ) ≤ I yr := by
        calc
          I yr ^ (3 : ℕ) = I yr * (I yr ^ 2) := by ring
          _ ≤ I yr * I yr := by
            exact mul_le_mul_of_nonneg_left hsq_le hI_nonneg_pt
          _ ≤ I yr * 1 := by
            exact mul_le_mul_of_nonneg_left hI_le_one_pt hI_nonneg_pt
          _ = I yr := by ring
      simpa [Real.rpow_natCast] using hcube_nat
    dsimp [pMass, vMoment]
    calc
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveBoundaryMassIntegrand
          (q := q) (R := R) γ d i h lam x yr
        ∂μr
        =
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          I yr *
            longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x
              (longCodePaperGaussianSplitAssemble
                (q := q) (R := R) i (fun _ => 0) yr) ∂μr := by
        refine MeasureTheory.integral_congr_ae ?_
        refine Filter.Eventually.of_forall ?_
        intro yr
        dsimp [I]
        unfold longCodePaperCoordinateInactiveBoundaryMassIntegrand
        rfl
      _ ≤
        (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, I yr ∂μr) ^ (1 / 3 : ℝ) *
          (∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
              (longCodePaperCoordinateActiveLabelNormSqMass
                (q := q) (R := R) γ d i h x
                (longCodePaperGaussianSplitAssemble
                  (q := q) (R := R) i (fun _ => 0) yr)) ^ (3 / 2 : ℝ) ∂μr) ^
            (2 / 3 : ℝ) := by
        exact integral_mul_rpow_oneThird_twoThird_le
          (μ := μr)
          I
          (fun yr =>
            longCodePaperCoordinateActiveLabelNormSqMass
              (q := q) (R := R) γ d i h x
              (longCodePaperGaussianSplitAssemble
                (q := q) (R := R) i (fun _ => 0) yr))
          hI_nonneg hV_nonneg hI_mem hV_mem hI_cube_le
  have hpMass_nonneg : ∀ x : LongCodePoint q R, 0 ≤ pMass x := by
    intro x
    dsimp [pMass]
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun yr =>
        longCodePaperCoordinateInactiveBoundaryIndicator_nonneg
          (q := q) (R := R) γ d i h lam x yr))
  have hvMoment_nonneg : ∀ x : LongCodePoint q R, 0 ≤ vMoment x := by
    intro x
    dsimp [vMoment]
    exact MeasureTheory.integral_nonneg_of_ae
      (Filter.Eventually.of_forall (fun yr =>
        longCodePaperCoordinateActiveLabelNormSqMass_rpow_threeHalves_nonneg
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)))
  have havg_holder :
      Probability.avg (fun x : LongCodePoint q R =>
        (pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ))
        ≤
      (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ) := by
    exact avg_mul_rpow_oneThird_twoThird_le pMass vMoment hpMass_nonneg hvMoment_nonneg
  have hprob_i :=
    hprob γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter i
  have hmoment_i :=
    hmoment γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i
  have hA_bound :
      Probability.avg vMoment
        ≤
      (1 / (Real.sqrt q + 2)) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
    have hsplit :
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              (longCodePaperCoordinateActiveLabelNormSqMass
                (q := q) (R := R) γ d i h x z) ^ (3 / 2 : ℝ)))
          = Probability.avg vMoment := by
      refine Probability.avg_eq_of_const ?_
      intro x
      simpa [vMoment] using
        gaussianMean_activeLabelNormSqMass_rpow_threeHalves_eq_split_of_integrable
        (q := q) (R := R) γ d i h x
        (hV_full_int γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf i x)
    have hs_pos : 0 < Real.sqrt q + 2 := by positivity
    rw [hsplit] at hmoment_i
    have hdiv :
        Probability.avg vMoment ≤
          ((8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) /
            (Real.sqrt q + 2) := by
      exact (le_div_iff₀ hs_pos).2 (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmoment_i)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hmain :
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveBoundaryMassIntegrand
            (q := q) (R := R) γ d i h lam x yr
          ∂μr)
        ≤ (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ) := by
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveBoundaryMassIntegrand
            (q := q) (R := R) γ d i h lam x yr
          ∂μr)
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        (pMass x) ^ (1 / 3 : ℝ) * (vMoment x) ^ (2 / 3 : ℝ)) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x hx
          exact hinner x
      _ ≤ (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ) := havg_holder
  let D : ℝ :=
    (8 * Real.sqrt q) ^ d *
      (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))
  have hD_nonneg : 0 ≤ D := by
    dsimp [D]
    have hInf_nonneg :
        0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
      exact longCodeLowDegreeInfluence_nonneg (q := q) (R := R) d h i
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hInf_nonneg _)
  have hprob_bound :
      Probability.avg pMass
        ≤
      (((1 : ℝ) / 6) ^ (3 : ℕ)) * (Real.sqrt q + 2) ^ (2 : ℕ) * D := by
    simpa [pMass, D, mul_assoc, mul_left_comm, mul_comm] using hprob_i
  have hroot_bound :
      (Probability.avg pMass) ^ (1 / 3 : ℝ) * (Probability.avg vMoment) ^ (2 / 3 : ℝ)
        ≤
      ((1 : ℝ) / 6) * D := by
    exact
      avg_rpow_oneThird_twoThird_le_of_avg_bounds
        pMass vMoment D (Real.sqrt q + 2)
        hpMass_nonneg hvMoment_nonneg hD_nonneg (by positivity)
        hprob_bound hA_bound
  simpa [D, mul_assoc, mul_left_comm, mul_comm] using hmain.trans hroot_bound

end

end UniqueGames.ConstantRegime
