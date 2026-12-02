import UniqueGames.ConstantRegime.Coordinates.Active.BaseConditionalExpectation
import UniqueGames.ConstantRegime.Coordinates.Inactive.AbsDeviationCube
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# UniqueGames.ConstantRegime.Coordinates.Inactive.AbsDeviationCubeConditional

Lower the scalar inactive base-cube theorem to a full Gaussian local-cube theorem.

The paper-coordinate conditional expectation from
`UniqueGames.ConstantRegime.Coordinates.Active.BaseConditionalExpectation` identifies the active Gaussian
average of the local polynomial with the zero-active base.  Hence the inactive
absolute-deviation cube is controlled by the full local Gaussian cube through the probability-space
estimate `L¹ ≤ L³` on the active block.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

/-- Full Gaussian local cube integrand for the paper-coordinate absolute deviation from `1 / q`. -/
def longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  |longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d i h x z - 1 / (q : ℝ)| ^ (3 : ℕ)

lemma measurable_longCodePaperCoordinateGaussianPoly_splitAssemble
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    Measurable
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)) := by
  let B0 :=
    longCodePaperCoordinateBase (q := q) (R := R) γ d i h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)
  let c : LongCodePaperGaussianLabel q → ℝ := fun a =>
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d i h a x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr)
  have hpoly :
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr))
        =
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        B0 + ∑ a : LongCodePaperGaussianLabel q, c a * ya a) := by
    funext ya
    rw [longCodePaperCoordinateGaussianPoly_eq_base_add_block]
    rw [longCodePaperCoordinateBase_splitAssemble_eq_zeroActive
      (q := q) (R := R) γ d i h x ya yr]
    rw [longCodePaperCoordinateGaussianBlock_splitAssemble_eq_zeroActiveLabelLinear
      (q := q) (R := R) γ d i h x ya yr]
  rw [hpoly]
  refine measurable_const.add ?_
  exact Finset.measurable_sum _ fun a _ => measurable_const.mul (measurable_pi_apply a)

lemma aeStronglyMeasurable_longCodePaperCoordinateGaussianPoly_splitAssemble_sub_const
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    AEStronglyMeasurable
      (fun ya : LongCodePaperGaussianLabel q → ℝ =>
        longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr) -
          1 / (q : ℝ))
      (Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)) := by
  exact
    (measurable_longCodePaperCoordinateGaussianPoly_splitAssemble
      (q := q) (R := R) γ d i h x yr).sub measurable_const |>.aestronglyMeasurable

lemma abs_integral_pow_three_le_integral_abs_pow_three_of_isProbability
    {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ)
    (hf_meas : AEStronglyMeasurable f μ)
    (hf_cube_int : Integrable (fun x : α => |f x| ^ (3 : ℝ)) μ) :
    |∫ x : α, f x ∂μ| ^ (3 : ℕ)
      ≤
    ∫ x : α, |f x| ^ (3 : ℝ) ∂μ := by
  have hf_norm_int : Integrable (fun x : α => ‖f x‖ ^ (3 : ℝ)) μ := by
    simpa [Real.norm_eq_abs] using hf_cube_int
  have hf_mem3 :
      MeasureTheory.MemLp f (ENNReal.ofReal (3 : ℝ)) μ :=
    by
      simpa [ENNReal.ofReal_ofNat] using
        memLp_three_of_integrable_norm_three_inactiveAbsDeviation μ f hf_meas hf_norm_int
  have hf_mem1 : MeasureTheory.MemLp f 1 μ := by
    exact hf_mem3.mono_exponent (by norm_num : (1 : ENNReal) ≤ ENNReal.ofReal (3 : ℝ))
  have hLp :
      MeasureTheory.lpNorm f 1 μ
        ≤
      MeasureTheory.lpNorm f (ENNReal.ofReal (3 : ℝ)) μ := by
    have hcmp :
        MeasureTheory.eLpNorm f 1 μ
          ≤
        MeasureTheory.eLpNorm f (ENNReal.ofReal (3 : ℝ)) μ :=
      MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le
        (μ := μ) (f := f)
        (by norm_num : (1 : ENNReal) ≤ ENNReal.ofReal (3 : ℝ))
    simpa [MeasureTheory.lpNorm, hf_meas] using
      (ENNReal.toReal_le_toReal hf_mem1.ne hf_mem3.ne).mpr hcmp
  have hL1 :
      ∫ x : α, |f x| ∂μ
        ≤
      (∫ x : α, |f x| ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
    calc
      ∫ x : α, |f x| ∂μ
          = MeasureTheory.lpNorm f 1 μ := by
              symm
              simpa [Real.norm_eq_abs] using
                (MeasureTheory.lpNorm_one_eq_integral_norm (μ := μ) hf_meas)
      _ ≤ MeasureTheory.lpNorm f (ENNReal.ofReal (3 : ℝ)) μ := hLp
      _ = (∫ x : α, |f x| ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ) := by
            simpa [Real.norm_eq_abs] using
              (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
                (μ := μ) (f := f) (p := ENNReal.ofReal (3 : ℝ))
                (by positivity : ENNReal.ofReal (3 : ℝ) ≠ 0)
                ENNReal.ofReal_ne_top
                hf_mem3.aestronglyMeasurable)
  have hpow1 :
      |∫ x : α, f x ∂μ| ^ (3 : ℕ)
        ≤
      (∫ x : α, |f x| ∂μ) ^ (3 : ℕ) := by
    exact pow_le_pow_left₀ (abs_nonneg _) (MeasureTheory.abs_integral_le_integral_abs) 3
  have hpow2 :
      (∫ x : α, |f x| ∂μ) ^ (3 : ℕ)
        ≤
      ∫ x : α, |f x| ^ (3 : ℝ) ∂μ := by
    have hnonneg :
        0 ≤ ∫ x : α, |f x| ^ (3 : ℝ) ∂μ := by
      exact MeasureTheory.integral_nonneg fun _ => by positivity
    have hpow :
        (∫ x : α, |f x| ∂μ) ^ (3 : ℕ)
          ≤
        ((∫ x : α, |f x| ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
      exact pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => abs_nonneg _) hL1 3
    have hcube :
        ((∫ x : α, |f x| ^ (3 : ℝ) ∂μ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ)
          =
        ∫ x : α, |f x| ^ (3 : ℝ) ∂μ := by
      simpa [one_div] using
        (Real.rpow_inv_natCast_pow hnonneg (show (3 : ℕ) ≠ 0 by norm_num))
    rwa [hcube] at hpow
  exact hpow1.trans hpow2

/-- Full Gaussian local cube input below the scalar inactive base-cube theorem. -/
def MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLam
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
        (∀ x : LongCodePoint q R,
          Integrable
            (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
              longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                (q := q) (R := R) γ d i h x z)
            (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) ∧
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperGaussianDim q R)
            (fun z =>
              longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                (q := q) (R := R) γ d i h x z))
          ≤
        (((1 : ℝ) / 6) ^ (3 : ℕ)) *
          (Real.sqrt q + 2) ^ (2 : ℕ) *
          (1 / (q : ℝ) - lam / Real.sqrt 3) ^ (3 : ℕ) *
          ((8 * Real.sqrt q) ^ d *
            (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

theorem
    mooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLam_of_gaussianPolyAbsDeviationCube
    {q : ℕ} [NeZero q]
    (hlocal :
      MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLam q) :
    MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLam q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i
  rcases hlocal γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf lam hlam hlam_quarter hlam_gap i with
    ⟨hlocal_int, hlocal_bound⟩
  refine ⟨?_, ?_⟩
  · intro x
    let e := longCodePaperGaussianEquiv q R
    let p : longCodePaperGaussianIndex q R → Prop := fun s => s.1 = i
    let μaSub : Measure ({s : longCodePaperGaussianIndex q R // p s} → ℝ) :=
      Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)
    let μa : Measure (LongCodePaperGaussianLabel q → ℝ) :=
      Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)
    let μr : Measure (longCodePaperGaussianInactiveIndex q R i → ℝ) :=
      Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
    let eSplit := MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : longCodePaperGaussianIndex q R => ℝ) p
    let F : (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun yr =>
      longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
        (q := q) (R := R) γ d i h x yr
    let Gsub :
        ({s : longCodePaperGaussianIndex q R // p s} → ℝ) →
          (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun ya yr =>
      longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
        (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i
          (fun a =>
            ya ((longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) i).symm a))
          yr)
    have hK_idx_int :
        Integrable
          (fun z : longCodePaperGaussianIndex q R → ℝ =>
            longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
              (q := q) (R := R) γ d i h x
              (fun j => z (e.symm j)))
          (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
      simpa [Gaussian.gaussianPi] using
        integrable_gaussianPi_comp_equiv
          (e := e)
          (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
            longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
              (q := q) (R := R) γ d i h x z)
          (hlocal_int x)
    have hmp_symm :
        MeasurePreserving eSplit.symm (μaSub.prod μr)
          (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
      simpa [eSplit, μaSub, μr, p] using
        (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
          (μ := fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1) p).symm
    have hG_prod_base :
        Integrable
          (fun w :
            (({s : longCodePaperGaussianIndex q R // p s} → ℝ) ×
              (longCodePaperGaussianInactiveIndex q R i → ℝ)) =>
            longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
              (q := q) (R := R) γ d i h x
              (fun j => eSplit.symm w (e.symm j)))
          (μaSub.prod μr) := by
      have hint := hmp_symm.integrable_comp_of_integrable hK_idx_int
      exact hint
    have hG_prod :
        Integrable (Function.uncurry Gsub) (μaSub.prod μr) := by
      refine hG_prod_base.congr ?_
      filter_upwards with w
      rcases w with ⟨ya, yr⟩
      have hsplit :
          (fun j => eSplit.symm (ya, yr) (e.symm j))
            =
          longCodePaperGaussianSplitAssemble (q := q) (R := R) i
            (fun a =>
              ya ((longCodePaperGaussianActiveSubtypeEquiv
                (q := q) (R := R) i).symm a))
            yr := by
        have hidx :=
          congrArg
            (fun f : longCodePaperGaussianIndex q R → ℝ =>
              fun j => f (e.symm j))
            (piEquivPiSubtypeProd_symm_eq_longCodePaperGaussianSplitAssemble
              (q := q) (R := R) (k := i) (a := ya) (b := yr))
        change
          (fun j => eSplit.symm (ya, yr) (e.symm j))
            =
          (fun j =>
            longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) i
              (fun u =>
                ya ((longCodePaperGaussianActiveSubtypeEquiv
                  (q := q) (R := R) i).symm u))
              yr (e.symm j))
        exact hidx
      rw [show (fun j => eSplit.symm (ya, yr) (e.symm j)) =
          longCodePaperGaussianSplitAssemble (q := q) (R := R) i
            (fun a =>
              ya ((longCodePaperGaussianActiveSubtypeEquiv
                (q := q) (R := R) i).symm a))
            yr from hsplit]
      simp [Function.uncurry, Gsub]
    have hright_int :
        Integrable (fun yr => ∫ ya, Gsub ya yr ∂μaSub) μr := by
      simpa [Function.uncurry, μaSub, μr] using hG_prod.integral_prod_right
    have hpoint :
        F ≤ᵐ[μr] fun yr => ∫ ya, Gsub ya yr ∂μaSub := by
      filter_upwards [hG_prod.prod_left_ae] with yr hsec
      have hsec_label :
          Integrable
            (fun ya : LongCodePaperGaussianLabel q → ℝ =>
              longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                (q := q) (R := R) γ d i h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr))
            μa := by
        simpa [Gsub, μaSub, μa, p] using
          (integrable_gaussianPi_comp_equiv
            (e := (longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) i).symm)
            (F := fun ya : {s : longCodePaperGaussianIndex q R // p s} → ℝ =>
              Gsub ya yr)
            hsec)
      let poly : (LongCodePaperGaussianLabel q → ℝ) → ℝ := fun ya =>
        longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
      let dev : (LongCodePaperGaussianLabel q → ℝ) → ℝ := fun ya =>
        poly ya - 1 / (q : ℝ)
      have hD_meas :
          AEStronglyMeasurable dev μa := by
        simpa [dev, poly, μa] using
          aeStronglyMeasurable_longCodePaperCoordinateGaussianPoly_splitAssemble_sub_const
            (q := q) (R := R) γ d i h x yr
      have hD_cube_int :
          Integrable (fun ya : LongCodePaperGaussianLabel q → ℝ => |dev ya| ^ (3 : ℝ)) μa := by
        simpa [dev, poly, longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand, μa] using
          hsec_label
      have hD_int :
          Integrable dev μa := by
        have hD_mem3 :
            MeasureTheory.MemLp dev (ENNReal.ofReal (3 : ℝ)) μa :=
          by
            simpa [ENNReal.ofReal_ofNat] using
              memLp_three_of_integrable_norm_three_inactiveAbsDeviation μa dev hD_meas
                (by simpa [Real.norm_eq_abs] using hD_cube_int)
        exact MeasureTheory.memLp_one_iff_integrable.mp <|
          hD_mem3.mono_exponent (by norm_num : (1 : ENNReal) ≤ ENNReal.ofReal (3 : ℝ))
      have hD_eval :
          ∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa
            =
          longCodePaperCoordinateBase (q := q) (R := R) γ d i h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr) -
            1 / (q : ℝ) := by
        have hP_add :
            ∫ ya : LongCodePaperGaussianLabel q → ℝ, poly ya ∂μa
              =
            (∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa) + 1 / (q : ℝ) := by
          calc
            ∫ ya : LongCodePaperGaussianLabel q → ℝ, poly ya ∂μa
              =
            ∫ ya : LongCodePaperGaussianLabel q → ℝ, (dev ya + 1 / (q : ℝ)) ∂μa := by
                refine integral_congr_ae ?_
                filter_upwards with ya
                simp [dev, poly]
            _ =
            (∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa) +
              (∫ _ : LongCodePaperGaussianLabel q → ℝ, (1 / (q : ℝ)) ∂μa) := by
                rw [MeasureTheory.integral_add hD_int (integrable_const _)]
            _ = (∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa) + 1 / (q : ℝ) := by
                simp [μa]
        have hbase :=
          integral_longCodePaperCoordinateGaussianPoly_splitAssemble_eq_base
            (q := q) (R := R) γ d i h x yr
        linarith
      have hsub_to_label :
          (∫ ya, Gsub ya yr ∂μaSub)
            =
          ∫ ya : LongCodePaperGaussianLabel q → ℝ,
            longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
              (q := q) (R := R) γ d i h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
          ∂μa := by
        symm
        simpa [Gsub, μaSub, μa, p] using
          (integral_gaussianPi_comp_equiv
            (e := (longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) i).symm)
            (F := fun ya : {s : longCodePaperGaussianIndex q R // p s} → ℝ =>
              Gsub ya yr))
      calc
        F yr
          =
        |∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa| ^ (3 : ℕ) := by
            change
              |longCodePaperCoordinateBase (q := q) (R := R) γ d i h x
                  (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr) -
                1 / (q : ℝ)| ^ (3 : ℕ)
                =
              |∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa| ^ (3 : ℕ)
            rw [hD_eval]
        _ ≤ ∫ ya : LongCodePaperGaussianLabel q → ℝ, |dev ya| ^ (3 : ℝ) ∂μa := by
            exact abs_integral_pow_three_le_integral_abs_pow_three_of_isProbability
              μa dev hD_meas hD_cube_int
        _ =
        (∫ ya, Gsub ya yr ∂μaSub) := by
            calc
              ∫ ya : LongCodePaperGaussianLabel q → ℝ, |dev ya| ^ (3 : ℝ) ∂μa
                =
              ∫ ya : LongCodePaperGaussianLabel q → ℝ,
                longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                  (q := q) (R := R) γ d i h x
                  (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
              ∂μa := by
                  refine integral_congr_ae ?_
                  filter_upwards with ya
                  simp [dev, poly, longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand]
              _ = (∫ ya, Gsub ya yr ∂μaSub) := hsub_to_label.symm
    have hF_meas :
        Measurable F := by
      simpa [F, longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand] using
        (measurable_longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
          (q := q) (R := R) γ d i h x).pow_const 3
    have hF_int :
        Integrable F μr := by
      refine Integrable.mono' hright_int hF_meas.aestronglyMeasurable ?_
      filter_upwards [hpoint] with yr hyr
      have hF_nonneg :
          0 ≤ F yr := by
        exact longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand_nonneg
          (q := q) (R := R) γ d i h x yr
      simpa [Real.norm_eq_abs, abs_of_nonneg hF_nonneg] using hyr
    exact hF_int
  · calc
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
            (q := q) (R := R) γ d i h x yr
          ∂(Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
              (q := q) (R := R) γ d i h x z)) := by
          refine Slice.avg_le_avg_of_mono ?_
          intro x hx
          let e := longCodePaperGaussianEquiv q R
          let p : longCodePaperGaussianIndex q R → Prop := fun s => s.1 = i
          let μaSub : Measure ({s : longCodePaperGaussianIndex q R // p s} → ℝ) :=
            Measure.pi (fun _ : {s : longCodePaperGaussianIndex q R // p s} => gaussianReal 0 1)
          let μa : Measure (LongCodePaperGaussianLabel q → ℝ) :=
            Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)
          let μr : Measure (longCodePaperGaussianInactiveIndex q R i → ℝ) :=
            Measure.pi (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)
          let eSplit := MeasurableEquiv.piEquivPiSubtypeProd
            (fun _ : longCodePaperGaussianIndex q R => ℝ) p
          let F : (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun yr =>
            longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
              (q := q) (R := R) γ d i h x yr
          let Gsub :
              ({s : longCodePaperGaussianIndex q R // p s} → ℝ) →
                (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun ya yr =>
            longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
              (q := q) (R := R) γ d i h x
              (longCodePaperGaussianSplitAssemble (q := q) (R := R) i
                (fun a =>
                  ya ((longCodePaperGaussianActiveSubtypeEquiv
                    (q := q) (R := R) i).symm a))
                yr)
          have hK_idx_int :
              Integrable
                (fun z : longCodePaperGaussianIndex q R → ℝ =>
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x
                    (fun j => z (e.symm j)))
                (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
            simpa [Gaussian.gaussianPi] using
              integrable_gaussianPi_comp_equiv
                (e := e)
                (F := fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x z)
                (hlocal_int x)
          have hmp_symm :
              MeasurePreserving eSplit.symm (μaSub.prod μr)
                (Measure.pi (fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1)) := by
            simpa [eSplit, μaSub, μr, p] using
              (MeasureTheory.measurePreserving_piEquivPiSubtypeProd
                (μ := fun _ : longCodePaperGaussianIndex q R => gaussianReal 0 1) p).symm
          have hG_prod_base :
              Integrable
                (fun w :
                  (({s : longCodePaperGaussianIndex q R // p s} → ℝ) ×
                    (longCodePaperGaussianInactiveIndex q R i → ℝ)) =>
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x
                    (fun j => eSplit.symm w (e.symm j)))
                (μaSub.prod μr) := by
            have hint := hmp_symm.integrable_comp_of_integrable hK_idx_int
            exact hint
          have hG_prod :
              Integrable (Function.uncurry Gsub) (μaSub.prod μr) := by
            refine hG_prod_base.congr ?_
            filter_upwards with w
            rcases w with ⟨ya, yr⟩
            have hsplit :
                (fun j => eSplit.symm (ya, yr) (e.symm j))
                  =
                longCodePaperGaussianSplitAssemble (q := q) (R := R) i
                  (fun a =>
                    ya ((longCodePaperGaussianActiveSubtypeEquiv
                      (q := q) (R := R) i).symm a))
                  yr := by
              have hidx :=
                congrArg
                  (fun f : longCodePaperGaussianIndex q R → ℝ =>
                    fun j => f (e.symm j))
                  (piEquivPiSubtypeProd_symm_eq_longCodePaperGaussianSplitAssemble
                    (q := q) (R := R) (k := i) (a := ya) (b := yr))
              change
                (fun j => eSplit.symm (ya, yr) (e.symm j))
                  =
                (fun j =>
                  longCodePaperGaussianSplitAssembleIndex (q := q) (R := R) i
                    (fun u =>
                      ya ((longCodePaperGaussianActiveSubtypeEquiv
                        (q := q) (R := R) i).symm u))
                    yr (e.symm j))
              exact hidx
            rw [show (fun j => eSplit.symm (ya, yr) (e.symm j)) =
                longCodePaperGaussianSplitAssemble (q := q) (R := R) i
                  (fun a =>
                    ya ((longCodePaperGaussianActiveSubtypeEquiv
                      (q := q) (R := R) i).symm a))
                  yr from hsplit]
            simp [Function.uncurry, Gsub]
          have hright_int :
              Integrable (fun yr => ∫ ya, Gsub ya yr ∂μaSub) μr := by
            simpa [Function.uncurry, μaSub, μr] using hG_prod.integral_prod_right
          have hpoint :
              F ≤ᵐ[μr] fun yr => ∫ ya, Gsub ya yr ∂μaSub := by
            filter_upwards [hG_prod.prod_left_ae] with yr hsec
            have hsec_label :
                Integrable
                  (fun ya : LongCodePaperGaussianLabel q → ℝ =>
                    longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                      (q := q) (R := R) γ d i h x
                      (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr))
                  μa := by
              simpa [Gsub, μaSub, μa, p] using
                (integrable_gaussianPi_comp_equiv
                  (e := (longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) i).symm)
                  (F := fun ya : {s : longCodePaperGaussianIndex q R // p s} → ℝ =>
                    Gsub ya yr)
                  hsec)
            let poly : (LongCodePaperGaussianLabel q → ℝ) → ℝ := fun ya =>
              longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d i h x
                (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
            let dev : (LongCodePaperGaussianLabel q → ℝ) → ℝ := fun ya =>
              poly ya - 1 / (q : ℝ)
            have hD_meas :
                AEStronglyMeasurable dev μa := by
              simpa [dev, poly, μa] using
                aeStronglyMeasurable_longCodePaperCoordinateGaussianPoly_splitAssemble_sub_const
                  (q := q) (R := R) γ d i h x yr
            have hD_cube_int :
                Integrable (fun ya : LongCodePaperGaussianLabel q → ℝ => |dev ya| ^ (3 : ℝ)) μa := by
              simpa [dev, poly, longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand, μa] using
                hsec_label
            have hD_int :
                Integrable dev μa := by
              have hD_mem3 :
                  MeasureTheory.MemLp dev (ENNReal.ofReal (3 : ℝ)) μa :=
                by
                  simpa [ENNReal.ofReal_ofNat] using
                    memLp_three_of_integrable_norm_three_inactiveAbsDeviation μa dev hD_meas
                      (by simpa [Real.norm_eq_abs] using hD_cube_int)
              exact MeasureTheory.memLp_one_iff_integrable.mp <|
                hD_mem3.mono_exponent (by norm_num : (1 : ENNReal) ≤ ENNReal.ofReal (3 : ℝ))
            have hD_eval :
                ∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa
                  =
                longCodePaperCoordinateBase (q := q) (R := R) γ d i h x
                  (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr) -
                  1 / (q : ℝ) := by
              have hP_add :
                  ∫ ya : LongCodePaperGaussianLabel q → ℝ, poly ya ∂μa
                    =
                  (∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa) + 1 / (q : ℝ) := by
                calc
                  ∫ ya : LongCodePaperGaussianLabel q → ℝ, poly ya ∂μa
                    =
                  ∫ ya : LongCodePaperGaussianLabel q → ℝ, (dev ya + 1 / (q : ℝ)) ∂μa := by
                      refine integral_congr_ae ?_
                      filter_upwards with ya
                      simp [dev, poly]
                  _ =
                  (∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa) +
                    (∫ _ : LongCodePaperGaussianLabel q → ℝ, (1 / (q : ℝ)) ∂μa) := by
                      rw [MeasureTheory.integral_add hD_int (integrable_const _)]
                  _ = (∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa) + 1 / (q : ℝ) := by
                      simp [μa]
              have hbase :=
                integral_longCodePaperCoordinateGaussianPoly_splitAssemble_eq_base
                  (q := q) (R := R) γ d i h x yr
              linarith
            have hsub_to_label :
                (∫ ya, Gsub ya yr ∂μaSub)
                  =
                ∫ ya : LongCodePaperGaussianLabel q → ℝ,
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x
                    (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
                ∂μa := by
              symm
              simpa [Gsub, μaSub, μa, p] using
                (integral_gaussianPi_comp_equiv
                  (e := (longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) i).symm)
                  (F := fun ya : {s : longCodePaperGaussianIndex q R // p s} → ℝ =>
                    Gsub ya yr))
            calc
              F yr
                =
              |∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa| ^ (3 : ℕ) := by
                  change
                    |longCodePaperCoordinateBase (q := q) (R := R) γ d i h x
                        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr) -
                      1 / (q : ℝ)| ^ (3 : ℕ)
                      =
                    |∫ ya : LongCodePaperGaussianLabel q → ℝ, dev ya ∂μa| ^ (3 : ℕ)
                  rw [hD_eval]
              _ ≤ ∫ ya : LongCodePaperGaussianLabel q → ℝ, |dev ya| ^ (3 : ℝ) ∂μa := by
                  exact abs_integral_pow_three_le_integral_abs_pow_three_of_isProbability
                    μa dev hD_meas hD_cube_int
              _ =
              (∫ ya, Gsub ya yr ∂μaSub) := by
                  calc
                    ∫ ya : LongCodePaperGaussianLabel q → ℝ, |dev ya| ^ (3 : ℝ) ∂μa
                      =
                    ∫ ya : LongCodePaperGaussianLabel q → ℝ,
                      longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                        (q := q) (R := R) γ d i h x
                        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
                    ∂μa := by
                        refine integral_congr_ae ?_
                        filter_upwards with ya
                        simp [dev, poly, longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand]
                    _ = (∫ ya, Gsub ya yr ∂μaSub) := hsub_to_label.symm
          have hF_meas :
              Measurable F := by
            simpa [F, longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand] using
              (measurable_longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
                (q := q) (R := R) γ d i h x).pow_const 3
          have hF_int :
              Integrable F μr := by
            refine Integrable.mono' hright_int hF_meas.aestronglyMeasurable ?_
            filter_upwards [hpoint] with yr hyr
            have hF_nonneg :
                0 ≤ F yr := by
              exact longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand_nonneg
                (q := q) (R := R) γ d i h x yr
            simpa [Real.norm_eq_abs, abs_of_nonneg hF_nonneg] using hyr
          have houter_int :
              Integrable (fun ya => ∫ yr, Gsub ya yr ∂μr) μaSub := by
            simpa [Function.uncurry, μaSub, μr] using hG_prod.integral_prod_left
          have hswap :
              ∫ yr, ∫ ya, Gsub ya yr ∂μaSub ∂μr
                =
              ∫ ya, ∫ yr, Gsub ya yr ∂μr ∂μaSub := by
            simpa [Function.uncurry, μaSub, μr] using
              (MeasureTheory.integral_integral_swap (μ := μaSub) (ν := μr) (f := Gsub) hG_prod).symm
          have houter_eq :
              (∫ ya, ∫ yr, Gsub ya yr ∂μr ∂μaSub)
                =
              ∫ ya : LongCodePaperGaussianLabel q → ℝ,
                ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x
                    (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
                ∂μr
              ∂μa := by
            symm
            simpa [Gsub, μaSub, μa, μr, p] using
              (integral_gaussianPi_comp_equiv
                (e := (longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) i).symm)
                (F := fun ya : {s : longCodePaperGaussianIndex q R // p s} → ℝ =>
                  ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, Gsub ya yr ∂μr))
          have hfull_eq :
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x z)
                =
              ∫ ya : LongCodePaperGaussianLabel q → ℝ,
                ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x
                    (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
                ∂μr
              ∂μa := by
            calc
              Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x z)
                =
              ∫ ya : LongCodePaperGaussianLabel q → ℝ,
                ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                  |longCodePaperCoordinateBase (q := q) (R := R) γ d i h x
                      (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr) +
                    ∑ a : LongCodePaperGaussianLabel q,
                      longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d i h a x
                        (longCodePaperGaussianSplitAssemble
                          (q := q) (R := R) i (fun _ => 0) yr) *
                        ya a - 1 / (q : ℝ)| ^ (3 : ℕ)
                ∂μr
              ∂μa := by
                  simpa [longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand, μa, μr] using
                    gaussianMean_longCodePaperCoordinateGaussianEval_eq_split_of_integrable
                      (q := q) (R := R) γ d i h
                      (fun t : ℝ => |t - 1 / (q : ℝ)| ^ (3 : ℕ)) x (hlocal_int x)
              _ =
              ∫ ya : LongCodePaperGaussianLabel q → ℝ,
                ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x
                    (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
                ∂μr
              ∂μa := by
                  refine integral_congr_ae ?_
                  filter_upwards with ya
                  refine integral_congr_ae ?_
                  filter_upwards with yr
                  simpa [longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand] using
                    longCodePaperCoordinateGaussianPointwise_splitAssemble_eq
                      (q := q) (R := R) γ d i h
                      (fun t : ℝ => |t - 1 / (q : ℝ)| ^ (3 : ℕ)) x ya yr |>.symm
          calc
            ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, F yr ∂μr
              ≤
            ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
              ∫ ya, Gsub ya yr ∂μaSub ∂μr := by
                exact MeasureTheory.integral_mono_ae hF_int hright_int hpoint
            _ = Gaussian.gaussianMean (longCodePaperGaussianDim q R)
                (fun z =>
                  longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
                    (q := q) (R := R) γ d i h x z) := by
                rw [hswap, houter_eq, ← hfull_eq]
    _ ≤
      (((1 : ℝ) / 6) ^ (3 : ℕ)) *
        (Real.sqrt q + 2) ^ (2 : ℕ) *
        (1 / (q : ℝ) - lam / Real.sqrt 3) ^ (3 : ℕ) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := hlocal_bound

end

end UniqueGames.ConstantRegime
