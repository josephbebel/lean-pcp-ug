import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Weighted
import UniqueGames.ConstantRegime.Coordinates.Inactive.AbsDeviationCubeConditional

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Centered

Conditional centered common-part reduction below the selected-`lam`, fixed-`γ = mooPaperWolffGamma q`
inactive weighted corrected-mass theorem.

The centered cube increment is

`E_act |P - 1 / q|^3 - |B - 1 / q|^3`,

where `B` is the inactive common part obtained by averaging over the active Gaussian block.
This file records that centered integrand, proves its Jensen nonnegativity, and packages the
reduction from:

* a local pointwise lower bound by `3 * |B - 1 / q| * V`, and
* an averaged upper bound on the centered increment,

to the selected inactive weighted corrected-mass theorem at Wolff `γ`.
The local lower-bound premise is contradicted by the `q = 3` witness in
`ConcreteDirectExplicitZetaQuadraticSelectedLamWolffGammaLabelImGapObstruction`: its centered
increment vanishes while its weighted contribution is positive. Jensen nonnegativity and the
conditional algebraic reduction do not supply that premise.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

/-- Centered inactive-slice cube increment:
active Gaussian cube moment minus the common-part cube moment. -/
def longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) : ℝ :=
  (∫ ya : LongCodePaperGaussianLabel q → ℝ,
      longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
        (q := q) (R := R) γ d i h x
        (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
      ∂(Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) -
    longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
      (q := q) (R := R) γ d i h x yr

lemma measurable_longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R) :
    Measurable
      (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
        longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
          (q := q) (R := R) γ d i h x yr) := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
  exact
    (measurable_longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
      (q := q) (R := R) γ d i h x).mul
      (measurable_longCodePaperCoordinateActiveLabelNormSqMass_splitAssemble_zeroActive
        (q := q) (R := R) γ d i h x)

lemma longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ) :
    0 ≤ longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
      (q := q) (R := R) γ d i h x yr := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
  exact mul_nonneg
    (longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
      (q := q) (R := R) γ d i h x yr)
    (longCodePaperCoordinateActiveLabelNormSqMass_nonneg
      (q := q) (R := R) γ d i h x
      (longCodePaperGaussianSplitAssemble (q := q) (R := R) i (fun _ => 0) yr))

lemma
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ)
    (hactive_int :
      Integrable
        (fun ya : LongCodePaperGaussianLabel q → ℝ =>
          longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
            (q := q) (R := R) γ d i h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr))
        (Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1))) :
    0 ≤ longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
      (q := q) (R := R) γ d i h x yr := by
  let μa : Measure (LongCodePaperGaussianLabel q → ℝ) :=
    Measure.pi (fun _ : LongCodePaperGaussianLabel q => gaussianReal 0 1)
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
      hactive_int
  have hD_int :
      Integrable dev μa := by
    have hD_mem3 :
        MeasureTheory.MemLp dev (ENNReal.ofReal (3 : ℝ)) μa := by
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
  have hJensen :
      longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
          (q := q) (R := R) γ d i h x yr
        ≤
      ∫ ya : LongCodePaperGaussianLabel q → ℝ,
        longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
        ∂μa := by
    calc
      longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
          (q := q) (R := R) γ d i h x yr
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
      ∫ ya : LongCodePaperGaussianLabel q → ℝ,
        longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
          (q := q) (R := R) γ d i h x
          (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
        ∂μa := by
          refine integral_congr_ae ?_
          filter_upwards with ya
          simp [dev, poly, longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand]
  unfold longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
  linarith

lemma integrable_and_integral_longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrement_le_gaussianMean
    {q R : ℕ} [NeZero q] [NeZero R]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (hlocal_int :
      Integrable
        (fun z : Fin (longCodePaperGaussianDim q R) → ℝ =>
          longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
            (q := q) (R := R) γ d i h x z)
        (Gaussian.gaussianPi (longCodePaperGaussianDim q R))) :
    Integrable
        (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
            (q := q) (R := R) γ d i h x yr)
        (Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)) ∧
      ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
          (q := q) (R := R) γ d i h x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))
        ≤
      Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
            (q := q) (R := R) γ d i h x z) := by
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
  let Γ :
      (longCodePaperGaussianInactiveIndex q R i → ℝ) → ℝ := fun yr =>
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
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
        hlocal_int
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
            (fun a =>
              ya ((longCodePaperGaussianActiveSubtypeEquiv
                (q := q) (R := R) i).symm a))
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
    have hsec_nonneg :
        0 ≤
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
            (q := q) (R := R) γ d i h x yr := by
      exact
        longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand_nonneg
          (q := q) (R := R) γ d i h x yr hsec_label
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
  have hsub_to_label_eq :
      ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
        (∫ ya, Gsub ya yr ∂μaSub)
          =
        ∫ ya : LongCodePaperGaussianLabel q → ℝ,
          longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
            (q := q) (R := R) γ d i h x
            (longCodePaperGaussianSplitAssemble (q := q) (R := R) i ya yr)
        ∂μa := by
    intro yr
    symm
    simpa [Gsub, μaSub, μa, p] using
      (integral_gaussianPi_comp_equiv
        (e := (longCodePaperGaussianActiveSubtypeEquiv (q := q) (R := R) i).symm)
        (F := fun ya : {s : longCodePaperGaussianIndex q R // p s} → ℝ =>
          Gsub ya yr))
  have hΓ_eq :
      Γ = fun yr => (∫ ya, Gsub ya yr ∂μaSub) - F yr := by
    funext yr
    dsimp [Γ, F, longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand]
    rw [hsub_to_label_eq yr]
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
  have hΓ_int :
      Integrable Γ μr := by
    rw [hΓ_eq]
    exact hright_int.sub hF_int
  have hΓ_le :
      Γ ≤ᵐ[μr] fun yr => ∫ ya, Gsub ya yr ∂μaSub := by
    rw [hΓ_eq]
    filter_upwards with yr
    have hF_nonneg :
        0 ≤ F yr := by
      exact longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand_nonneg
        (q := q) (R := R) γ d i h x yr
    exact sub_le_self _ hF_nonneg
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
              (fun t : ℝ => |t - 1 / (q : ℝ)| ^ (3 : ℕ)) x hlocal_int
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
  refine ⟨hΓ_int, ?_⟩
  calc
    ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ, Γ yr ∂μr
      ≤
    ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
      ∫ ya, Gsub ya yr ∂μaSub ∂μr := by
        exact MeasureTheory.integral_mono_ae hΓ_int hright_int hΓ_le
    _ = Gaussian.gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
            (q := q) (R := R) γ d i h x z) := by
        rw [hswap, houter_eq, ← hfull_eq]

lemma selectedCenteredGaussianPolyAbsDeviationCubeCoeff_le
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (η : ℝ) (hη : 0 < η) :
    (((1 : ℝ) / 6) ^ (3 : ℕ)) *
        (Real.sqrt q + 2) ^ (2 : ℕ) *
        (1 / (q : ℝ) - mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3) ^ (3 : ℕ)
      ≤
    (3 * (1 / (q : ℝ) - mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3)) *
      ((1 : ℝ) / 6) := by
  let gap : ℝ := 1 / (q : ℝ) - mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.2 (mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη)
  have hgap_le_inv : gap ≤ 1 / (q : ℝ) := by
    dsimp [gap]
    have hlam_nonneg : 0 ≤ mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3 := by
      exact div_nonneg
        (le_of_lt (mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη))
        (by positivity)
    linarith
  have hsqrt_ge_one : 1 ≤ Real.sqrt q := by
    have h1_le_q_nat : 1 ≤ q := le_trans (by decide) hq
    have h1_le_q : (1 : ℝ) ≤ q := by exact_mod_cast h1_le_q_nat
    exact Real.one_le_sqrt.2 h1_le_q
  have hsqrt_le : Real.sqrt q + 2 ≤ 3 * Real.sqrt q := by
    nlinarith
  have hsquare :
      (Real.sqrt q + 2) ^ (2 : ℕ) ≤ 9 * (q : ℝ) := by
    have hq_nonneg : 0 ≤ (q : ℝ) := by positivity
    have hsqrt_sq : (Real.sqrt q) ^ (2 : ℕ) = (q : ℝ) := by
      exact Real.sq_sqrt hq_nonneg
    have hleft_nonneg : 0 ≤ Real.sqrt q + 2 := by positivity
    have hright_nonneg : 0 ≤ 3 * Real.sqrt q := by positivity
    have hsquare_mul :
        (Real.sqrt q + 2) * (Real.sqrt q + 2)
          ≤
        (3 * Real.sqrt q) * (3 * Real.sqrt q) := by
      exact mul_le_mul hsqrt_le hsqrt_le hleft_nonneg hright_nonneg
    calc
      (Real.sqrt q + 2) ^ (2 : ℕ)
        = (Real.sqrt q + 2) * (Real.sqrt q + 2) := by ring
      _ ≤ (3 * Real.sqrt q) * (3 * Real.sqrt q) := hsquare_mul
      _ = 9 * ((Real.sqrt q) ^ (2 : ℕ)) := by ring
      _ = 9 * (q : ℝ) := by rw [hsqrt_sq]
  have hgap_sq :
      gap ^ (2 : ℕ) ≤ (1 / (q : ℝ)) ^ (2 : ℕ) := by
    nlinarith
  have hprod_le :
      (Real.sqrt q + 2) ^ (2 : ℕ) * gap ^ (2 : ℕ) ≤ 9 := by
    have haux :
        (Real.sqrt q + 2) ^ (2 : ℕ) * gap ^ (2 : ℕ)
          ≤
        (9 * (q : ℝ)) * ((1 / (q : ℝ)) ^ (2 : ℕ)) := by
      gcongr
    have hq_pos : 0 < (q : ℝ) := by
      exact_mod_cast Nat.pos_of_neZero q
    have hfinal :
        (9 * (q : ℝ)) * ((1 / (q : ℝ)) ^ (2 : ℕ)) ≤ 9 := by
      have hq_inv_le_one : 1 / (q : ℝ) ≤ 1 := by
        have h1_le_q_nat : 1 ≤ q := le_trans (by decide) hq
        have h1_le_q : (1 : ℝ) ≤ q := by exact_mod_cast h1_le_q_nat
        simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by positivity) h1_le_q
      calc
        (9 * (q : ℝ)) * ((1 / (q : ℝ)) ^ (2 : ℕ))
          = 9 * (1 / (q : ℝ)) := by
              field_simp [pow_two, hq_pos.ne']
        _ ≤ 9 * 1 := by gcongr
        _ = 9 := by ring
    exact le_trans haux hfinal
  have hhalf :
      (((1 : ℝ) / 6) ^ (3 : ℕ)) *
          ((Real.sqrt q + 2) ^ (2 : ℕ) * gap ^ (2 : ℕ))
        ≤
      (1 / 2 : ℝ) := by
    have hconst_nonneg : 0 ≤ (((1 : ℝ) / 6) ^ (3 : ℕ)) := by positivity
    have htmp := mul_le_mul_of_nonneg_left hprod_le hconst_nonneg
    have hconst_eval :
        (((1 : ℝ) / 6) ^ (3 : ℕ)) * (9 : ℝ) = (1 / 24 : ℝ) := by norm_num
    calc
      (((1 : ℝ) / 6) ^ (3 : ℕ)) * ((Real.sqrt q + 2) ^ (2 : ℕ) * gap ^ (2 : ℕ))
        ≤
      (((1 : ℝ) / 6) ^ (3 : ℕ)) * (9 : ℝ) := htmp
      _ = (1 / 24 : ℝ) := hconst_eval
      _ ≤ (1 / 2 : ℝ) := by norm_num
  calc
    (((1 : ℝ) / 6) ^ (3 : ℕ)) *
        (Real.sqrt q + 2) ^ (2 : ℕ) *
        gap ^ (3 : ℕ)
      =
    gap *
      ((((1 : ℝ) / 6) ^ (3 : ℕ)) *
        ((Real.sqrt q + 2) ^ (2 : ℕ) * gap ^ (2 : ℕ))) := by
          ring
    _ ≤ gap * (1 / 2 : ℝ) := by
          gcongr
    _ = (3 * gap) * ((1 : ℝ) / 6) := by
          ring

/-- Proposed local common-part lower bound at fixed Wolff `γ`, contradicted by the `q = 3`
label-imaginary-gap witness. -/
def MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma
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
      ∀ i : Fin R,
        ∀ x : LongCodePoint q R,
          ∀ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
            3 *
                longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ≤
            longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr

/-- Averaged centered common-part cube increment theorem at selected `lam` and Wolff `γ`. -/
def MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementBoundConcreteQLinkedLamSelectedAtWolffGamma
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
                longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
                  (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr)
              (Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1))) ∧
          Probability.avg (fun x : LongCodePoint q R =>
            ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
              longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
              ∂(Measure.pi
                (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
            ≤
          (3 * (1 / (q : ℝ) -
              mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3)) *
            ((1 : ℝ) / 6) *
            ((8 * Real.sqrt q) ^ d *
              (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))

theorem
    mooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementBoundConcreteQLinkedLamSelectedAtWolffGamma_of_gaussianPolyAbsDeviationCube
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hlocal :
      MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma q) :
    MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  rcases hlocal η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf i with ⟨hlocal_int, hlocal_bound⟩
  refine ⟨?_, ?_⟩
  · intro x
    exact
      (integrable_and_integral_longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrement_le_gaussianMean
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x (hlocal_int x)).1
  · calc
      Probability.avg (fun x : LongCodePoint q R =>
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
          ∂(Measure.pi
            (fun _ : longCodePaperGaussianInactiveIndex q R i => gaussianReal 0 1)))
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperGaussianDim q R)
          (fun z =>
            longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x z)) := by
            refine Slice.avg_le_avg_of_mono ?_
            intro x _
            exact
              (integrable_and_integral_longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrement_le_gaussianMean
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x (hlocal_int x)).2
      _ ≤
      (3 * (1 / (q : ℝ) -
          mooExplicitZetaConcreteQLinkedLamSelected q η / Real.sqrt 3)) *
        ((1 : ℝ) / 6) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
            have hD_nonneg :
                0 ≤
                  ((8 * Real.sqrt q) ^ d *
                    (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
              have hInf_nonneg :
                  0 ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
                exact longCodeLowDegreeInfluence_nonneg_mixedPrefix (q := q) (R := R) d i h
              exact mul_nonneg (by positivity) (Real.rpow_nonneg hInf_nonneg _)
            have hcoeff :=
              selectedCenteredGaussianPolyAbsDeviationCubeCoeff_le
                (q := q) hq η hη
            exact
              le_trans hlocal_bound (mul_le_mul_of_nonneg_right hcoeff hD_nonneg)

lemma longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_gapInvThird_mul_centeredIncrement
    {q R : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (lam : ℝ) (hlam : 0 < lam) (hlam_quarter : lam ≤ (1 : ℝ) / 4)
    (hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ))
    (yr : longCodePaperGaussianInactiveIndex q R i → ℝ)
    (hlocal :
      3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ≤
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr) :
    longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h
        (mooExplicitZetaWitness lam) x yr
      ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / (3 * (1 / (q : ℝ) - lam / Real.sqrt 3))) *
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
  let gap : ℝ := 1 / (q : ℝ) - lam / Real.sqrt 3
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    exact sub_pos.2 hlam_gap
  have hconst_nonneg :
      0 ≤
        (mooExplicitZetaWitnessThirdDerivConst / lam) * (1 / gap) := by
    have hthird_nonneg : 0 ≤ mooExplicitZetaWitnessThirdDerivConst := by
      dsimp [mooExplicitZetaWitnessThirdDerivConst]
      positivity
    exact mul_nonneg
      (div_nonneg hthird_nonneg (le_of_lt hlam))
      (one_div_nonneg.2 (le_of_lt hgap_pos))
  have hweighted_le :
      longCodePaperCoordinateInactiveBaseAbsDeviationWeightedIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ≤
      (1 / (3 : ℝ)) *
        longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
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
        longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
          (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr) := by
            gcongr
    _ =
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / (3 * gap)) *
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
          field_simp [hgap_pos.ne']

theorem
    mooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_centeredIncrement
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hlocal :
      MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLocalLowerAtWolffGamma q)
    (hcentered :
      MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementBoundConcreteQLinkedLamSelectedAtWolffGamma q) :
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
  rcases hcentered η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf i with
    ⟨hcentered_int, hcentered_bound⟩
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
            longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
            ∂μr := by
    intro x
    have hright_int :
        Integrable
          (fun yr : longCodePaperGaussianInactiveIndex q R i → ℝ =>
            (mooExplicitZetaWitnessThirdDerivConst / lam) *
              (1 / (3 * gap)) *
              longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
                (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr)
          μr := by
      exact (hcentered_int x).const_mul _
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
            longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
              (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr := by
      intro yr
      exact
        longCodePaperCoordinateInactiveCorrectedQuadraticMassIntegrand_le_gapInvThird_mul_centeredIncrement
          (q := q) (R := R) hq d i h x lam hlam hlam_quarter hlam_gap yr
          (hlocal d τ hτ0 hτ1 h hh0 hh1 hmean hinf i x yr)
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
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
        ∂μr := by
          exact MeasureTheory.integral_mono_of_nonneg hleft_nonneg hright_int
            (Filter.Eventually.of_forall hpoint)
      _ =
      (mooExplicitZetaWitnessThirdDerivConst / lam) *
        (1 / (3 * gap)) *
        ∫ yr : longCodePaperGaussianInactiveIndex q R i → ℝ,
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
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
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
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
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
            (q := q) (R := R) (mooPaperWolffGamma q) d i h x yr
          ∂μr) := by
          rw [Probability.avg_const_mul]
    _ ≤
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      (1 / (3 * gap)) *
      ((3 * gap) * ((1 : ℝ) / 6) *
        ((8 * Real.sqrt q) ^ d *
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ)))) := by
          exact mul_le_mul_of_nonneg_left hcentered_bound hconst_nonneg
    _ =
    (mooExplicitZetaWitnessThirdDerivConst / lam) *
      ((1 : ℝ) / 6) *
      ((8 * Real.sqrt q) ^ d *
        (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
          field_simp [hgap_pos.ne']

end

end UniqueGames.ConstantRegime
