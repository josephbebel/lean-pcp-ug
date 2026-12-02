import UniqueGames.ConstantRegime.Coordinates.Inactive.AbsDeviationCubeConditional
import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Base

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.Conditional

Selected-`lam`, fixed-`γ` conditional-expectation reduction from the full Gaussian local cube
theorem to the inactive base cube theorem.

Specializing the all-`γ` / all-`lam` conditional reduction gives an implication from the
local cube-bound premise

`MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma q`.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators

noncomputable section

theorem
    mooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_gaussianPolyAbsDeviationCubeSelectedAtWolffGamma
    {q : ℕ} [NeZero q]
    (hlocal :
      MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma q) :
    MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  intro η hη d τ hτ0 hτ1 R _ h hh0 hh1 hmean hinf i
  let γ : ℝ := mooPaperWolffGamma q
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected q η
  have hγ0 : 0 < γ := by
    simpa [γ] using mooPaperWolffGamma_pos q
  have hγ1 : γ < 1 := by
    simpa [γ] using mooPaperWolffGamma_lt_one q
  have hlam : 0 < lam := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_pos (q := q) hη
  have hlam_quarter : lam ≤ (1 : ℝ) / 4 := by
    simpa [lam] using
      mooExplicitZetaConcreteQLinkedLamSelected_le_one_quarter (q := q) hη
  have hlam_gap : lam / Real.sqrt 3 < 1 / (q : ℝ) := by
    simpa [lam] using mooExplicitZetaConcreteQLinkedLamSelected_gap (q := q) hη
  rcases hlocal η hη d τ hτ0 hτ1 h hh0 hh1 hmean hinf i with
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
      simpa [Gaussian.gaussianPi, γ] using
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
            simpa [Gaussian.gaussianPi, γ] using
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
          have hF_int :
              Integrable F μr := by
            refine Integrable.mono' hright_int ?_ ?_
            · have hF_meas :
                  Measurable F := by
                simpa [F, longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand] using
                  (measurable_longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
                    (q := q) (R := R) γ d i h x).pow_const 3
              exact hF_meas.aestronglyMeasurable
            · filter_upwards [hpoint] with yr hyr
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
          (longCodeLowDegreeInfluence (q := q) (R := R) d h i ^ (3 / 2 : ℝ))) := by
          simpa [γ, lam] using hlocal_bound

theorem
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_gaussianPolyAbsDeviationCubeSelectedAtWolffGamma_and_recursiveCombinedActiveMomentAtWolffGamma
    {q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hcorr_int :
      MooUniformQaryPaperCoordinateExplicitZetaWeightedCorrectedMassIntegrableConcreteSmallLam q)
    (hV_full_int : MooUniformQaryPaperCoordinateActiveLabelNormSqMassMomentIntegrable q)
    (hlocal :
      MooUniformQaryPaperCoordinateExplicitZetaGaussianPolyAbsDeviationCubeBoundConcreteQLinkedLamSelectedAtWolffGamma q) :
    MooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma q := by
  have hdev :
      MooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma q :=
    mooUniformQaryPaperCoordinateExplicitZetaBaseAbsDeviationCubeInactiveBoundConcreteQLinkedLamSelectedAtWolffGamma_of_gaussianPolyAbsDeviationCubeSelectedAtWolffGamma
      (q := q) hlocal
  exact
    mooUniformQaryPaperCoordinateConcreteExplicitZetaQuadraticGapBoundConcreteQLinkedLamSelectedAtWolffGamma_of_baseAbsDeviationCube_and_recursiveCombinedActiveMomentAtWolffGamma
      (q := q) hq hcorr_int hV_full_int hdev

end

end UniqueGames.ConstantRegime
