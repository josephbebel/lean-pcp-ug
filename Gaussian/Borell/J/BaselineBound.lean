import Gaussian.Borell.J.FDeriv
import Gaussian.Borell.J.Range
import Gaussian.Borell.J.Derivatives
import Gaussian.Borell.J.ContinuousAtBoundary
import Gaussian.Isoperimetry.StdNormalPDF
import Gaussian.Borell.BivariateIBP.DensityIdentity
import Gaussian.CDF.Interval
import Gaussian.CDF.Neg
import Gaussian.CDF.Quantile
import Gaussian.CDF.Derivatives
import Gaussian.Halfspace.NoiseStability
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A power bound for Borell's `Γ_ρ`

For `0 < ρ < 1` and `0 ≤ μ ≤ 1/2`, `Γ_ρ(μ) = J(μ, μ; ρ) ≤ μ^(2/(1+ρ))`
(`borelGamma_le_rpow_two_div_one_add_of_le_half`). Consequently
`q · Γ_ρ(1/q) ≤ q^(-(1-ρ)/(1+ρ)) < 1` for every integer `q ≥ 2`.

The proof goes through the Gaussian upper tail `T(t) = Pr(Z ≥ t)`: upper and lower Mills-ratio
bounds, monotonicity of the inverse Mills ratio, and the comparison
`2 T(√β t) ≤ (1 + β) T(t)^β` for `0 ≤ β ≤ 1`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-- The one-dimensional Gaussian upper tail `T(t) = Pr(Z ≥ t) = Φ(-t)` for `Z` standard normal. -/
def gaussianUpperTail (t : ℝ) : ℝ :=
  stdNormalCDF (-t)

lemma gaussianUpperTail_nonneg (t : ℝ) : 0 ≤ gaussianUpperTail t := by
  exact le_of_lt (stdNormalCDF_pos (-t))

lemma gaussianUpperTail_pos (t : ℝ) : 0 < gaussianUpperTail t := by
  exact stdNormalCDF_pos (-t)

lemma gaussianUpperTail_lt_one (t : ℝ) : gaussianUpperTail t < 1 := by
  exact stdNormalCDF_lt_one (-t)

lemma gaussianUpperTail_hasDerivAt (t : ℝ) :
    HasDerivAt gaussianUpperTail (-stdNormalPDF t) t := by
  unfold gaussianUpperTail
  have hneg : HasDerivAt (fun x : ℝ => -x) (-1) t := by
    exact (hasDerivAt_id t).neg
  have hcomp := (stdNormalCDF_hasDerivAt (-t)).comp t hneg
  rw [gaussianPDF01_eq_stdNormalPDF] at hcomp
  have h_even : stdNormalPDF (-t) = stdNormalPDF t := by
    unfold stdNormalPDF
    ring_nf
  have hcoeff : stdNormalPDF (-t) * -1 = -stdNormalPDF t := by
    rw [h_even]
    ring
  rw [hcoeff] at hcomp
  exact hcomp

lemma gaussianUpperTail_tendsto_zero_atTop :
    Filter.Tendsto gaussianUpperTail Filter.atTop (nhds 0) := by
  unfold gaussianUpperTail
  have hneg : Filter.Tendsto (fun t : ℝ => -t) Filter.atTop Filter.atBot := by
    simpa using Filter.tendsto_neg_atTop_atBot
  exact stdNormalCDF_tendsto_atBot.comp hneg

lemma gaussianUpperTail_zero : gaussianUpperTail 0 = 1 / 2 := by
  simp [gaussianUpperTail, stdNormalCDF_zero]

lemma gaussianUpperTail_le_half {t : ℝ} (ht : 0 ≤ t) :
    gaussianUpperTail t ≤ 1 / 2 := by
  have hmono := stdNormalCDF_strictMono.monotone (show -t ≤ 0 by linarith)
  simpa [gaussianUpperTail, stdNormalCDF_zero] using hmono

lemma gaussianReal_measure_Ici_eq_gaussianUpperTail (t : ℝ) :
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t) = gaussianUpperTail t := by
  have : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
  calc
    (ProbabilityTheory.gaussianReal 0 1).real (Set.Ici t)
        = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi t) := by
            rw [MeasureTheory.measureReal_congr MeasureTheory.Ioi_ae_eq_Ici.symm]
    _ = 1 - stdNormalCDF t := stdNormalCDF_Ioi t
    _ = stdNormalCDF (-t) := by rw [stdNormalCDF_neg]
    _ = gaussianUpperTail t := rfl

lemma integrable_stdNormalPDF : MeasureTheory.Integrable stdNormalPDF := by
  have h_half_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have h_gauss :
      MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq h_half_pos
  have h_eq :
      stdNormalPDF = fun x : ℝ =>
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2) * x ^ 2) := by
    ext x
    unfold stdNormalPDF
    ring_nf
  rw [h_eq]
  exact h_gauss.const_mul _

lemma gaussianUpperTail_eq_integral_Ioi_stdNormalPDF (t : ℝ) :
    gaussianUpperTail t = ∫ x : ℝ in Set.Ioi t, stdNormalPDF x := by
  have h_apply := ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi t)
  have h_nonneg : 0 ≤ ∫ x in Set.Ioi t, gaussianPDFReal 0 1 x := by
    exact MeasureTheory.integral_nonneg fun _ => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 _
  calc
    gaussianUpperTail t
        = (ProbabilityTheory.gaussianReal 0 1).real (Set.Ioi t) := by
            rw [← gaussianReal_measure_Ici_eq_gaussianUpperTail]
            have : MeasureTheory.NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
              ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
            rw [MeasureTheory.measureReal_congr MeasureTheory.Ioi_ae_eq_Ici.symm]
    _ = ∫ x : ℝ in Set.Ioi t, gaussianPDFReal 0 1 x := by
          rw [MeasureTheory.Measure.real_def, h_apply, ENNReal.toReal_ofReal h_nonneg]
    _ = ∫ x : ℝ in Set.Ioi t, stdNormalPDF x := by
          simp_rw [gaussianPDF01_eq_stdNormalPDF]

/-- Upper Mills-ratio bound: `T(t) ≤ φ(t)/t` for `t > 0`. -/
lemma gaussianUpperTail_le_stdNormalPDF_div {t : ℝ} (ht : 0 < t) :
    gaussianUpperTail t ≤ stdNormalPDF t / t := by
  have hmain :=
    mul_measureReal_le_integral_id_indicator_of_subset_Ici
      (B := Set.Ici t) measurableSet_Ici t (by intro z hz; exact hz)
  rw [gaussianReal_measure_Ici_eq_gaussianUpperTail, integral_id_mul_indicator_Ici] at hmain
  rw [mul_comm] at hmain
  exact (le_div_iff₀ ht).2 hmain

lemma hasDerivAt_neg_stdNormalPDF_div (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y => -(stdNormalPDF y / y))
      ((1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x) x := by
  have hφ := stdNormalPDF_hasDerivAt x
  have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hdiv : HasDerivAt (fun y => stdNormalPDF y / y)
      (((-x * stdNormalPDF x) * x - stdNormalPDF x * 1) / x ^ (2 : ℕ)) x := by
    exact hφ.div hid hx
  have hneg := hdiv.neg
  have hfun : (fun y : ℝ => -(stdNormalPDF y / y)) = (-fun y : ℝ => stdNormalPDF y / y) := by
    rfl
  have hcoeff :
      (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x =
        -(((-x * stdNormalPDF x) * x - stdNormalPDF x * 1) / x ^ (2 : ℕ)) := by
    field_simp [hx]
    ring
  rw [hfun, hcoeff]
  exact hneg

/-- Lower Mills-ratio bound: `φ(t)/(t + 1/t) ≤ T(t)` for `t > 0`. -/
lemma stdNormalPDF_div_add_inv_le_gaussianUpperTail {t : ℝ} (ht : 0 < t) :
    stdNormalPDF t / (t + t⁻¹) ≤ gaussianUpperTail t := by
  have h_ftc :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := fun x : ℝ => -(stdNormalPDF x / x))
      (f' := fun x : ℝ => (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x)
      (a := t)
      (m := 0)
  have h_deriv : ∀ x ∈ Set.Ici t,
      HasDerivAt (fun x : ℝ => -(stdNormalPDF x / x))
        ((1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x) x := by
    intro x hx
    have hx' : t ≤ x := hx
    exact hasDerivAt_neg_stdNormalPDF_div x (by linarith)
  have h_int :
      IntegrableOn (fun x : ℝ => (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x) (Set.Ioi t) := by
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
    refine MeasureTheory.Integrable.mono'
      (g := fun x : ℝ => (1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x)
      (integrable_stdNormalPDF.const_mul (1 + t⁻¹ ^ (2 : ℕ))) ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have hpdf_cont : Continuous stdNormalPDF := by
        unfold stdNormalPDF
        continuity
      have hpdf_meas : Measurable stdNormalPDF := hpdf_cont.measurable
      exact (Measurable.indicator
        ((measurable_const.add ((measurable_inv.comp measurable_id).pow_const 2)).mul hpdf_meas)
        measurableSet_Ioi)
    · filter_upwards with x
      by_cases hx : x ∈ Set.Ioi t
      · have hxpos : 0 < x := lt_trans ht hx
        have h_inv_sq : x⁻¹ ^ (2 : ℕ) ≤ t⁻¹ ^ (2 : ℕ) := by
          have h_inv : x⁻¹ ≤ t⁻¹ := by
            simpa [one_div] using
              (one_div_le_one_div_of_le ht (show t ≤ x by exact le_of_lt hx))
          nlinarith [h_inv, inv_nonneg.mpr hxpos.le, inv_nonneg.mpr ht.le]
        have hcoeff_nonneg : 0 ≤ 1 + x⁻¹ ^ (2 : ℕ) := by positivity
        have hdom_nonneg : 0 ≤ (1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x := by
          exact mul_nonneg (by positivity) (stdNormalPDF_nonneg x)
        calc
          ‖Set.indicator (Set.Ioi t) (fun x : ℝ => (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x) x‖
              = (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x := by
                  rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul,
                    abs_of_nonneg hcoeff_nonneg, abs_of_nonneg (stdNormalPDF_nonneg x)]
          _ ≤ (1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x := by
                nlinarith [h_inv_sq, stdNormalPDF_nonneg x]
      · have hdom_nonneg : 0 ≤ (1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x := by
          exact mul_nonneg (by positivity) (stdNormalPDF_nonneg x)
        calc
          ‖Set.indicator (Set.Ioi t) (fun x : ℝ => (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x) x‖
              = 0 := by simp [Set.indicator, hx]
          _ ≤ (1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x := hdom_nonneg
  have h_tendsto : Filter.Tendsto (fun x : ℝ => -(stdNormalPDF x / x)) Filter.atTop (nhds 0) := by
    have h_pdf : Filter.Tendsto stdNormalPDF Filter.atTop (nhds 0) :=
      stdNormalPDF_tendsto_zero_atTop
    have h_inv : Filter.Tendsto (fun x : ℝ => x⁻¹) Filter.atTop (nhds 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have h_div : Filter.Tendsto (fun x : ℝ => stdNormalPDF x / x) Filter.atTop (nhds (0 : ℝ)) := by
      simpa [div_eq_mul_inv] using h_pdf.mul h_inv
    simpa using h_div.neg
  have hftc_eq :
      stdNormalPDF t / t
        = ∫ x in Set.Ioi t, (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x := by
    simpa [sub_eq_add_neg, div_eq_mul_inv, ht.ne'] using (h_ftc h_deriv h_int h_tendsto).symm
  have hmain :
      stdNormalPDF t / t ≤ (1 + t⁻¹ ^ (2 : ℕ)) * gaussianUpperTail t := by
    rw [hftc_eq]
    have h_int_const : IntegrableOn
        (fun x : ℝ => (1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x) (Set.Ioi t) := by
      exact (integrable_stdNormalPDF.const_mul _).integrableOn
    have h_mono_int :
        ∫ x in Set.Ioi t, (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x
          ≤ ∫ x in Set.Ioi t, ((1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x) := by
      refine MeasureTheory.setIntegral_mono_on
        (f := fun x : ℝ => (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x)
        (g := fun x : ℝ => (1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x)
        h_int h_int_const measurableSet_Ioi ?_
      intro x hx
      have hxpos : 0 < x := lt_trans ht hx
      have h_inv_sq : x⁻¹ ^ (2 : ℕ) ≤ t⁻¹ ^ (2 : ℕ) := by
        have h_inv : x⁻¹ ≤ t⁻¹ := by
          simpa [one_div] using
            (one_div_le_one_div_of_le ht (show t ≤ x by exact le_of_lt hx))
        nlinarith [h_inv, inv_nonneg.mpr hxpos.le, inv_nonneg.mpr ht.le]
      nlinarith [h_inv_sq, stdNormalPDF_nonneg x]
    have h_rhs_eq :
        ∫ x in Set.Ioi t, ((1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x) =
          (1 + t⁻¹ ^ (2 : ℕ)) * gaussianUpperTail t := by
      rw [MeasureTheory.integral_const_mul, gaussianUpperTail_eq_integral_Ioi_stdNormalPDF]
    calc
      ∫ x in Set.Ioi t, (1 + x⁻¹ ^ (2 : ℕ)) * stdNormalPDF x
          ≤ ∫ x in Set.Ioi t, ((1 + t⁻¹ ^ (2 : ℕ)) * stdNormalPDF x) := h_mono_int
      _ = (1 + t⁻¹ ^ (2 : ℕ)) * gaussianUpperTail t := h_rhs_eq
  have hdenom_pos : 0 < t + t⁻¹ := by
    have htinv_pos : 0 < t⁻¹ := by simpa [one_div] using (one_div_pos.mpr ht)
    linarith
  have hdenom_eq : t + t⁻¹ = (1 + t⁻¹ ^ (2 : ℕ)) * t := by
    field_simp [ht.ne']
  refine (div_le_iff₀ hdenom_pos).2 ?_
  calc
    stdNormalPDF t = (stdNormalPDF t / t) * t := by
      field_simp [ht.ne']
    _ ≤ ((1 + t⁻¹ ^ (2 : ℕ)) * gaussianUpperTail t) * t := by
      exact mul_le_mul_of_nonneg_right hmain ht.le
    _ = gaussianUpperTail t * (t + t⁻¹) := by
      rw [hdenom_eq]
      ring

/-- The inverse Mills ratio `φ(t)/T(t)` of the Gaussian upper tail. -/
def gaussianUpperTailInverseMills (t : ℝ) : ℝ :=
  stdNormalPDF t / gaussianUpperTail t

lemma gaussianUpperTailInverseMills_hasDerivAt {t : ℝ} :
    HasDerivAt gaussianUpperTailInverseMills
      (gaussianUpperTailInverseMills t * (gaussianUpperTailInverseMills t - t)) t := by
  have hpdf : HasDerivAt stdNormalPDF (-t * stdNormalPDF t) t := by
    simpa [gaussianPDF01_eq_stdNormalPDF, mul_comm, mul_left_comm, mul_assoc] using
      (stdNormalPDF_hasDerivAt t)
  have htail : HasDerivAt gaussianUpperTail (-stdNormalPDF t) t :=
    gaussianUpperTail_hasDerivAt t
  have hquot :
      HasDerivAt (fun x => stdNormalPDF x / gaussianUpperTail x)
        (((-t * stdNormalPDF t) * gaussianUpperTail t -
            stdNormalPDF t * (-stdNormalPDF t)) / (gaussianUpperTail t) ^ (2 : ℕ)) t := by
    exact hpdf.div htail (gaussianUpperTail_pos t).ne'
  convert hquot using 1
  · rfl
  · unfold gaussianUpperTailInverseMills
    field_simp [(gaussianUpperTail_pos t).ne']
    ring

lemma gaussianUpperTailInverseMills_le_add_inv {t : ℝ} (ht : 0 < t) :
    gaussianUpperTailInverseMills t ≤ t + t⁻¹ := by
  have htail : stdNormalPDF t / (t + t⁻¹) ≤ gaussianUpperTail t :=
    stdNormalPDF_div_add_inv_le_gaussianUpperTail ht
  have htail_pos : 0 < gaussianUpperTail t := gaussianUpperTail_pos t
  have hdenom_pos : 0 < t + t⁻¹ := by
    have htinv_pos : 0 < t⁻¹ := by
      simpa [one_div] using (one_div_pos.mpr ht)
    linarith
  have hmain : stdNormalPDF t ≤ gaussianUpperTail t * (t + t⁻¹) := by
    exact (div_le_iff₀ hdenom_pos).1 htail
  unfold gaussianUpperTailInverseMills
  refine (div_le_iff₀ htail_pos).2 ?_
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmain

lemma gaussianUpperTailInverseMills_div_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x => gaussianUpperTailInverseMills x / x)
      (((gaussianUpperTailInverseMills t * (gaussianUpperTailInverseMills t - t)) * t -
          gaussianUpperTailInverseMills t) / t ^ (2 : ℕ)) t := by
  have hM := gaussianUpperTailInverseMills_hasDerivAt (t := t)
  have ht' : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  change HasDerivAt (gaussianUpperTailInverseMills / fun x : ℝ => x)
    (((gaussianUpperTailInverseMills t * (gaussianUpperTailInverseMills t - t)) * t -
        gaussianUpperTailInverseMills t) / t ^ (2 : ℕ)) t
  simpa [mul_one] using hM.div ht' ht

lemma gaussianUpperTailInverseMills_div_antitoneOn :
    AntitoneOn (fun t => gaussianUpperTailInverseMills t / t) (Set.Ioi (0 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 < x := by simpa [Set.mem_Ioi] using hx
    exact (gaussianUpperTailInverseMills_div_hasDerivAt hx0.ne').continuousAt.continuousWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa [Set.mem_Ioi] using hx
    exact (gaussianUpperTailInverseMills_div_hasDerivAt hx0.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa [Set.mem_Ioi] using hx
    rw [(gaussianUpperTailInverseMills_div_hasDerivAt hx0.ne').deriv]
    have hM_nonneg : 0 ≤ gaussianUpperTailInverseMills x := by
      unfold gaussianUpperTailInverseMills
      exact div_nonneg (stdNormalPDF_nonneg x) (gaussianUpperTail_nonneg x)
    have hM_le : gaussianUpperTailInverseMills x ≤ x + x⁻¹ :=
      gaussianUpperTailInverseMills_le_add_inv hx0
    have hnum_nonpos : x * gaussianUpperTailInverseMills x - x ^ (2 : ℕ) - 1 ≤ 0 := by
      have hx_nonneg : 0 ≤ x := hx0.le
      have hmul :=
        mul_le_mul_of_nonneg_left hM_le hx_nonneg
      have hcalc : x * (x + x⁻¹) = x ^ (2 : ℕ) + 1 := by
        field_simp [hx0.ne']
      have hmul' : x * gaussianUpperTailInverseMills x ≤ x ^ (2 : ℕ) + 1 := by
        simpa [hcalc] using hmul
      nlinarith
    have : gaussianUpperTailInverseMills x *
        (x * gaussianUpperTailInverseMills x - x ^ (2 : ℕ) - 1) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos hM_nonneg hnum_nonpos
    have hdenom_pos : 0 < x ^ (2 : ℕ) := by positivity
    have h_eq :
        (((gaussianUpperTailInverseMills x * (gaussianUpperTailInverseMills x - x)) * x -
            gaussianUpperTailInverseMills x) / x ^ (2 : ℕ)) =
          gaussianUpperTailInverseMills x *
            (x * gaussianUpperTailInverseMills x - x ^ (2 : ℕ) - 1) / x ^ (2 : ℕ) := by
      field_simp [hx0.ne']
    rw [h_eq]
    exact div_nonpos_of_nonpos_of_nonneg this hdenom_pos.le

/-- `-log (2 * T(t))` for the Gaussian upper tail `T`. -/
def gaussianUpperTailLogPenalty (t : ℝ) : ℝ :=
  -Real.log (2 * gaussianUpperTail t)

lemma gaussianUpperTailLogPenalty_zero : gaussianUpperTailLogPenalty 0 = 0 := by
  simp [gaussianUpperTailLogPenalty, gaussianUpperTail_zero]

lemma continuous_gaussianUpperTailLogPenalty : Continuous gaussianUpperTailLogPenalty := by
  unfold gaussianUpperTailLogPenalty
  refine (Continuous.neg ?_)
  refine Continuous.log ?_ ?_
  · exact continuous_const.mul (continuous_iff_continuousAt.2 fun t =>
        (gaussianUpperTail_hasDerivAt t).continuousAt)
  · intro t
    exact mul_ne_zero two_ne_zero (gaussianUpperTail_pos t).ne'

lemma gaussianUpperTailLogPenalty_hasDerivAt {t : ℝ} :
    HasDerivAt gaussianUpperTailLogPenalty (gaussianUpperTailInverseMills t) t := by
  unfold gaussianUpperTailLogPenalty gaussianUpperTailInverseMills
  have htail := gaussianUpperTail_hasDerivAt t
  have hlog :
      HasDerivAt (fun x => Real.log (2 * gaussianUpperTail x))
        ((2 * (-stdNormalPDF t)) / (2 * gaussianUpperTail t)) t := by
    have hmul : HasDerivAt (fun x => 2 * gaussianUpperTail x) (2 * (-stdNormalPDF t)) t :=
      htail.const_mul 2
    exact hmul.log (mul_ne_zero two_ne_zero (gaussianUpperTail_pos t).ne')
  have hden_ne : gaussianUpperTail t ≠ 0 := (gaussianUpperTail_pos t).ne'
  have hcoeff :
      stdNormalPDF t / gaussianUpperTail t =
        -((2 * (-stdNormalPDF t)) / (2 * gaussianUpperTail t)) := by
    field_simp [hden_ne]
  rw [hcoeff]
  exact hlog.neg

lemma two_rpow_le_one_add {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (2 : ℝ) ^ β ≤ 1 + β := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => (2 : ℝ) ^ x) :=
    convexOn_rpow_left (by norm_num)
  have hsec := hconv.2 (x := 0) (y := 1) (by simp) (by simp)
    (sub_nonneg.mpr hβ1) hβ0 (by ring)
  have hrewrite : (1 - β) • (0 : ℝ) + β • (1 : ℝ) = β := by
    simp [smul_eq_mul]
  rw [hrewrite] at hsec
  have hlin : (1 - β : ℝ) + β * 2 = 1 + β := by ring
  simpa [smul_eq_mul, hlin] using hsec

/-- For `0 ≤ β ≤ 1` and `t ≥ 0`, `2 T(√β t) ≤ (1 + β) T(t)^β`, where `T` is the Gaussian upper
tail. -/
lemma two_mul_gaussianUpperTail_sqrt_mul_le_rpow {β t : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (ht : 0 ≤ t) :
    2 * gaussianUpperTail (Real.sqrt β * t) ≤
      (1 + β) * gaussianUpperTail t ^ β := by
  by_cases hβ : β = 0
  · subst hβ
    simp [gaussianUpperTail_zero]
  have hβpos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ)
  have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.2 hβpos
  have hsqrt_le_one : Real.sqrt β ≤ 1 := by
    have hsq : (Real.sqrt β) ^ (2 : ℕ) = β := by
      simp [Real.sq_sqrt hβ0]
    nlinarith [Real.sqrt_nonneg β]
  let gap : ℝ → ℝ :=
    fun x => gaussianUpperTailLogPenalty (Real.sqrt β * x) -
      β * gaussianUpperTailLogPenalty x
  have hgap_cont : ContinuousOn gap (Set.Ici (0 : ℝ)) := by
    have hmul : Continuous (fun x : ℝ => Real.sqrt β * x) :=
      continuous_const.mul continuous_id
    change
      ContinuousOn
        (fun x : ℝ =>
          gaussianUpperTailLogPenalty (Real.sqrt β * x) -
            β * gaussianUpperTailLogPenalty x) (Set.Ici (0 : ℝ))
    exact
      (continuous_gaussianUpperTailLogPenalty.comp hmul).continuousOn.sub
        ((continuous_const.mul continuous_gaussianUpperTailLogPenalty).continuousOn)
  have hgap_diff : DifferentiableOn ℝ gap (Set.Ioi (0 : ℝ)) := by
    intro x hx
    have h1 :
        DifferentiableAt ℝ (fun y => gaussianUpperTailLogPenalty (Real.sqrt β * y)) x := by
      exact (gaussianUpperTailLogPenalty_hasDerivAt (t := Real.sqrt β * x)).differentiableAt.comp x
        ((hasDerivAt_id x).const_mul (Real.sqrt β)).differentiableAt
    have h2 :
        DifferentiableAt ℝ (fun y => β * gaussianUpperTailLogPenalty y) x := by
      exact (gaussianUpperTailLogPenalty_hasDerivAt (t := x)).differentiableAt.const_mul β
    change DifferentiableWithinAt ℝ
      (fun y : ℝ => gaussianUpperTailLogPenalty (Real.sqrt β * y) -
        β * gaussianUpperTailLogPenalty y) (Set.Ioi (0 : ℝ)) x
    exact (h1.sub h2).differentiableWithinAt
  have hgap_deriv_nonneg : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv gap x := by
    intro x hx
    have hx0 : 0 < x := by simpa [Set.mem_Ioi] using hx
    have hcx_pos : 0 < Real.sqrt β * x := by positivity
    have hcx_le : Real.sqrt β * x ≤ x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsqrt_le_one hx0.le
    have hratio :
        gaussianUpperTailInverseMills x / x ≤
          gaussianUpperTailInverseMills (Real.sqrt β * x) / (Real.sqrt β * x) :=
      gaussianUpperTailInverseMills_div_antitoneOn hcx_pos hx hcx_le
    have hineq :
        β * gaussianUpperTailInverseMills x ≤
          Real.sqrt β * gaussianUpperTailInverseMills (Real.sqrt β * x) := by
      have htemp1 :
          gaussianUpperTailInverseMills x ≤
            gaussianUpperTailInverseMills (Real.sqrt β * x) / Real.sqrt β := by
        have hmul := mul_le_mul_of_nonneg_right hratio hx0.le
        field_simp [hx0.ne', hcx_pos.ne'] at hmul ⊢
        nlinarith
      have htemp :
          Real.sqrt β * gaussianUpperTailInverseMills x ≤
            gaussianUpperTailInverseMills (Real.sqrt β * x) := by
        have htmp := (le_div_iff₀ hsqrt_pos).1 htemp1
        simpa [mul_comm] using htmp
      have hmul :=
        mul_le_mul_of_nonneg_left htemp (show 0 ≤ Real.sqrt β by positivity)
      calc
        β * gaussianUpperTailInverseMills x
            = (Real.sqrt β) ^ (2 : ℕ) * gaussianUpperTailInverseMills x := by
                rw [Real.sq_sqrt hβ0]
        _ = Real.sqrt β * (Real.sqrt β * gaussianUpperTailInverseMills x) := by ring
        _ ≤ Real.sqrt β * gaussianUpperTailInverseMills (Real.sqrt β * x) := hmul
    have hgap' :
        HasDerivAt gap
          (Real.sqrt β * gaussianUpperTailInverseMills (Real.sqrt β * x) -
            β * gaussianUpperTailInverseMills x) x := by
      let hraw :=
        ((gaussianUpperTailLogPenalty_hasDerivAt (t := Real.sqrt β * x)).comp x
          ((hasDerivAt_id x).const_mul (Real.sqrt β))).sub
          ((gaussianUpperTailLogPenalty_hasDerivAt (t := x)).const_mul β)
      change HasDerivAt
        (gaussianUpperTailLogPenalty ∘ HMul.hMul (Real.sqrt β) -
          fun y : ℝ => β * gaussianUpperTailLogPenalty y)
        (Real.sqrt β * gaussianUpperTailInverseMills (Real.sqrt β * x) -
          β * gaussianUpperTailInverseMills x) x
      have hcoeff :
          Real.sqrt β * gaussianUpperTailInverseMills (Real.sqrt β * x) -
            β * gaussianUpperTailInverseMills x =
              gaussianUpperTailInverseMills (Real.sqrt β * x) * (Real.sqrt β * 1) -
                β * gaussianUpperTailInverseMills x := by
        ring
      rw [hcoeff]
      exact hraw
    rw [hgap'.deriv]
    linarith
  have hmono : MonotoneOn gap (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hgap_cont ?_ ?_
    · simpa using hgap_diff
    · simpa using hgap_deriv_nonneg
  have hgap_nonneg : 0 ≤ gap t := by
    have h0 : gap 0 = 0 := by
      unfold gap
      simp [gaussianUpperTailLogPenalty_zero]
    have hmon := hmono (by simp) ht ht
    simpa [h0] using hmon
  have hlog :
      Real.log (2 * gaussianUpperTail (Real.sqrt β * t)) ≤
        β * Real.log (2 * gaussianUpperTail t) := by
    have hgap_nonneg' :
        0 ≤ β * Real.log (2 * gaussianUpperTail t) -
          Real.log (2 * gaussianUpperTail (Real.sqrt β * t)) := by
      simpa [gap, gaussianUpperTailLogPenalty, mul_comm, sub_eq_add_neg, add_comm, add_left_comm,
        add_assoc] using hgap_nonneg
    linarith
  have hexp :
      2 * gaussianUpperTail (Real.sqrt β * t) ≤
        (2 * gaussianUpperTail t) ^ β := by
    have harg1 : 0 < 2 * gaussianUpperTail (Real.sqrt β * t) := by
      exact mul_pos (by norm_num) (gaussianUpperTail_pos _)
    have harg2 : 0 < 2 * gaussianUpperTail t := by
      exact mul_pos (by norm_num) (gaussianUpperTail_pos _)
    have hexp0 : Real.exp (Real.log (2 * gaussianUpperTail (Real.sqrt β * t))) ≤
        Real.exp (β * Real.log (2 * gaussianUpperTail t)) :=
      Real.exp_strictMono.monotone hlog
    calc
      2 * gaussianUpperTail (Real.sqrt β * t)
          = Real.exp (Real.log (2 * gaussianUpperTail (Real.sqrt β * t))) := by
              rw [Real.exp_log harg1]
      _ ≤ Real.exp (β * Real.log (2 * gaussianUpperTail t)) := hexp0
      _ = (2 * gaussianUpperTail t) ^ β := by
            rw [Real.rpow_def_of_pos harg2, mul_comm]
  calc
    2 * gaussianUpperTail (Real.sqrt β * t)
        ≤ (2 * gaussianUpperTail t) ^ β := hexp
    _ = (2 : ℝ) ^ β * gaussianUpperTail t ^ β := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) (gaussianUpperTail_nonneg t)]
    _ ≤ (1 + β) * gaussianUpperTail t ^ β := by
      exact mul_le_mul_of_nonneg_right (two_rpow_le_one_add hβ0 hβ1)
        (Real.rpow_nonneg (gaussianUpperTail_nonneg t) β)

lemma stdNormalQuantile_nonpos_of_le_half {μ : ℝ}
    (hμ0 : 0 < μ) (hμhalf : μ ≤ 1 / 2) :
    stdNormalQuantile μ ≤ 0 := by
  by_contra hq
  have hqpos : 0 < stdNormalQuantile μ := lt_of_not_ge hq
  have hμ1 : μ < 1 := by linarith
  have hq_cdf : stdNormalCDF (stdNormalQuantile μ) = μ :=
    stdNormalCDF_quantile_eq μ ⟨hμ0, hμ1⟩
  have hq_gt : stdNormalCDF (stdNormalQuantile μ) > stdNormalCDF 0 :=
    stdNormalCDF_strictMono hqpos
  linarith [hq_gt, stdNormalCDF_zero]

lemma borelGamma_hasDerivAt {ρ μ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) (hμ : 0 < μ ∧ μ < 1) :
    HasDerivAt (fun u => borelGamma ρ u)
      (2 * stdNormalCDF
        ((stdNormalQuantile μ - ρ * stdNormalQuantile μ) / Real.sqrt (1 - ρ ^ (2 : ℕ)))) μ := by
  have hρabs : |ρ| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have hJ := borellJ_hasFDerivAt μ μ ρ hρabs hμ hμ
  have hdiag : HasDerivAt (fun u : ℝ => (u, u)) (1, 1) μ := by
    simpa using (hasDerivAt_id μ).prodMk (hasDerivAt_id μ)
  have hcomp :
      HasFDerivAt (fun u : ℝ => borellJ u u ρ)
        ((stdNormalCDF ((stdNormalQuantile μ - ρ * stdNormalQuantile μ) /
            Real.sqrt (1 - ρ ^ (2 : ℕ))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          stdNormalCDF ((stdNormalQuantile μ - ρ * stdNormalQuantile μ) /
            Real.sqrt (1 - ρ ^ (2 : ℕ))) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (1, 1))) μ := by
    exact HasFDerivAt.comp (x := μ) (f := fun u : ℝ => (u, u)) hJ hdiag.hasFDerivAt
  simpa [borelGamma, two_mul] using hcomp.hasDerivAt

/-- For `0 < ρ < 1` and `0 ≤ μ ≤ 1/2`, Borell's `Γ_ρ(μ) = J(μ, μ; ρ)` is at most
`μ^(2/(1+ρ))`. -/
lemma borelGamma_le_rpow_two_div_one_add_of_le_half {ρ μ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1) (hμ0 : 0 ≤ μ) (hμhalf : μ ≤ 1 / 2) :
    borelGamma ρ μ ≤ μ ^ (2 / (1 + ρ)) := by
  let β : ℝ := (1 - ρ) / (1 + ρ)
  let a : ℝ := 2 / (1 + ρ)
  have hβ0 : 0 ≤ β := by
    dsimp [β]
    have hden_pos : 0 < 1 + ρ := by linarith
    exact div_nonneg (by linarith) hden_pos.le
  have hβ1 : β ≤ 1 := by
    dsimp [β]
    have hden_pos : 0 < 1 + ρ := by linarith
    exact (div_le_iff₀ hden_pos).2 (by linarith)
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    have hden_pos : 0 < 1 + ρ := by linarith
    exact div_nonneg (by norm_num) hden_pos.le
  let F : ℝ → ℝ := fun x => x ^ a - borelGamma ρ x
  have hF_cont : ContinuousOn F (Set.Icc (0 : ℝ) (1 / 2 : ℝ)) := by
    refine (continuousOn_id.rpow_const ?_).sub ?_
    · intro x hx
      exact Or.inr ha_nonneg
    · intro x hx
      have hx' : 0 ≤ x ∧ x ≤ 1 := ⟨hx.1, by linarith [hx.2]⟩
      have hcont :
          ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (x, x) :=
        borellJ_continuousAt_Icc x x ρ hx' hx' hρ
      have hcomp :
          ContinuousAt ((fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) ∘ fun y : ℝ => (y, y)) x :=
        hcont.comp_of_eq (continuousAt_id.prodMk continuousAt_id) rfl
      change ContinuousWithinAt (borelGamma ρ) (Set.Icc (0 : ℝ) (1 / 2 : ℝ)) x
      exact hcomp.continuousWithinAt
  have hF_diff : DifferentiableOn ℝ F (Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) := by
    intro x hx
    have hpow :
        DifferentiableAt ℝ (fun y : ℝ => y ^ a) x :=
      Real.differentiableAt_rpow_const_of_ne a hx.1.ne'
    have hbg :
        DifferentiableAt ℝ (fun y : ℝ => borelGamma ρ y) x :=
      (borelGamma_hasDerivAt hρ ⟨hx.1, lt_of_lt_of_le hx.2 (by norm_num)⟩).differentiableAt
    change DifferentiableWithinAt ℝ (fun x : ℝ => x ^ a - borelGamma ρ x)
      (Set.Ioo (0 : ℝ) (1 / 2 : ℝ)) x
    exact (hpow.sub hbg).differentiableWithinAt
  have hF_deriv_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2 : ℝ), 0 ≤ deriv F x := by
    intro x hx
    have hx1 : x < 1 := by linarith [hx.2]
    have hq_nonpos : stdNormalQuantile x ≤ 0 :=
      stdNormalQuantile_nonpos_of_le_half hx.1 hx.2.le
    have htq : 0 ≤ -stdNormalQuantile x := by linarith
    have htail :
        2 * stdNormalCDF (stdNormalQuantile x * Real.sqrt β) ≤
          (1 + β) * x ^ β := by
      have hbase := two_mul_gaussianUpperTail_sqrt_mul_le_rpow hβ0 hβ1 htq
      have hleft :
          gaussianUpperTail (Real.sqrt β * (-stdNormalQuantile x)) =
            gaussianUpperTail (-(stdNormalQuantile x * Real.sqrt β)) := by
        congr 1
        ring
      have hright : gaussianUpperTail (-stdNormalQuantile x) = x := by
        unfold gaussianUpperTail
        simpa using stdNormalCDF_quantile_eq x ⟨hx.1, hx1⟩
      rw [hleft] at hbase
      rw [gaussianUpperTail] at hbase
      simpa [hright, β, mul_comm] using hbase
    have harg_eq :
        ((stdNormalQuantile x - ρ * stdNormalQuantile x) / Real.sqrt (1 - ρ ^ (2 : ℕ))) =
          stdNormalQuantile x * Real.sqrt β := by
      have hfrac :
          (1 - ρ) / Real.sqrt (1 - ρ ^ (2 : ℕ)) = Real.sqrt β := by
        have hnum_nonneg : 0 ≤ 1 - ρ := by linarith
        have hden_pos : 0 < 1 + ρ := by linarith
        have hfact : 1 - ρ ^ (2 : ℕ) = (1 - ρ) * (1 + ρ) := by ring
        have hsqrt_ne : Real.sqrt (1 - ρ ^ (2 : ℕ)) ≠ 0 := by
          apply ne_of_gt
          apply Real.sqrt_pos.2
          rw [hfact]
          nlinarith [hρ.1, hρ.2]
        have hsq_nonneg : 0 ≤ 1 - ρ ^ (2 : ℕ) := by
          rw [hfact]
          nlinarith [hρ.1, hρ.2]
        have hplus_ne : 1 + ρ ≠ 0 := by linarith
        have hsq :
            ((1 - ρ) / Real.sqrt (1 - ρ ^ (2 : ℕ))) ^ (2 : ℕ) = β := by
          dsimp [β]
          rw [sq]
          field_simp [hsqrt_ne, hplus_ne]
          rw [Real.sq_sqrt hsq_nonneg]
          ring
        have hsq' : (Real.sqrt β) ^ (2 : ℕ) = β := by
          simpa [pow_two] using Real.sq_sqrt hβ0
        exact (sq_eq_sq₀ (by exact div_nonneg hnum_nonneg (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)).mp (hsq.trans hsq'.symm)
      calc
        ((stdNormalQuantile x - ρ * stdNormalQuantile x) / Real.sqrt (1 - ρ ^ (2 : ℕ)))
            = stdNormalQuantile x * ((1 - ρ) / Real.sqrt (1 - ρ ^ (2 : ℕ))) := by ring
        _ = stdNormalQuantile x * Real.sqrt β := by rw [hfrac]
    have ha_eq : a = 1 + β := by
      dsimp [a, β]
      have hplus_ne : 1 + ρ ≠ 0 := by linarith
      field_simp [hplus_ne]
      ring
    have hF' :
        deriv F x =
          a * x ^ (a - 1) -
            2 * stdNormalCDF
              ((stdNormalQuantile x - ρ * stdNormalQuantile x) / Real.sqrt (1 - ρ ^ (2 : ℕ))) := by
      exact ((by
        exact
          (Real.hasDerivAt_rpow_const (x := x) (p := a) (Or.inl hx.1.ne')).sub
            (borelGamma_hasDerivAt hρ ⟨hx.1, hx1⟩)) : HasDerivAt F
              (a * x ^ (a - 1) -
                2 * stdNormalCDF
                  ((stdNormalQuantile x - ρ * stdNormalQuantile x) / Real.sqrt (1 - ρ ^ (2 : ℕ)))) x).deriv
    rw [hF', harg_eq, ha_eq]
    have hpow_eq : x ^ (1 + β - 1) = x ^ β := by
      congr 1
      ring
    rw [hpow_eq]
    exact sub_nonneg.mpr htail
  have hmono : MonotoneOn F (Set.Icc (0 : ℝ) (1 / 2 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hF_cont ?_ ?_
    · simpa [interior_Icc] using hF_diff
    · simpa [interior_Icc] using hF_deriv_nonneg
  have h0 : F 0 = 0 := by
    have ha_pos : 0 < a := by
      dsimp [a]
      have hden_pos : 0 < 1 + ρ := by linarith
      exact div_pos (by norm_num) hden_pos
    calc
      F 0 = 0 ^ a - borelGamma ρ 0 := by simp [F]
      _ = 0 - borellJ 0 0 ρ := by simp [borelGamma, Real.zero_rpow ha_pos.ne']
      _ = 0 := by simp [borellJ]
  have hμmem : μ ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) := ⟨hμ0, hμhalf⟩
  have hF_nonneg : 0 ≤ F μ := by
    have hmon := hmono (by simp) hμmem hμ0
    simpa [h0] using hmon
  simpa [F] using hF_nonneg

/-- For an integer `q ≥ 2` and `0 < ρ < 1`, `q · Γ_ρ(1/q) ≤ q^(-(1-ρ)/(1+ρ))`. -/
lemma q_mul_borelGamma_one_div_q_le (q : ℕ) {ρ : ℝ}
    (hq : 2 ≤ q) (hρ : 0 < ρ ∧ ρ < 1) :
    (q : ℝ) * borelGamma ρ (1 / q) ≤
      (q : ℝ) ^ (-(1 - ρ) / (1 + ρ)) := by
  let a : ℝ := 2 / (1 + ρ)
  have hq_real_pos : 0 < (q : ℝ) := by positivity
  have hbase :
      borelGamma ρ (1 / q) ≤ (1 / q : ℝ) ^ a :=
    borelGamma_le_rpow_two_div_one_add_of_le_half hρ
      (by positivity)
      (by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq
        simpa using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) this))
  have hmul :=
    mul_le_mul_of_nonneg_left hbase (show 0 ≤ (q : ℝ) by positivity)
  calc
    (q : ℝ) * borelGamma ρ (1 / q) ≤ (q : ℝ) * ((1 / q : ℝ) ^ a) := hmul
    _ = (q : ℝ) ^ (1 - a) := by
      rw [show ((1 / q : ℝ) ^ a) = (q : ℝ) ^ (-a) by
            rw [one_div, Real.inv_rpow (le_of_lt hq_real_pos), ← Real.rpow_neg (le_of_lt hq_real_pos)]]
      calc
        (q : ℝ) * (q : ℝ) ^ (-a) = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-a) := by
          rw [Real.rpow_one]
        _ = (q : ℝ) ^ (1 + -a) := by rw [← Real.rpow_add hq_real_pos]
        _ = (q : ℝ) ^ (1 - a) := by rw [sub_eq_add_neg]
    _ = (q : ℝ) ^ (-(1 - ρ) / (1 + ρ)) := by
      have hexp : 1 - a = -(1 - ρ) / (1 + ρ) := by
        dsimp [a]
        have hplus_ne : 1 + ρ ≠ 0 := by linarith
        field_simp [hplus_ne]
        ring
      rw [hexp]

/-- For an integer `q ≥ 2` and `0 < ρ < 1`, `q · Γ_ρ(1/q) < 1`. -/
lemma q_mul_borelGamma_one_div_q_lt_one (q : ℕ) {ρ : ℝ}
    (hq : 2 ≤ q) (hρ : 0 < ρ ∧ ρ < 1) :
    (q : ℝ) * borelGamma ρ (1 / q) < 1 := by
  have hle := q_mul_borelGamma_one_div_q_le q hq hρ
  have hq_gt_one : (1 : ℝ) < q := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) hq
  have hexp_neg : -(1 - ρ) / (1 + ρ) < 0 := by
    have hden_pos : 0 < 1 + ρ := by linarith
    have hnum_neg : ρ - 1 < 0 := by linarith
    have hfrac_neg : (ρ - 1) / (1 + ρ) < 0 := div_neg_of_neg_of_pos hnum_neg hden_pos
    simpa [sub_eq_add_neg, neg_div] using hfrac_neg
  have hpow_lt : (q : ℝ) ^ (-(1 - ρ) / (1 + ρ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq_gt_one hexp_neg
  exact lt_of_le_of_lt hle hpow_lt
