import Gaussian.Isoperimetry.HelperLemmas
import Gaussian.CDF.Basic
import Gaussian.Bivariate.LogConcavity
import Gaussian.Measure.StdNormal
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Tails and first moments of the standard normal density

The standard normal density `φ` tends to `0` at `±∞`, and the truncated first moments are
`∫_{z ≥ t} z dγ(z) = φ(t)` and `∫_{z ≤ t} z dγ(z) = -φ(t)`.
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory

open Classical


/-- The standard normal PDF tends to 0 as x → -∞. -/
lemma stdNormalPDF_tendsto_zero_atBot : Filter.Tendsto stdNormalPDF Filter.atBot (nhds 0) := by
  unfold stdNormalPDF
  have h_sq : Filter.Tendsto (fun x : ℝ => x^2) Filter.atBot Filter.atTop := by
    have h_abs : Filter.Tendsto (fun x : ℝ => |x|) Filter.atBot Filter.atTop :=
      Filter.tendsto_abs_atBot_atTop
    have h_mul : Filter.Tendsto (fun w : ℝ => w * w) Filter.atTop Filter.atTop :=
      Filter.tendsto_mul_self_atTop
    have h1 := h_mul.comp h_abs
    convert h1 using 1; ext x
    simp only [Function.comp_apply, sq]
    have h := sq_abs x; simp only [sq] at h; exact h.symm
  have h_exp := exp_neg_sq_div_two_tendsto_zero Filter.atBot h_sq
  simpa [mul_zero] using h_exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹

/-- The standard normal PDF tends to 0 as x → +∞. -/
lemma stdNormalPDF_tendsto_zero_atTop : Filter.Tendsto stdNormalPDF Filter.atTop (nhds 0) := by
  unfold stdNormalPDF
  have h_sq : Filter.Tendsto (fun x : ℝ => x^2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have h_exp := exp_neg_sq_div_two_tendsto_zero Filter.atTop h_sq
  simpa [mul_zero] using h_exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹

/-- The first moment of z over the upper half-space {z ≥ t} is φ(t).

Proof: Since φ'(z) = -z·φ(z), we have z·φ(z) = -φ'(z).
Thus ∫_t^∞ z·φ(z) dz = -∫_t^∞ φ'(z) dz = -[φ(z)]_t^∞ = -(0 - φ(t)) = φ(t). -/
lemma integral_id_mul_indicator_Ici (t : ℝ) :
    ∫ z, z * (Set.Ici t).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
    stdNormalPDF t := by
  have h_ind : ∀ z, z * (Set.Ici t).indicator (1 : ℝ → ℝ) z =
      (Set.Ici t).indicator (fun z => z) z := by
    intro z
    simp only [Set.indicator, Pi.one_apply]
    split_ifs <;> ring
  simp_rw [h_ind]
  -- Use fundamental theorem of calculus with φ'(z) = -z·φ(z)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  -- The integrand is φ(z) * z on [t, ∞) and 0 elsewhere
  have h_rewrite : ∀ z, gaussianPDFReal 0 1 z * (Set.Ici t).indicator (fun z => z) z =
      (Set.Ici t).indicator (fun z => z * gaussianPDFReal 0 1 z) z := by
    intro z
    simp only [Set.indicator]
    split_ifs with h <;> ring
  simp only [h_rewrite]
  -- Key: d/dz[-φ(z)] = -φ'(z) = z·φ(z), so ∫ z·φ(z) = -φ evaluated at bounds
  have hpdf_eq : ∀ z, gaussianPDFReal 0 1 z = stdNormalPDF z := fun z => by
    unfold gaussianPDFReal stdNormalPDF
    simp only [sub_zero, NNReal.coe_one, mul_one]
  simp_rw [hpdf_eq]
  rw [integral_indicator measurableSet_Ici]
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
  have h_ftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun z => -stdNormalPDF z)
    (f' := fun z => z * stdNormalPDF z)
    (a := t)
    (m := 0)
  -- Hypotheses of the fundamental theorem of calculus on `[t, ∞)`:
  -- 1. HasDerivAt (-φ) (z*φ(z)) z for all z ∈ Ici t
  have h_deriv : ∀ z ∈ Set.Ici t, HasDerivAt (fun w => -stdNormalPDF w) (z * stdNormalPDF z) z := by
    intro z _
    -- φ'(z) = -z * φ(z), so (-φ)'(z) = z * φ(z)
    have hφ := stdNormalPDF_hasDerivAt z
    exact hφ.neg.congr_deriv (by ring)
  -- 2. Integrability of z * φ(z) on (t, ∞)
  have h_int : MeasureTheory.IntegrableOn (fun z => z * stdNormalPDF z) (Set.Ioi t) := by
    -- z * φ(z) is integrable because it has polynomial * Gaussian decay
    apply MeasureTheory.Integrable.integrableOn
    have h := integrable_mul_exp_neg_mul_sq (b := 1/2) (by norm_num : (0 : ℝ) < 1/2)
    -- Convert from z * exp(-(1/2)*z²) to z * stdNormalPDF z
    have h_eq : (fun z => z * stdNormalPDF z) =
        (fun z => (Real.sqrt (2 * Real.pi))⁻¹ * (z * Real.exp (-(1/2) * z^2))) := by
      ext z
      unfold stdNormalPDF
      ring_nf
    rw [h_eq]
    exact h.const_mul _
  -- 3. Tendsto (-φ) atTop (𝓝 0)
  have h_tendsto : Filter.Tendsto (fun z => -stdNormalPDF z) Filter.atTop (nhds 0) := by
    have : (0 : ℝ) = -0 := by ring
    rw [this]
    exact stdNormalPDF_tendsto_zero_atTop.neg
  rw [h_ftc h_deriv h_int h_tendsto]
  simp only [sub_neg_eq_add, zero_add]

/-- The first moment of z over the lower half-space {z ≤ t} is -φ(t). -/
lemma integral_id_mul_indicator_Iic (t : ℝ) :
    ∫ z, z * (Set.Iic t).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
    -stdNormalPDF t := by
  -- Use complement: Iic t ∪ Ioi t = univ, and 1_Iic + 1_Ioi = 1
  -- ∫ z · 1_{z ≤ t} dγ + ∫ z · 1_{z > t} dγ = ∫ z dγ = 0
  have h_mean_zero : ∫ z, z ∂(gaussianReal 0 1) = 0 := by
    simp only [ProbabilityTheory.integral_id_gaussianReal]
  have h_complement : ∀ z, z * (Set.Iic t).indicator (1 : ℝ → ℝ) z +
      z * (Set.Ioi t).indicator (1 : ℝ → ℝ) z = z := by
    intro z
    simp only [Set.indicator, Pi.one_apply]
    by_cases hz : z ≤ t
    · simp [hz, not_lt.mpr hz]
    · simp [hz, lt_of_not_ge hz]
  have h_int_Iic := integrable_id_mul_indicator (Set.Iic t) measurableSet_Iic
  have h_int_Ioi := integrable_id_mul_indicator (Set.Ioi t) measurableSet_Ioi
  -- `Ioi t` and `Ici t` differ by a null set (no atoms)
  have h_Ioi_eq_Ici : ∫ z, z * (Set.Ioi t).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) =
      ∫ z, z * (Set.Ici t).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
    apply MeasureTheory.integral_congr_ae
    have h_ae : Set.Ioi t =ᵐ[gaussianReal 0 1] Set.Ici t := by
      have _h_noatoms : MeasureTheory.NullSingletonClass (gaussianReal 0 1) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
      exact MeasureTheory.Ioi_ae_eq_Ici
    filter_upwards [h_ae] with z hz
    simp only [Set.indicator, Pi.one_apply]
    refine congr_arg (fun p => z * if p then (1 : ℝ) else 0) ?_
    exact propext hz
  -- ∫ z dγ = ∫ (z·1_Iic + z·1_Ioi) dγ = ∫ z·1_Iic dγ + ∫ z·1_Ioi dγ
  have h_split : ∫ z, z ∂(gaussianReal 0 1) =
      ∫ z, z * (Set.Iic t).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) +
      ∫ z, z * (Set.Ioi t).indicator (1 : ℝ → ℝ) z ∂(gaussianReal 0 1) := by
    rw [← integral_add h_int_Iic h_int_Ioi]
    apply integral_congr_ae
    filter_upwards with z using (h_complement z).symm
  rw [h_split, h_Ioi_eq_Ici, integral_id_mul_indicator_Ici] at h_mean_zero
  linarith

end Gaussian
