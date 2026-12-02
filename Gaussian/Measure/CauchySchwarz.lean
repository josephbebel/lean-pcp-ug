import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Basic.ENNReal.Holder

/-!
# Cauchy–Schwarz and Jensen bounds for real integrals

On a probability space, `∫ |h| ≤ (∫ h²)^{1/2}` and `(∫ h)² ≤ ∫ h²`; for an arbitrary measure,
`∫ |f g| ≤ (∫ f²)^{1/2} (∫ g²)^{1/2}`.
-/

namespace Gaussian

open scoped BigOperators ENNReal
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

/-- On a probability space, the `L¹` norm is bounded by the `L²` norm. -/
lemma integral_abs_le_sqrt_integral_sq_of_isProbabilityMeasure
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (h : α → ℝ)
    (h_meas : AEStronglyMeasurable h μ)
    (h_int_sq : Integrable (fun x => h x ^ (2 : ℕ)) μ) :
    (∫ x, |h x| ∂μ) ≤ Real.sqrt (∫ x, (h x) ^ (2 : ℕ) ∂μ) := by
  have h_nonneg : 0 ≤ᵐ[μ] fun x => |h x| := by
    filter_upwards with x
    exact abs_nonneg _
  have h_one_nonneg : 0 ≤ᵐ[μ] fun _x : α => (1 : ℝ) := by
    filter_upwards with _x
    exact zero_le_one
  have h_memLp : MemLp h 2 μ :=
    (memLp_two_iff_integrable_sq (μ := μ) h_meas).2 (by simpa [pow_two] using h_int_sq)
  have h_memLp_abs : MemLp (fun x => |h x|) 2 μ := by
    exact MeasureTheory.MemLp.abs h_memLp
  have h_memLp_one : MemLp (fun _x : α => (1 : ℝ)) 2 μ := by
    have h_memLp_one' :
        MemLp (fun _x : α => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa using
        (MeasureTheory.memLp_const (μ := μ) (p := ENNReal.ofReal (2 : ℝ)) (c := (1 : ℝ)))
    simpa using h_memLp_one'
  have hpq : (2 : ℝ).HolderConjugate (2 : ℝ) := by
    simpa using (HolderConjugate.two_two : (2 : ℝ).HolderConjugate (2 : ℝ))
  have h_memLp_abs' : MemLp (fun x => |h x|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using h_memLp_abs
  have h_memLp_one' : MemLp (fun _x : α => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using h_memLp_one
  have hholder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ)) hpq
      h_nonneg h_one_nonneg h_memLp_abs' h_memLp_one'
  simpa [Real.rpow_natCast, Real.sqrt_eq_rpow, mul_one] using hholder

/-- Cauchy–Schwarz under an arbitrary measure: for `f, g` with `f², g²` integrable,
`∫ |f| |g| ≤ (∫ f²)^{1/2} (∫ g²)^{1/2}`. -/
lemma integral_abs_mul_le_sqrt_mul_sqrt
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f g : Ω → ℝ)
    (hf_meas : MeasureTheory.AEStronglyMeasurable f μ)
    (hg_meas : MeasureTheory.AEStronglyMeasurable g μ)
    (hf_sq_int : MeasureTheory.Integrable (fun ω => (f ω) ^ 2) μ)
    (hg_sq_int : MeasureTheory.Integrable (fun ω => (g ω) ^ 2) μ) :
    ∫ ω, |f ω| * |g ω| ∂μ ≤
      Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
  have hsq_f : ∀ ω, |f ω| ^ 2 = (f ω) ^ 2 := fun ω => sq_abs (f ω)
  have hsq_g : ∀ ω, |g ω| ^ 2 = (g ω) ^ 2 := fun ω => sq_abs (g ω)
  have hf_abs_meas : MeasureTheory.AEStronglyMeasurable (fun ω => |f ω|) μ :=
    hf_meas.norm
  have hg_abs_meas : MeasureTheory.AEStronglyMeasurable (fun ω => |g ω|) μ :=
    hg_meas.norm
  have hf_abs_memLp : MeasureTheory.MemLp (fun ω => |f ω|) 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hf_abs_meas]
    convert hf_sq_int using 1
    funext ω
    exact hsq_f ω
  have hg_abs_memLp : MeasureTheory.MemLp (fun ω => |g ω|) 2 μ := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hg_abs_meas]
    convert hg_sq_int using 1
    funext ω
    exact hsq_g ω
  have hf_nonneg : 0 ≤ᵐ[μ] (fun ω => |f ω|) := by
    filter_upwards with ω
    exact abs_nonneg _
  have hg_nonneg : 0 ≤ᵐ[μ] (fun ω => |g ω|) := by
    filter_upwards with ω
    exact abs_nonneg _
  have h_two_eq : (2 : ENNReal) = ENNReal.ofReal 2 := by
    norm_num
  rw [h_two_eq] at hf_abs_memLp hg_abs_memLp
  have hholder :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      hf_nonneg hg_nonneg hf_abs_memLp hg_abs_memLp
  calc
    ∫ ω, |f ω| * |g ω| ∂μ
        ≤ (∫ ω, |f ω| ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
            (∫ ω, |g ω| ^ 2 ∂μ) ^ (1 / 2 : ℝ) := hholder
    _ = (∫ ω, (f ω) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫ ω, (g ω) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        congr 1 <;> congr 1 <;>
          exact MeasureTheory.integral_congr_ae
            (Filter.Eventually.of_forall (by simp [sq_abs]))
    _ = Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) *
          Real.sqrt (∫ ω, (g ω) ^ 2 ∂μ) := by
        simp only [Real.sqrt_eq_rpow, one_div]

/-- On a probability space, Jensen's (or the Cauchy–Schwarz) inequality gives
`(∫ h)² ≤ ∫ h²`. -/
lemma sq_integral_le_integral_sq_of_isProbabilityMeasure
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (h : α → ℝ)
    (h_meas : AEStronglyMeasurable h μ)
    (h_int_sq : Integrable (fun x => h x ^ (2 : ℕ)) μ) :
    (∫ x, h x ∂μ) ^ (2 : ℕ) ≤ ∫ x, (h x) ^ (2 : ℕ) ∂μ := by
  have habs :
      |∫ x, h x ∂μ| ≤ ∫ x, |h x| ∂μ := by
    simpa using (MeasureTheory.abs_integral_le_integral_abs (μ := μ) (f := h))
  have hholder :
      (∫ x, |h x| ∂μ) ≤ Real.sqrt (∫ x, (h x) ^ (2 : ℕ) ∂μ) :=
    integral_abs_le_sqrt_integral_sq_of_isProbabilityMeasure μ h h_meas h_int_sq
  have habs2 :
      |∫ x, h x ∂μ| ≤ Real.sqrt (∫ x, (h x) ^ (2 : ℕ) ∂μ) :=
    habs.trans hholder
  have hsq :
      (|∫ x, h x ∂μ|) * (|∫ x, h x ∂μ|) ≤
        Real.sqrt (∫ x, (h x) ^ (2 : ℕ) ∂μ) * Real.sqrt (∫ x, (h x) ^ (2 : ℕ) ∂μ) := by
    exact mul_self_le_mul_self (abs_nonneg _) habs2
  have hsq_nonneg :
      0 ≤ ∫ x, (h x) ^ (2 : ℕ) ∂μ := by
    refine MeasureTheory.integral_nonneg_of_ae ?_
    filter_upwards with x
    exact sq_nonneg (h x)
  have hsq' :
      (|∫ x, h x ∂μ|) * (|∫ x, h x ∂μ|) ≤ ∫ x, (h x) ^ (2 : ℕ) ∂μ := by
    calc
      (|∫ x, h x ∂μ|) * (|∫ x, h x ∂μ|)
          ≤ Real.sqrt (∫ x, (h x) ^ (2 : ℕ) ∂μ) * Real.sqrt (∫ x, (h x) ^ (2 : ℕ) ∂μ) := hsq
      _ = ∫ x, (h x) ^ (2 : ℕ) ∂μ := by
          simpa using (Real.mul_self_sqrt hsq_nonneg)
  simpa [pow_two, abs_mul_abs_self] using hsq'

/-- On a probability space, bounded measurable functions satisfy `(∫ h)^2 ≤ ∫ h^2`. -/
lemma sq_integral_le_integral_sq_of_bdd
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {h : α → ℝ} (hh_meas : Measurable h)
    (hh_bdd : ∃ M : ℝ, ∀ x, |h x| ≤ M) :
    (∫ x, h x ∂μ) ^ (2 : ℕ) ≤ ∫ x, (h x) ^ (2 : ℕ) ∂μ := by
  obtain ⟨M, hM⟩ := hh_bdd
  have h_int_sq : Integrable (fun x => (h x) ^ (2 : ℕ)) μ := by
    refine Integrable.of_bound (hh_meas.pow_const 2 |>.aestronglyMeasurable) (M ^ (2 : ℕ)) ?_
    refine Filter.Eventually.of_forall ?_
    intro x
    have hsq : (h x) ^ (2 : ℕ) ≤ M ^ (2 : ℕ) := by
      have habs : |h x| ≤ |M| := le_trans (hM x) (le_abs_self M)
      simpa [pow_two, sq_abs] using (sq_le_sq.2 habs)
    have hnonneg : 0 ≤ (h x) ^ (2 : ℕ) := by positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsq
  exact sq_integral_le_integral_sq_of_isProbabilityMeasure μ h hh_meas.aestronglyMeasurable h_int_sq

end

end Gaussian
