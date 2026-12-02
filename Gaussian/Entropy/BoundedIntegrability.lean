import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of entropy integrands under two-sided bounds

On a probability space, a measurable `f` with `0 < c ≤ f ≤ C` has `f log f` integrable, and
for two such functions `f log (f/g)` is integrable; both follow from explicit pointwise bounds
on `|x log x|` and `|f log (f/g)|`.
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

lemma integrable_of_bounded_prob
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} {M : ℝ}
    (hf_meas : Measurable f)
    (hbound : ∀ x, ‖f x‖ ≤ M) :
    Integrable f μ := by
  refine Integrable.mono' (integrable_const M) hf_meas.aestronglyMeasurable ?_
  filter_upwards with x
  exact hbound x

lemma abs_mul_log_le_of_bounds
    {c C x : ℝ}
    (hc : 0 < c) (hcx : c ≤ x) (hxC : x ≤ C) :
    |x * Real.log x| ≤ C * max |Real.log c| |Real.log C| := by
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le hc hcx) hxC
  have hlog_lower : Real.log c ≤ Real.log x := Real.log_le_log hc hcx
  have hlog_upper : Real.log x ≤ Real.log C := Real.log_le_log (lt_of_lt_of_le hc hcx) hxC
  have hlog_abs :
      |Real.log x| ≤ max |Real.log c| |Real.log C| := by
    refine abs_le.2 ?_
    constructor
    · calc
        -(max |Real.log c| |Real.log C|) ≤ -|Real.log c| := by
          gcongr
          exact le_max_left _ _
        _ ≤ Real.log c := by exact neg_abs_le _
        _ ≤ Real.log x := hlog_lower
    · calc
        Real.log x ≤ Real.log C := hlog_upper
        _ ≤ |Real.log C| := by exact le_abs_self _
        _ ≤ max |Real.log c| |Real.log C| := le_max_right _ _
  have hx_nonneg : 0 ≤ x := le_trans hc.le hcx
  calc
    |x * Real.log x| = x * |Real.log x| := by
      rw [abs_mul, abs_of_nonneg hx_nonneg]
    _ ≤ C * max |Real.log c| |Real.log C| := by
      gcongr

lemma abs_mul_log_ratio_le_of_bounds
    {c C f g : ℝ}
    (hc : 0 < c) (hf_low : c ≤ f) (hf_up : f ≤ C) (hg_low : c ≤ g) (hg_up : g ≤ C) :
    |f * Real.log (f / g)| ≤ C * max |Real.log (c / C)| |Real.log (C / c)| := by
  have hC_pos : 0 < C := lt_of_lt_of_le (lt_of_lt_of_le hc hf_low) hf_up
  have hg_pos : 0 < g := lt_of_lt_of_le hc hg_low
  have hratio_low : c / C ≤ f / g := by
    rw [div_le_div_iff₀ hC_pos hg_pos]
    nlinarith
  have hratio_up : f / g ≤ C / c := by
    rw [div_le_div_iff₀ hg_pos hc]
    nlinarith
  have hratio_pos : 0 < f / g := div_pos (lt_of_lt_of_le hc hf_low) hg_pos
  have hlog_abs :
      |Real.log (f / g)| ≤ max |Real.log (c / C)| |Real.log (C / c)| := by
    have hlog_lower : Real.log (c / C) ≤ Real.log (f / g) :=
      Real.log_le_log (div_pos hc hC_pos) hratio_low
    have hlog_upper : Real.log (f / g) ≤ Real.log (C / c) :=
      Real.log_le_log hratio_pos hratio_up
    refine abs_le.2 ?_
    constructor
    · calc
        -(max |Real.log (c / C)| |Real.log (C / c)|) ≤ -|Real.log (c / C)| := by
          gcongr
          exact le_max_left _ _
        _ ≤ Real.log (c / C) := by exact neg_abs_le _
        _ ≤ Real.log (f / g) := hlog_lower
    · calc
        Real.log (f / g) ≤ Real.log (C / c) := hlog_upper
        _ ≤ |Real.log (C / c)| := by exact le_abs_self _
        _ ≤ max |Real.log (c / C)| |Real.log (C / c)| := le_max_right _ _
  have hf_nonneg : 0 ≤ f := le_trans hc.le hf_low
  calc
    |f * Real.log (f / g)| = f * |Real.log (f / g)| := by
      rw [abs_mul, abs_of_nonneg hf_nonneg]
    _ ≤ C * max |Real.log (c / C)| |Real.log (C / c)| := by
      gcongr

/-- On a probability space, `f log f` is integrable when `f` is measurable with
`0 < c ≤ f ≤ C`. -/
theorem integrable_mul_log_of_bounds_prob
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f : β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hf : ∀ y, c ≤ f y ∧ f y ≤ C)
    (hf_meas : Measurable f) :
    Integrable (fun y => f y * Real.log (f y)) ν := by
  refine integrable_of_bounded_prob
      (M := C * max |Real.log c| |Real.log C|)
      ?_ ?_
  · exact hf_meas.mul ((Real.measurable_log).comp hf_meas)
  · intro y
    simpa [Real.norm_eq_abs] using abs_mul_log_le_of_bounds hc (hf y).1 (hf y).2

/-- On a probability space, `f log (f/g)` is integrable when `f` and `g` are measurable with
values in `[c, C]` for some `0 < c`. -/
theorem integrable_mul_log_ratio_of_bounds_prob
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f g : β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hf : ∀ y, c ≤ f y ∧ f y ≤ C)
    (hg : ∀ y, c ≤ g y ∧ g y ≤ C)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g) :
    Integrable (fun y => f y * Real.log (f y / g y)) ν := by
  refine integrable_of_bounded_prob
      (M := C * max |Real.log (c / C)| |Real.log (C / c)|)
      ?_ ?_
  · exact hf_meas.mul ((Real.measurable_log).comp (hf_meas.div hg_meas))
  · intro y
    simpa [Real.norm_eq_abs] using
      abs_mul_log_ratio_le_of_bounds hc
        (hf y).1 (hf y).2 (hg y).1 (hg y).2
