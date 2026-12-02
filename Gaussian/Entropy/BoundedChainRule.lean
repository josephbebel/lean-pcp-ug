import Gaussian.Entropy.BoundedIntegrability
import Gaussian.Entropy.ChainRule

/-!
# The entropy chain rule for bounded functions

On a product of probability spaces, a measurable `F` with `0 < c ≤ F ≤ C` satisfies all the
integrability conditions of the entropy chain rule (its sections and right marginal take values
in `[c, C]`), so the chain rule
`Ent_{μ⊗ν}(F) = ∫ Ent_ν(F(x, ·)) dμ(x) + Ent_μ(x ↦ ∫ F(x, y) dν(y))` holds for it
(`productEntropyChainRuleRight_of_bounds_prob`).
-/

namespace Gaussian

open _root_.MeasureTheory

noncomputable section

theorem integrable_prod_of_bounds_prob
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hF : ∀ p, c ≤ F p ∧ F p ≤ C)
    (hF_meas : Measurable F) :
    Integrable F (μ.prod ν) := by
  refine integrable_of_bounded_prob (M := max C 0) hF_meas ?_
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc.le (hF p).1)]
  exact le_trans (hF p).2 (le_max_left C 0)

theorem integrable_prod_mul_log_of_bounds_prob
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hF : ∀ p, c ≤ F p ∧ F p ≤ C)
    (hF_meas : Measurable F) :
    Integrable (fun p => F p * Real.log (F p)) (μ.prod ν) := by
  exact integrable_mul_log_of_bounds_prob hc hF hF_meas

theorem integrable_section_of_bounds_prob
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hF : ∀ p, c ≤ F p ∧ F p ≤ C)
    (hF_meas : Measurable F) (x : α) :
    Integrable (fun y => F (x, y)) ν := by
  refine integrable_of_bounded_prob (M := max C 0)
      (hF_meas.comp (measurable_const.prodMk measurable_id)) ?_
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc.le (hF (x, y)).1)]
  exact le_trans (hF (x, y)).2 (le_max_left C 0)

theorem integrable_leftSection_of_bounds_prob
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hF : ∀ p, c ≤ F p ∧ F p ≤ C)
    (hF_meas : Measurable F) (y : β) :
    Integrable (fun x => F (x, y)) μ := by
  refine integrable_of_bounded_prob (M := max C 0)
      (hF_meas.comp (measurable_id.prodMk measurable_const)) ?_
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc.le (hF (x, y)).1)]
  exact le_trans (hF (x, y)).2 (le_max_left C 0)

/-- If `c ≤ F ≤ C` pointwise, then the right marginal `x ↦ ∫ F(x, y) dν(y)` also takes
values in `[c, C]`. -/
theorem productMarginalRight_bounds_prob
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hF : ∀ p, c ≤ F p ∧ F p ≤ C)
    (hF_meas : Measurable F) :
    ∀ x, c ≤ productMarginalRightGeneric ν F x ∧ productMarginalRightGeneric ν F x ≤ C := by
  intro x
  have hsec_int := integrable_section_of_bounds_prob (ν := ν) hc hF hF_meas x
  have hc_int : Integrable (fun _ : β => c) ν := integrable_const c
  have hC_int : Integrable (fun _ : β => C) ν := integrable_const C
  constructor
  · calc
      c = ∫ y, c ∂ν := by simp
      _ ≤ ∫ y, F (x, y) ∂ν := by
        exact integral_mono hc_int hsec_int (fun y => (hF (x, y)).1)
  · calc
      ∫ y, F (x, y) ∂ν ≤ ∫ y, C ∂ν := by
        exact integral_mono hsec_int hC_int (fun y => (hF (x, y)).2)
      _ = C := by simp

theorem integrable_productMarginalRight_of_bounds_prob
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hF : ∀ p, c ≤ F p ∧ F p ≤ C)
    (hF_meas : Measurable F) :
    Integrable (productMarginalRightGeneric ν F) μ := by
  have hMarg_meas : Measurable (productMarginalRightGeneric ν F) := by
    exact
      (MeasureTheory.StronglyMeasurable.integral_prod_right'
        hF_meas.stronglyMeasurable).measurable
  refine integrable_of_bounded_prob (M := max C 0) hMarg_meas ?_
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc.le (productMarginalRight_bounds_prob (ν := ν) hc hF hF_meas x).1)]
  exact le_trans (productMarginalRight_bounds_prob (ν := ν) hc hF hF_meas x).2 (le_max_left C 0)

theorem integrable_productMarginalRight_mul_log_of_bounds_prob
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hF : ∀ p, c ≤ F p ∧ F p ≤ C)
    (hF_meas : Measurable F) :
    Integrable
      (fun x => productMarginalRightGeneric ν F x * Real.log (productMarginalRightGeneric ν F x))
      μ := by
  exact
    integrable_mul_log_of_bounds_prob (ν := μ) hc
      (productMarginalRight_bounds_prob (ν := ν) hc hF hF_meas)
      (by
        exact
          (MeasureTheory.StronglyMeasurable.integral_prod_right'
            hF_meas.stronglyMeasurable).measurable)

/-- For measurable `F` with `0 < c ≤ F ≤ C`, the function `F`, all its sections, and its
right marginal are integrable. -/
theorem bounded_productEntropy_integrability_data_of_bounds_prob
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α × β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hF : ∀ p, c ≤ F p ∧ F p ≤ C)
    (hF_meas : Measurable F) :
    Integrable F (μ.prod ν) ∧
    (∀ y, Integrable (fun x => F (x, y)) μ) ∧
    (∀ x, Integrable (fun y => F (x, y)) ν) ∧
    Integrable (productMarginalRightGeneric ν F) μ := by
  refine ⟨integrable_prod_of_bounds_prob (μ := μ) (ν := ν) hc hF hF_meas, ?_, ?_, ?_⟩
  · intro y
    exact integrable_leftSection_of_bounds_prob (μ := μ) (ν := ν) hc hF hF_meas y
  · intro x
    exact integrable_section_of_bounds_prob (ν := ν) hc hF hF_meas x
  · exact integrable_productMarginalRight_of_bounds_prob (μ := μ) (ν := ν) hc hF hF_meas

/-- The entropy chain rule
`Ent_{μ⊗ν}(F) = ∫ Ent_ν(F(x, ·)) dμ(x) + Ent_μ(x ↦ ∫ F(x, y) dν(y))` for measurable `F` with
`0 < c ≤ F ≤ C` on a product of probability spaces. -/
theorem productEntropyChainRuleRight_of_bounds_prob
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite μ] [SFinite ν]
    {F : α × β → ℝ} {c C : ℝ}
    (hc : 0 < c)
    (hF : ∀ p, c ≤ F p ∧ F p ≤ C)
    (hF_meas : Measurable F) :
    productEntropyGeneric μ ν F =
      ∫ x, productEntropyRightSectionGeneric ν F x ∂μ +
      productMarginalEntropyRightGeneric μ ν F := by
  exact
    productEntropyChainRuleRightIntegrableGeneric_theorem
      F
      (fun p => lt_of_lt_of_le hc (hF p).1)
      hF_meas
      (integrable_prod_of_bounds_prob (μ := μ) (ν := ν) hc hF hF_meas)
      (integrable_prod_mul_log_of_bounds_prob (μ := μ) (ν := ν) hc hF hF_meas)
      (integrable_productMarginalRight_mul_log_of_bounds_prob (μ := μ) (ν := ν) hc hF hF_meas)

end

end Gaussian
