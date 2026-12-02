import Gaussian.Entropy.LogSum
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The log-sum inequality from Jensen's inequality

Reduces the integrated log-sum inequality `(∫ f) log (∫ f / ∫ g) ≤ ∫ f log (f/g)` to Jensen's
inequality for the convex function `x log x` applied to `f/g` under the tilted measure
`ν.withDensity (fun y => ENNReal.ofReal (g y))`, assuming positivity and integrability.
-/

namespace Gaussian

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section

lemma withDensity_ofReal_isFiniteMeasure
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {g : β → ℝ} (hg_nonneg : ∀ y, 0 ≤ g y) (hg_int : Integrable g ν) :
    IsFiniteMeasure (ν.withDensity fun y => ENNReal.ofReal (g y)) := by
  classical
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nonneg)]
  simp

lemma withDensity_ofReal_neZero
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {g : β → ℝ} (hg_pos : ∀ y, 0 < g y) (hg_int : Integrable g ν) :
    NeZero (ν.withDensity fun y => ENNReal.ofReal (g y)) := by
  classical
  refine ⟨?_⟩
  intro hzero
  have huniv : (ν.withDensity fun y => ENNReal.ofReal (g y)) Set.univ = 0 := by
    simp [hzero]
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
    (Filter.Eventually.of_forall fun y => le_of_lt (hg_pos y))] at huniv
  have hposint : 0 < ∫ y, g y ∂ν := integral_pos_of_forall_pos_prob hg_pos hg_int
  exact not_le_of_gt hposint (by simpa using huniv)

lemma integral_ratio_withDensity_eq
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f g : β → ℝ}
    (hg_meas : Measurable g)
    (hg_pos : ∀ y, 0 < g y) :
    ∫ y, (f y / g y) ∂(ν.withDensity fun y => ENNReal.ofReal (g y)) = ∫ y, f y ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)
    (fun y => f y / g y)]
  refine integral_congr_ae ?_
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (le_of_lt (hg_pos y)), smul_eq_mul]
  field_simp [(hg_pos y).ne']

lemma integral_ratio_mul_log_withDensity_eq
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f g : β → ℝ}
    (hg_meas : Measurable g)
    (hg_pos : ∀ y, 0 < g y) :
    ∫ y, ((f y / g y) * Real.log (f y / g y))
        ∂(ν.withDensity fun y => ENNReal.ofReal (g y)) =
      ∫ y, f y * Real.log (f y / g y) ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
    (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)
    (fun y => (f y / g y) * Real.log (f y / g y))]
  refine integral_congr_ae ?_
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (le_of_lt (hg_pos y)), smul_eq_mul]
  field_simp [(hg_pos y).ne']

/-- The proposition that for positive measurable `f, g` with `f`, `g` and `f log (f/g)`
`ν`-integrable, both `f/g` and `(f/g) log (f/g)` are integrable for the tilted measure
`ν.withDensity (ofReal ∘ g)`. It holds on every probability space
(`relativeEntropyPointwiseWithDensityIntegrabilityGeneric_of_base`). -/
def RelativeEntropyPointwiseWithDensityIntegrabilityGeneric
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] : Prop :=
  ∀ (f g : β → ℝ),
    (∀ y, 0 < f y) →
    (∀ y, 0 < g y) →
    Measurable f →
    Measurable g →
    Integrable f ν →
    Integrable g ν →
    Integrable (fun y => f y * Real.log (f y / g y)) ν →
    Integrable (fun y => f y / g y) (ν.withDensity fun y => ENNReal.ofReal (g y)) ∧
    Integrable (fun y => (f y / g y) * Real.log (f y / g y))
      (ν.withDensity fun y => ENNReal.ofReal (g y))

/-- Jensen's inequality for `x log x` under the tilted measure gives the integrated log-sum
inequality `relativeEntropyPointwiseAverageGeneric ν`. -/
theorem relativeEntropyPointwiseAverageGeneric_of_withDensityIntegrability
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    (hint : RelativeEntropyPointwiseWithDensityIntegrabilityGeneric ν) :
    relativeEntropyPointwiseAverageGeneric ν := by
  intro f g hf_pos hg_pos hf_meas hg_meas hf_int hg_int hkl_int
  let μg : Measure β := ν.withDensity fun y => ENNReal.ofReal (g y)
  let h : β → ℝ := fun y => f y / g y
  have hratio_int : Integrable h μg := (hint f g hf_pos hg_pos hf_meas hg_meas hf_int hg_int hkl_int).1
  have hratiolog_int :
      Integrable (fun y => h y * Real.log (h y)) μg :=
    (hint f g hf_pos hg_pos hf_meas hg_meas hf_int hg_int hkl_int).2
  have : IsFiniteMeasure μg :=
    withDensity_ofReal_isFiniteMeasure (fun y => le_of_lt (hg_pos y)) hg_int
  have : NeZero μg :=
    withDensity_ofReal_neZero hg_pos hg_int
  have hh_nonneg : ∀ᵐ y ∂μg, h y ∈ Set.Ici (0 : ℝ) := by
    filter_upwards with y
    exact div_nonneg (le_of_lt (hf_pos y)) (le_of_lt (hg_pos y))
  have hj :=
    Real.convexOn_mul_log.map_average_le Real.continuous_mul_log.continuousOn isClosed_Ici
      hh_nonneg hratio_int hratiolog_int
  have havg_eq : (⨍ y, h y ∂μg) = (∫ y, f y ∂ν) / (∫ y, g y ∂ν) := by
    rw [MeasureTheory.average_eq]
    change ((μg.real Set.univ)⁻¹) * ∫ y, h y ∂μg = _
    have hg_int_nonneg : 0 ≤ ∫ y, g y ∂ν := by
      exact integral_nonneg fun y => le_of_lt (hg_pos y)
    have hmass : μg.real Set.univ = ∫ y, g y ∂ν := by
      change ((ν.withDensity fun y => ENNReal.ofReal (g y)) Set.univ).toReal = ∫ y, g y ∂ν
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
        (Filter.Eventually.of_forall fun y => le_of_lt (hg_pos y))]
      simp [hg_int_nonneg]
    rw [hmass, integral_ratio_withDensity_eq hg_meas hg_pos]
    field_simp [(integral_pos_of_forall_pos_prob hg_pos hg_int).ne']
  have hrhs_eq : (⨍ y, h y * Real.log (h y) ∂μg) =
      (∫ y, f y * Real.log (f y / g y) ∂ν) / (∫ y, g y ∂ν) := by
    rw [MeasureTheory.average_eq]
    change ((μg.real Set.univ)⁻¹) * ∫ y, h y * Real.log (h y) ∂μg = _
    have hg_int_nonneg : 0 ≤ ∫ y, g y ∂ν := by
      exact integral_nonneg fun y => le_of_lt (hg_pos y)
    have hmass : μg.real Set.univ = ∫ y, g y ∂ν := by
      change ((ν.withDensity fun y => ENNReal.ofReal (g y)) Set.univ).toReal = ∫ y, g y ∂ν
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
        (Filter.Eventually.of_forall fun y => le_of_lt (hg_pos y))]
      simp [hg_int_nonneg]
    rw [hmass, integral_ratio_mul_log_withDensity_eq hg_meas hg_pos]
    field_simp [(integral_pos_of_forall_pos_prob hg_pos hg_int).ne']
  rw [havg_eq, hrhs_eq] at hj
  have hg_int_pos : 0 < ∫ y, g y ∂ν := integral_pos_of_forall_pos_prob hg_pos hg_int
  have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hg_int_pos)
  have hleft :
      (∫ y, g y ∂ν) *
          (((∫ y, f y ∂ν) / ∫ y, g y ∂ν) * Real.log ((∫ y, f y ∂ν) / ∫ y, g y ∂ν)) =
        (∫ y, f y ∂ν) * Real.log ((∫ y, f y ∂ν) / ∫ y, g y ∂ν) := by
    field_simp [(integral_pos_of_forall_pos_prob hg_pos hg_int).ne']
  have hright :
      (∫ y, g y ∂ν) *
          ((∫ y, f y * Real.log (f y / g y) ∂ν) / ∫ y, g y ∂ν) =
        ∫ y, f y * Real.log (f y / g y) ∂ν := by
    field_simp [(integral_pos_of_forall_pos_prob hg_pos hg_int).ne']
  rw [hleft, hright] at hmul
  exact hmul

end

end Gaussian
