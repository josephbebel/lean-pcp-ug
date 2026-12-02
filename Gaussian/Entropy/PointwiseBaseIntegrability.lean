import Gaussian.Entropy.PointwiseLogSum
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability under the tilted measure

Transfer of integrability from a probability measure `ν` to the tilted measure
`ν.withDensity (ofReal ∘ g)` for positive measurable `g`: `f/g` is integrable for the tilted
measure when `f` is integrable for `ν`, and `(f/g) log (f/g)` is when `f log (f/g)` is. With
these, the integrated log-sum inequality holds for positive measurable `f, g` with `f`, `g` and
`f log (f/g)` integrable (`relativeEntropyPointwiseAverage_of_base`).
-/

namespace Gaussian

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section

/-- The proposition that `f log (f/g)` is `ν`-integrable for all positive measurable integrable
`f` and `g`. This is a strong universal claim that fails in general; the lemmas of this file do
not use it and assume integrability of `f log (f/g)` explicitly. -/
def RelativeEntropyPointwiseBaseIntegrabilityGeneric
    {β : Type*} [MeasurableSpace β] (ν : Measure β) [IsProbabilityMeasure ν] : Prop :=
  ∀ (f g : β → ℝ),
    (∀ y, 0 < f y) →
    (∀ y, 0 < g y) →
    Measurable f →
    Measurable g →
    Integrable f ν →
    Integrable g ν →
    Integrable (fun y => f y * Real.log (f y / g y)) ν

lemma integrable_ratio_withDensity_of_base
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f g : β → ℝ}
    (hf_int : Integrable f ν) (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y) :
    Integrable (fun y => f y / g y) (ν.withDensity fun y => ENNReal.ofReal (g y)) := by
  rw [MeasureTheory.integrable_withDensity_iff
    (g := fun y => f y / g y)
    (by fun_prop) (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  have hratio :
      (fun y => (f y / g y) * (ENNReal.ofReal (g y)).toReal) = f := by
    funext y
    rw [ENNReal.toReal_ofReal (le_of_lt (hg_pos y))]
    field_simp [(hg_pos y).ne']
  simpa [hratio] using hf_int

lemma integrable_ratio_mul_log_withDensity_of_base
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f g : β → ℝ}
    (hkl_int : Integrable (fun y => f y * Real.log (f y / g y)) ν)
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y) :
    Integrable (fun y => (f y / g y) * Real.log (f y / g y))
      (ν.withDensity fun y => ENNReal.ofReal (g y)) := by
  rw [MeasureTheory.integrable_withDensity_iff
    (g := fun y => (f y / g y) * Real.log (f y / g y))
    (by fun_prop) (Filter.Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
  have hratio :
      (fun y => ((f y / g y) * Real.log (f y / g y)) * (ENNReal.ofReal (g y)).toReal) =
        (fun y => f y * Real.log (f y / g y)) := by
    funext y
    rw [ENNReal.toReal_ofReal (le_of_lt (hg_pos y))]
    field_simp [(hg_pos y).ne']
  simpa [hratio] using hkl_int

/-- `RelativeEntropyPointwiseWithDensityIntegrabilityGeneric ν` holds for every probability
measure `ν`. -/
theorem relativeEntropyPointwiseWithDensityIntegrabilityGeneric_of_base
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    :
    RelativeEntropyPointwiseWithDensityIntegrabilityGeneric ν := by
  intro f g hf_pos hg_pos hf_meas hg_meas hf_int hg_int hkl_int
  refine ⟨?_, ?_⟩
  · exact integrable_ratio_withDensity_of_base hf_int hg_meas hg_pos
  · exact integrable_ratio_mul_log_withDensity_of_base hkl_int hg_meas hg_pos

/-- The integrated log-sum inequality: for positive measurable `f, g` with `f`, `g` and
`f log (f/g)` integrable for the probability measure `ν`,
`(∫ f) log (∫ f / ∫ g) ≤ ∫ f log (f/g)`. -/
theorem relativeEntropyPointwiseAverage_of_base
    {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f g : β → ℝ}
    (hf_pos : ∀ y, 0 < f y)
    (hg_pos : ∀ y, 0 < g y)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_int : Integrable f ν)
    (hg_int : Integrable g ν)
    (hkl_int : Integrable (fun y => f y * Real.log (f y / g y)) ν) :
    (∫ y, f y ∂ν) * Real.log ((∫ y, f y ∂ν) / (∫ y, g y ∂ν)) ≤
      ∫ y, f y * Real.log (f y / g y) ∂ν := by
  let hint : RelativeEntropyPointwiseWithDensityIntegrabilityGeneric ν := by
    intro f g hf_pos hg_pos hf_meas hg_meas hf_int hg_int hkl_int
    refine ⟨?_, ?_⟩
    · exact integrable_ratio_withDensity_of_base hf_int hg_meas hg_pos
    · exact integrable_ratio_mul_log_withDensity_of_base hkl_int hg_meas hg_pos
  exact
    relativeEntropyPointwiseAverageGeneric_of_withDensityIntegrability hint
      f g hf_pos hg_pos hf_meas hg_meas hf_int hg_int hkl_int

end

end Gaussian
