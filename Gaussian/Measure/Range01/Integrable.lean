import Gaussian.Measure.Basic

/-!
# Integrability of `[0, 1]`-valued functions under `γⁿ`

A measurable function with values in `[0, 1]` is integrable under the standard Gaussian.
-/

namespace Gaussian

open _root_.MeasureTheory

/-- A measurable `[0,1]`-valued function is integrable under the standard Gaussian product. -/
lemma integrable_of_range01 {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f (gaussianPi n) := by
  refine Integrable.of_bound (C := (1 : ℝ)) hf_meas.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  have hx0 : 0 ≤ f x := (hf_range x).1
  have hx1 : f x ≤ 1 := (hf_range x).2
  simpa [Real.norm_eq_abs, abs_of_nonneg hx0] using hx1

/-- Variant of `integrable_of_range01` with split nonnegativity and upper-bound hypotheses. -/
lemma integrable_of_nonneg_le_one {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Integrable f (gaussianPi n) :=
  integrable_of_range01 hf_meas (fun x => ⟨hf0 x, hf1 x⟩)

end Gaussian
