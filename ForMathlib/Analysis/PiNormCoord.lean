import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

/-!
# Small lemmas about the sup norm on `Fin n → ℝ`

Each coordinate is bounded by the sup norm, and the coordinates of an a.e. strongly measurable
`Fin n → ℝ`-valued function are a.e. strongly measurable.
-/

namespace ForMathlib

open scoped BigOperators

lemma abs_coord_le_norm {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ ‖v‖ := by
  -- `Fin n → ℝ` carries the sup norm; coordinates are bounded by it.
  simpa [Real.norm_eq_abs] using (norm_le_pi_norm (f := v) i)

lemma aestronglyMeasurable_pi_apply {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {n : ℕ} {v : α → Fin n → ℝ} (hv : MeasureTheory.AEStronglyMeasurable v μ) (i : Fin n) :
    MeasureTheory.AEStronglyMeasurable (fun x => v x i) μ := by
  -- Use the continuous linear projection onto the `i`-th coordinate.
  simpa [ContinuousLinearMap.proj_apply] using
    ((ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hv)

end ForMathlib
