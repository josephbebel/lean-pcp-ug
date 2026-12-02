import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Bounding a measure by its total mass

If `μ univ ≤ c` then `μ s ≤ c` for every set `s`, by monotonicity of `μ`.
-/

namespace ForMathlib

open _root_.MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- If `μ univ ≤ c`, then `μ s ≤ c` for every set `s`. -/
theorem measure_le_of_univ_le {μ : Measure α} {c : ENNReal} (hμ : μ Set.univ ≤ c) (s : Set α) :
    μ s ≤ c := by
  have : μ s ≤ μ Set.univ := measure_mono (Set.subset_univ s)
  exact this.trans hμ

theorem measure_le_of_univ_le_of_measurable {μ : Measure α} {c : ENNReal}
    (hμ : μ Set.univ ≤ c) {s : Set α} (_hs : MeasurableSet s) :
    μ s ≤ c :=
  measure_le_of_univ_le (μ := μ) hμ s

end ForMathlib
