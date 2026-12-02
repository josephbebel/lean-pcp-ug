import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# A signed measure as a density with respect to its total variation

A signed measure `s` equals `|s|.withDensityᵥ (s.rnDeriv |s|)`, where `|s| = s.totalVariation`,
so `s i = ∫ x in i, s.rnDeriv |s| x ∂|s|` for every measurable `i`
(`apply_eq_setIntegral_rnDeriv_totalVariation`).

Together with `ForMathlib.SignedMeasure.ae_abs_rnDeriv_totalVariation_le_one`, this writes a
signed measure, for example a difference of two finite measures, as `g · μ` with `μ = |s|` and
`|g| ≤ 1`.
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace SignedMeasure

variable {α : Type*} [MeasurableSpace α]

/-- A signed measure is absolutely continuous with respect to its total variation. -/
theorem absolutelyContinuous_totalVariation_toENNRealVectorMeasure
    (s : MeasureTheory.SignedMeasure α) :
    s ≪ᵥ s.totalVariation.toENNRealVectorMeasure := by
  -- Use the characterization `s ≪ᵥ μ ↔ s.totalVariation ≪ μ.ennrealToMeasure`.
  -- Here `μ = s.totalVariation.toENNRealVectorMeasure`, and `μ.ennrealToMeasure = s.totalVariation`.
  have htv : s.totalVariation ≪ s.totalVariation := Measure.AbsolutelyContinuous.rfl
  have : s.totalVariation ≪ s.totalVariation.toENNRealVectorMeasure.ennrealToMeasure := by
    simpa using htv
  exact (MeasureTheory.SignedMeasure.absolutelyContinuous_ennreal_iff s
    s.totalVariation.toENNRealVectorMeasure).2 this

/-- A signed measure `s` is the measure with density `s.rnDeriv s.totalVariation` with respect
to `s.totalVariation`. -/
theorem withDensityᵥ_rnDeriv_totalVariation_eq
    (s : MeasureTheory.SignedMeasure α) :
    s.totalVariation.withDensityᵥ (s.rnDeriv s.totalVariation) = s := by
  -- Radon–Nikodym theorem for signed measures with `μ = s.totalVariation`, which is finite.
  let : IsFiniteMeasure s.totalVariation := by
    -- `totalVariation = posPart + negPart`, and both parts are finite.
    dsimp [MeasureTheory.SignedMeasure.totalVariation]
    infer_instance
  simpa using
    (MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq (s := s) (μ := s.totalVariation)
      (absolutelyContinuous_totalVariation_toENNRealVectorMeasure (s := s)))

/-- `s i = ∫ x in i, s.rnDeriv s.totalVariation x ∂s.totalVariation` for every measurable `i`. -/
theorem apply_eq_setIntegral_rnDeriv_totalVariation
    (s : MeasureTheory.SignedMeasure α) {i : Set α} (hi : MeasurableSet i) :
    s i = ∫ x in i, s.rnDeriv s.totalVariation x ∂s.totalVariation := by
  -- Evaluate the identity `withDensityᵥ_rnDeriv_totalVariation_eq` on a measurable set.
  let : IsFiniteMeasure s.totalVariation := by
    dsimp [MeasureTheory.SignedMeasure.totalVariation]
    infer_instance
  have h := congrArg (fun t : MeasureTheory.SignedMeasure α => t i)
    (withDensityᵥ_rnDeriv_totalVariation_eq (s := s))
  -- Expand the `withDensityᵥ` set value as an integral.
  have h' :
      (s.totalVariation.withDensityᵥ (s.rnDeriv s.totalVariation)) i =
        ∫ x in i, s.rnDeriv s.totalVariation x ∂s.totalVariation := by
    simpa using (MeasureTheory.withDensityᵥ_apply (MeasureTheory.SignedMeasure.integrable_rnDeriv s
      s.totalVariation) hi)
  simpa [h'] using h.symm

end SignedMeasure

end
