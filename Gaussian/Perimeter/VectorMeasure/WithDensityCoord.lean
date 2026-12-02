import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi

import ForMathlib.MeasureTheory.SignedMeasure.FromDensity
import Gaussian.Perimeter.VectorMeasure.Polar

/-!
# Coordinates of `withDensityᵥ` for `Fin n → ℝ`-valued densities

Taking the `i`-th coordinate of a `withDensityᵥ` vector measure is the same as taking
`withDensityᵥ` with the `i`-th coordinate density. This is used in
`Gaussian.Perimeter.GaussGreenFromCoord`.
-/

namespace Gaussian

open scoped BigOperators
open _root_.MeasureTheory

noncomputable section

namespace VectorVariation

variable {α : Type*} [MeasurableSpace α]
variable {n : ℕ}

/-- For an integrable density `ν : α → ℝⁿ`, the `i`-th coordinate signed measure of
`μ.withDensityᵥ ν` is the signed measure with density `x ↦ ν x i`. -/
theorem coordSignedMeasure_withDensityᵥ_eq
    (μ : MeasureTheory.Measure α) {ν : α → (Fin n → ℝ)} (hν : MeasureTheory.Integrable ν μ) (i : Fin n) :
    coordSignedMeasure (n := n) (μ.withDensityᵥ ν) i =
      ForMathlib.SignedMeasure.ofMeasureDensity μ (fun x => ν x i) := by
  ext s hs
  classical
  have hνs : MeasureTheory.Integrable ν (μ.restrict s) := by
    simpa [MeasureTheory.IntegrableOn, hs] using hν.integrableOn
  have hνs_coord : ∀ j, MeasureTheory.Integrable (fun x => ν x j) (μ.restrict s) := by
    simpa [Function.comp] using
      (MeasureTheory.integrable_pi_iff (μ := μ.restrict s) (f := ν)).1 hνs
  have hcoord :
      (∫ x in s, ν x ∂μ) i = ∫ x in s, ν x i ∂μ := by
    simpa using (MeasureTheory.eval_integral (μ := μ.restrict s) (f := ν) hνs_coord i)
  have hν_coord : ∀ j, MeasureTheory.Integrable (fun x => ν x j) μ := by
    simpa [Function.comp] using (MeasureTheory.integrable_pi_iff (μ := μ) (f := ν)).1 hν
  have hwith : (μ.withDensityᵥ (fun x => ν x i)) s = ∫ x in s, ν x i ∂μ := by
    simpa using (MeasureTheory.withDensityᵥ_apply (μ := μ) (f := fun x => ν x i) (hν_coord i) hs)
  have hwithVec : (μ.withDensityᵥ ν) s = ∫ x in s, ν x ∂μ := by
    simpa using (MeasureTheory.withDensityᵥ_apply (μ := μ) (f := ν) hν hs)
  have hveci : (μ.withDensityᵥ ν) s i = ∫ x in s, ν x i ∂μ := by
    have := congrArg (fun g : Fin n → ℝ => g i) hwithVec
    simpa [hcoord] using this
  simp [VectorVariation.coordSignedMeasure, ForMathlib.SignedMeasure.ofMeasureDensity, hveci, hwith]

end VectorVariation

end

end Gaussian
