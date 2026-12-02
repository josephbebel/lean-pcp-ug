import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gaussian-weighted Hausdorff measures

This file defines a Gaussian-type density on `Fin n → ℝ`, Gaussian-weighted Hausdorff measures,
and the Gaussian-weighted `(n-1)`-dimensional Hausdorff measure `gaussianSurfaceMeasure`, and
proves their basic measurability properties.

## Implementation notes

On `Fin n → ℝ` mathlib's norm and metric are the sup norm, so `‖x‖` below is `maxᵢ |xᵢ|` and the
Hausdorff measures are taken for the sup metric. For `n ≥ 2` the density `gaussianDensityReal` is
therefore not the standard Gaussian density `(2π)^{-n/2} exp(-|x|²/2)` with `|x|` Euclidean.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

/-- The function `x ↦ exp(-‖x‖²/2) / (√(2π))ⁿ` on `Fin n → ℝ`, where `‖x‖` is the sup norm.
For `n ≤ 1` this is the standard Gaussian density; for `n ≥ 2` it is not (the standard density
uses the Euclidean norm). -/
def gaussianDensityReal (n : ℕ) (x : Rn(n)) : ℝ :=
  (Real.exp (-(‖x‖ ^ 2 / 2))) / ((Real.sqrt 2 * Real.sqrt Real.pi) ^ n)

/-- `gaussianDensityReal` as an `ℝ≥0∞`-valued function, for use with `withDensity`. -/
def gaussianDensity (n : ℕ) (x : Rn(n)) : ENNReal :=
  ENNReal.ofReal (gaussianDensityReal n x)

lemma gaussianDensityReal_nonneg (n : ℕ) (x : Rn(n)) : 0 ≤ gaussianDensityReal n x := by
  have hnum : 0 ≤ Real.exp (-(‖x‖ ^ 2 / 2)) := by exact le_of_lt (Real.exp_pos _)
  have hden : 0 ≤ (Real.sqrt 2 * Real.sqrt Real.pi) ^ n := by
    exact pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _
  exact div_nonneg hnum hden

lemma gaussianDensity_nonneg (n : ℕ) (x : Rn(n)) : 0 ≤ gaussianDensity n x := by
  simp [gaussianDensity]

lemma continuous_gaussianDensityReal (n : ℕ) : Continuous (gaussianDensityReal n : Rn(n) → ℝ) := by
  have hnorm2 : Continuous fun x : Rn(n) => ‖x‖ ^ (2 : ℕ) :=
    (continuous_norm : Continuous fun x : Rn(n) => ‖x‖).pow 2
  have hneg : Continuous fun x : Rn(n) => -((‖x‖ ^ (2 : ℕ)) / 2) :=
    continuous_neg.comp (hnorm2.div_const 2)
  have hexp : Continuous fun x : Rn(n) => Real.exp (-((‖x‖ ^ (2 : ℕ)) / 2)) :=
    Real.continuous_exp.comp hneg
  have hdiv :
      Continuous fun x : Rn(n) =>
        Real.exp (-((‖x‖ ^ (2 : ℕ)) / 2)) / ((Real.sqrt 2 * Real.sqrt Real.pi) ^ n) :=
    (hexp.div_const ((Real.sqrt 2 * Real.sqrt Real.pi) ^ n))
  exact hdiv

lemma measurable_gaussianDensityReal (n : ℕ) : Measurable (gaussianDensityReal n : Rn(n) → ℝ) :=
  (continuous_gaussianDensityReal n).measurable

lemma measurable_gaussianDensity (n : ℕ) : Measurable (gaussianDensity n : Rn(n) → ENNReal) := by
  exact ENNReal.measurable_ofReal.comp (measurable_gaussianDensityReal n)

/-- The `d`-dimensional Hausdorff measure on `Fin n → ℝ` (for the sup metric); an abbreviation
for `MeasureTheory.Measure.hausdorffMeasure d`. -/
abbrev hausdorff (d : ℝ) : Measure (Rn(n)) :=
  MeasureTheory.Measure.hausdorffMeasure d

/-- The `d`-dimensional Hausdorff measure on `Fin n → ℝ` weighted by `gaussianDensity n`. -/
def gaussianHausdorff (n : ℕ) (d : ℝ) : Measure (Rn(n)) :=
  (MeasureTheory.Measure.hausdorffMeasure d).withDensity (gaussianDensity n)

lemma gaussianHausdorff_apply (d : ℝ) (s : Set (Rn(n))) (hs : MeasurableSet s) :
    gaussianHausdorff n d s =
      ∫⁻ x in s, gaussianDensity n x ∂(MeasureTheory.Measure.hausdorffMeasure d) := by
  simpa [gaussianHausdorff] using
    (MeasureTheory.withDensity_apply (μ := MeasureTheory.Measure.hausdorffMeasure d)
      (f := gaussianDensity n) hs)

/--
The Gaussian-weighted `(n-1)`-dimensional Hausdorff measure `gaussianHausdorff n (n - 1)`, a
candidate Gaussian perimeter measure on regular boundaries.
-/
def gaussianSurfaceMeasure (n : ℕ) : Measure (Rn(n)) :=
  gaussianHausdorff n (n - 1 : ℝ)

lemma gaussianSurfaceMeasure_apply (s : Set (Rn(n))) (hs : MeasurableSet s) :
    gaussianSurfaceMeasure n s =
      ∫⁻ x in s, gaussianDensity n x ∂(MeasureTheory.Measure.hausdorffMeasure (n - 1 : ℝ)) := by
  simpa [gaussianSurfaceMeasure] using
    (gaussianHausdorff_apply (n := n) (d := (n - 1 : ℝ)) (s := s) hs)

end

end Gaussian
