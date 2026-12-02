import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Gaussian.Perimeter.BV

/-!
# Variation outer measure and induced measure

This file turns the Gaussian variation `gaussianVariation` of a function `f` into a set function
`variationContent` (the variation of `f · 1_s`), then into an outer measure via
`OuterMeasure.ofFunction`, and defines the associated Carathéodory measurable space and induced
measure `variationMeasure`. It also defines `FinitePerimeterSet`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace BV

/-- The variation content of `s`: the Gaussian variation of `f · 1_s` (`s.indicator f`). -/
def variationContent (n : ℕ) (f : Rn(n) → ℝ) (s : Set (Rn(n))) : ENNReal :=
  gaussianVariation n (s.indicator f)

lemma variationContent_empty (f : Rn(n) → ℝ) : variationContent n f ∅ = 0 := by
  classical
  simp [variationContent, gaussianVariation_zero]

/--
Outer measure associated to `variationContent`, i.e. the maximal outer measure bounded by
`variationContent`.
-/
def variationOuter (n : ℕ) (f : Rn(n) → ℝ) : MeasureTheory.OuterMeasure (Rn(n)) :=
  MeasureTheory.OuterMeasure.ofFunction (variationContent n f) (variationContent_empty (n := n) (f := f))

lemma variationOuter_apply (f : Rn(n) → ℝ) (s : Set (Rn(n))) :
    variationOuter n f s =
      ⨅ (t : ℕ → Set (Rn(n))) (_ : s ⊆ ⋃ i, t i), ∑' i, variationContent n f (t i) := by
  rfl

/-- The Carathéodory measurable space associated to `variationOuter`. -/
@[reducible] def variationMeasurableSpace (n : ℕ) (f : Rn(n) → ℝ) : MeasurableSpace (Rn(n)) :=
  (variationOuter n f).caratheodory

/--
The variation measure: the measure induced from the outer measure on its Carathéodory measurable
space.
-/
def variationMeasure (n : ℕ) (f : Rn(n) → ℝ) : @Measure (Rn(n)) (variationMeasurableSpace n f) :=
  @MeasureTheory.OuterMeasure.toMeasure (Rn(n)) (variationMeasurableSpace n f)
    (variationOuter n f) le_rfl

lemma variationMeasure_apply_of_caratheodory (f : Rn(n) → ℝ) {s : Set (Rn(n))}
    (hs : @MeasurableSet _ (variationMeasurableSpace n f) s) :
    variationMeasure n f s = variationOuter n f s := by
  simpa [variationMeasure, variationMeasurableSpace] using
    (@_root_.MeasureTheory.toMeasure_apply (α := Rn(n)) (ms := variationMeasurableSpace n f)
      (m := variationOuter n f) (h := le_rfl) (s := s) hs)

/-- A set has finite Gaussian perimeter if `gaussianPerimeter' n A < ⊤`. -/
def FinitePerimeterSet (n : ℕ) (A : Set (Rn(n))) : Prop :=
  gaussianPerimeter' n A < ⊤

lemma finitePerimeter_of_congr_ae {A B : Set (Rn(n))}
    (hAB : (gaussianIndicator (n := n) A) =ᵐ[gaussianPi n] gaussianIndicator (n := n) B)
    (hA : FinitePerimeterSet n A) :
    FinitePerimeterSet n B := by
  have hper : gaussianPerimeter' n A = gaussianPerimeter' n B :=
    gaussianPerimeter'_congr_ae (n := n) hAB
  simpa [FinitePerimeterSet, hper] using hA

end BV

end

end Gaussian
