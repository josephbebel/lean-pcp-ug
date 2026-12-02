import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Regularity of Jordan parts

The norm identity `‖(f ↦ ∫ f ds)‖ = s.totalVariation.real univ` for the integration functional of a
signed measure `s` on `C₀` needs the Jordan parts of `s` to be regular. This file shows that the
Jordan parts of `μPlus.toSignedMeasure - μMinus.toSignedMeasure` (the form produced by the signed
Riesz–Markov–Kakutani theorem) are regular when `X` is `σ`-compact and pseudometrizable, for
example `X = (Fin n → ℝ)`. On such spaces every finite measure is regular, so the
`_of_pseudoMetrizable_sigmaCompact` versions drop the regularity assumptions on `μPlus` and
`μMinus`.
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace SignedMeasure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

open scoped ZeroAtInfty

/-- On a `σ`-compact pseudometrizable space, the positive Jordan part of
`s = μPlus.toSignedMeasure - μMinus.toSignedMeasure` is regular. -/
theorem regular_posPart_of_eq_sub_toSignedMeasure
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X]
    (s : MeasureTheory.SignedMeasure X) (μPlus μMinus : Measure X)
    [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus]
    [μPlus.Regular] [μMinus.Regular]
    (hs : s = μPlus.toSignedMeasure - μMinus.toSignedMeasure) :
    s.toJordanDecomposition.posPart.Regular := by
  -- In the `σ`-compact pseudometrizable case, regularity is available by typeclass inference.
  subst hs
  infer_instance

/-- On a `σ`-compact pseudometrizable space, the negative Jordan part of
`s = μPlus.toSignedMeasure - μMinus.toSignedMeasure` is regular. -/
theorem regular_negPart_of_eq_sub_toSignedMeasure
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X]
    (s : MeasureTheory.SignedMeasure X) (μPlus μMinus : Measure X)
    [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus]
    [μPlus.Regular] [μMinus.Regular]
    (hs : s = μPlus.toSignedMeasure - μMinus.toSignedMeasure) :
    s.toJordanDecomposition.negPart.Regular := by
  subst hs
  infer_instance

/-- On a `σ`-compact pseudometrizable space, the positive Jordan part of
`μPlus.toSignedMeasure - μMinus.toSignedMeasure` is regular for any finite `μPlus`, `μMinus`.
This is `regular_posPart_of_eq_sub_toSignedMeasure` without the regularity assumptions on
`μPlus` and `μMinus`, which hold automatically for finite measures on such spaces. -/
theorem regular_posPart_of_eq_sub_toSignedMeasure_of_pseudoMetrizable_sigmaCompact
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X]
    (s : MeasureTheory.SignedMeasure X) (μPlus μMinus : Measure X)
    [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus]
    (hs : s = μPlus.toSignedMeasure - μMinus.toSignedMeasure) :
    s.toJordanDecomposition.posPart.Regular := by
  exact regular_posPart_of_eq_sub_toSignedMeasure (s := s) (μPlus := μPlus) (μMinus := μMinus) hs

/-- The negative-part analogue of
`regular_posPart_of_eq_sub_toSignedMeasure_of_pseudoMetrizable_sigmaCompact`. -/
theorem regular_negPart_of_eq_sub_toSignedMeasure_of_pseudoMetrizable_sigmaCompact
    [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X]
    (s : MeasureTheory.SignedMeasure X) (μPlus μMinus : Measure X)
    [IsFiniteMeasure μPlus] [IsFiniteMeasure μMinus]
    (hs : s = μPlus.toSignedMeasure - μMinus.toSignedMeasure) :
    s.toJordanDecomposition.negPart.Regular := by
  exact regular_negPart_of_eq_sub_toSignedMeasure (s := s) (μPlus := μPlus) (μMinus := μMinus) hs

end SignedMeasure

end

end ForMathlib
