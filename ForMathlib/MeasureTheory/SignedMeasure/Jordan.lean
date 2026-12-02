import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import ForMathlib.MeasureTheory.SignedMeasure.C0Norm

/-!
# Jordan decomposition for explicit mutually singular measures

If `μPlus ⟂ₘ μMinus`, then the signed measure `μPlus.toSignedMeasure - μMinus.toSignedMeasure`
has Jordan decomposition with positive part `μPlus` and negative part `μMinus`.

As a consequence, the `C₀` functional `SignedMeasure.c0SignedIntegralCLM` for that signed measure
is exactly `(f ↦ ∫ f dμPlus) - (f ↦ ∫ f dμMinus)`, and its total variation is `μPlus + μMinus`.
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace SignedMeasure

variable {X : Type*} [MeasurableSpace X]

open scoped ZeroAtInfty

/-- If `μPlus ⟂ₘ μMinus` are finite measures, the Jordan decomposition of
`μPlus.toSignedMeasure - μMinus.toSignedMeasure` has positive part `μPlus` and negative part
`μMinus`. -/
theorem toJordanDecomposition_eq_of_mutuallySingular
    (μPlus μMinus : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μPlus]
    [MeasureTheory.IsFiniteMeasure μMinus]
    (hms : MeasureTheory.Measure.MutuallySingular μPlus μMinus) :
    let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
    s.toJordanDecomposition =
      { posPart := μPlus
        negPart := μMinus
        posPart_finite := inferInstance
        negPart_finite := inferInstance
        mutuallySingular := hms } := by
  classical
  -- Build the explicit Jordan decomposition `j`.
  let j : MeasureTheory.JordanDecomposition X :=
    { posPart := μPlus
      negPart := μMinus
      posPart_finite := inferInstance
      negPart_finite := inferInstance
      mutuallySingular := hms }
  let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
  have hs : s = j.toSignedMeasure := by
    rfl
  simpa [s, j] using (MeasureTheory.SignedMeasure.toJordanDecomposition_eq (s := s) (j := j) hs)

/-- If `μPlus ⟂ₘ μMinus`, the positive Jordan part of
`μPlus.toSignedMeasure - μMinus.toSignedMeasure` is `μPlus`. -/
theorem toJordanDecomposition_posPart_eq_of_mutuallySingular
    (μPlus μMinus : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μPlus]
    [MeasureTheory.IsFiniteMeasure μMinus]
    (hms : MeasureTheory.Measure.MutuallySingular μPlus μMinus) :
    let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
    s.toJordanDecomposition.posPart = μPlus := by
  classical
  have h :=
    toJordanDecomposition_eq_of_mutuallySingular (X := X) (μPlus := μPlus) (μMinus := μMinus) hms
  simpa using congrArg MeasureTheory.JordanDecomposition.posPart h

/-- If `μPlus ⟂ₘ μMinus`, the negative Jordan part of
`μPlus.toSignedMeasure - μMinus.toSignedMeasure` is `μMinus`. -/
theorem toJordanDecomposition_negPart_eq_of_mutuallySingular
    (μPlus μMinus : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μPlus]
    [MeasureTheory.IsFiniteMeasure μMinus]
    (hms : MeasureTheory.Measure.MutuallySingular μPlus μMinus) :
    let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
    s.toJordanDecomposition.negPart = μMinus := by
  classical
  have h :=
    toJordanDecomposition_eq_of_mutuallySingular (X := X) (μPlus := μPlus) (μMinus := μMinus) hms
  simpa using congrArg MeasureTheory.JordanDecomposition.negPart h

/-- If `μPlus ⟂ₘ μMinus`, then the associated `C₀` signed-integral functional is exactly
`f ↦ ∫ f dμPlus - ∫ f dμMinus`. -/
theorem c0SignedIntegralCLM_apply_eq_sub_of_mutuallySingular
    [TopologicalSpace X] [T2Space X] [BorelSpace X] [LocallyCompactSpace X]
    (μPlus μMinus : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μPlus]
    [MeasureTheory.IsFiniteMeasure μMinus]
    (hms : MeasureTheory.Measure.MutuallySingular μPlus μMinus)
    (f : C₀(X, ℝ)) :
    let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
    SignedMeasure.c0SignedIntegralCLM (X := X) s f =
      (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus) := by
  classical
  let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
  have hpos :
      s.toJordanDecomposition.posPart = μPlus := by
    simpa [s] using
      toJordanDecomposition_posPart_eq_of_mutuallySingular (X := X) (μPlus := μPlus) (μMinus := μMinus) hms
  have hneg :
      s.toJordanDecomposition.negPart = μMinus := by
    simpa [s] using
      toJordanDecomposition_negPart_eq_of_mutuallySingular (X := X) (μPlus := μPlus) (μMinus := μMinus) hms
  -- Unfold via the Jordan parts.
  simp [ForMathlib.SignedMeasure.c0SignedIntegralCLM_apply, s, hpos, hneg]

/-- If `μPlus ⟂ₘ μMinus`, then the total-variation measure of
`μPlus.toSignedMeasure - μMinus.toSignedMeasure` is exactly `μPlus + μMinus`. -/
theorem totalVariation_eq_add_of_mutuallySingular
    (μPlus μMinus : MeasureTheory.Measure X) [MeasureTheory.IsFiniteMeasure μPlus]
    [MeasureTheory.IsFiniteMeasure μMinus]
    (hms : MeasureTheory.Measure.MutuallySingular μPlus μMinus) :
    let s : MeasureTheory.SignedMeasure X := μPlus.toSignedMeasure - μMinus.toSignedMeasure
    s.totalVariation = μPlus + μMinus := by
  classical
  intro s
  -- Identify the Jordan parts, then unfold `totalVariation`.
  have hpos :
      s.toJordanDecomposition.posPart = μPlus := by
    simpa [s] using
      toJordanDecomposition_posPart_eq_of_mutuallySingular (X := X) (μPlus := μPlus) (μMinus := μMinus) hms
  have hneg :
      s.toJordanDecomposition.negPart = μMinus := by
    simpa [s] using
      toJordanDecomposition_negPart_eq_of_mutuallySingular (X := X) (μPlus := μPlus) (μMinus := μMinus) hms
  simp [MeasureTheory.SignedMeasure.totalVariation, hpos, hneg]

end SignedMeasure

end

end ForMathlib
