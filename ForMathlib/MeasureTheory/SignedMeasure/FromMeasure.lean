import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import ForMathlib.MeasureTheory.SignedMeasure.C0Norm
import ForMathlib.MeasureTheory.SignedMeasure.Jordan
import ForMathlib.MeasureTheory.SignedRMK.Basic

/-!
# Converting a (finite) measure to a signed measure and its `C₀` functional

* For a finite measure `μ`, the signed measure `μ.toSignedMeasure` has Jordan decomposition with
  positive part `μ` and negative part `0`;
* consequently, `SignedMeasure.c0SignedIntegralCLM μ.toSignedMeasure` is the usual
  `C₀` integral functional `SignedRMK.c0IntegralCLM μ`.

These lemmas relate the "difference of two measures" output of the signed Riesz–Markov–Kakutani
theorem to the `c0SignedIntegralCLM` API for signed measures.
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace SignedMeasure

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

open scoped ZeroAtInfty

/-- For a finite measure `μ`, the Jordan decomposition of `μ.toSignedMeasure` has positive part
`μ` and negative part `0`. -/
theorem toJordanDecomposition_eq_of_toSignedMeasure
    (μ : Measure X) [IsFiniteMeasure μ] :
    (μ.toSignedMeasure).toJordanDecomposition =
      { posPart := μ
        negPart := (0 : Measure X)
        posPart_finite := inferInstance
        negPart_finite := inferInstance
        mutuallySingular := (Measure.MutuallySingular.zero_right : μ ⟂ₘ (0 : Measure X)) } := by
  classical
  -- Use the explicit Jordan-decomposition formula for `μ.toSignedMeasure - ν.toSignedMeasure`,
  -- specialized to `ν = 0`, and then simplify the resulting structure.
  have h :
      (μ.toSignedMeasure).toJordanDecomposition =
        μ.jordanDecompositionOfToSignedMeasureSub (0 : Measure X) := by
    simpa using
      (Measure.toJordanDecomposition_toSignedMeasure_sub (X := X) (μ := μ) (ν := (0 : Measure X)))
  refine h.trans ?_
  -- Reduce `jordanDecompositionOfToSignedMeasureSub μ 0` to the explicit record.
  ext s hs
  · simp [Measure.jordanDecompositionOfToSignedMeasureSub]
  · simp [Measure.jordanDecompositionOfToSignedMeasureSub]

/-- For a finite measure `μ`, the `C₀` functional of `μ.toSignedMeasure` is `f ↦ ∫ f dμ`. -/
theorem c0SignedIntegralCLM_apply_toSignedMeasure
    (μ : Measure X) [IsFiniteMeasure μ] (f : C₀(X, ℝ)) :
    SignedMeasure.c0SignedIntegralCLM (X := X) μ.toSignedMeasure f = ∫ x, f x ∂μ := by
  classical
  -- Expand `c0SignedIntegralCLM` via the Jordan decomposition computed above.
  have hpos :
      (μ.toSignedMeasure).toJordanDecomposition.posPart = μ := by
    simpa using congrArg MeasureTheory.JordanDecomposition.posPart
      (toJordanDecomposition_eq_of_toSignedMeasure (X := X) μ)
  have hneg :
      (μ.toSignedMeasure).toJordanDecomposition.negPart = (0 : Measure X) := by
    simpa using congrArg MeasureTheory.JordanDecomposition.negPart
      (toJordanDecomposition_eq_of_toSignedMeasure (X := X) μ)
  simp [SignedMeasure.c0SignedIntegralCLM_apply, hpos, hneg]

/-- For a finite measure `μ`, `c0SignedIntegralCLM μ.toSignedMeasure` equals the `C₀` integral
functional `SignedRMK.c0IntegralCLM μ`. -/
theorem c0SignedIntegralCLM_toSignedMeasure_eq_c0IntegralCLM
    (μ : Measure X) [IsFiniteMeasure μ] :
    SignedMeasure.c0SignedIntegralCLM (X := X) μ.toSignedMeasure =
      SignedRMK.c0IntegralCLM (X := X) μ := by
  ext f
  rw [c0SignedIntegralCLM_apply_toSignedMeasure (X := X) (μ := μ) (f := f)]
  simp [SignedRMK.c0IntegralCLM_apply]

end SignedMeasure

end

end ForMathlib
