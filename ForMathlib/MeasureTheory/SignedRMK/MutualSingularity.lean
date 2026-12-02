import ForMathlib.MeasureTheory.SignedRMK.Basic
import ForMathlib.MeasureTheory.SignedMeasure.C0Norm
import ForMathlib.MeasureTheory.SignedRMK.Bridge
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Mutually singular representing measures in the signed Riesz–Markov–Kakutani theorem

On a σ-compact, pseudometrizable, locally compact Hausdorff space, every bounded linear functional
`Λ : C₀(X,ℝ) →L[ℝ] ℝ` is `f ↦ ∫ f dμPlus - ∫ f dμMinus` for finite regular measures `μPlus`,
`μMinus` that are mutually singular (`exists_measure_sub_measure_of_clm_mutuallySingular`). Then
the signed measure `μPlus.toSignedMeasure - μMinus.toSignedMeasure` has Jordan decomposition with
positive and negative parts exactly `μPlus` and `μMinus`, as needed for functions of bounded
variation (BV) on Gaussian space.

The proof starts from the signed Riesz–Markov–Kakutani representation
(`exists_measure_sub_measure_of_clm`), identifies `Λ` with the canonical signed-integral
functional (`clm_eq_c0SignedIntegralCLM_of_repr`), and takes the Jordan parts of the resulting
signed measure. Under the σ-compactness and pseudometrizability assumptions those parts are
regular.
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace SignedRMK

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [SigmaCompactSpace X]

open scoped ZeroAtInfty CompactlySupported

/-- If a functional is identified with the canonical signed-integral functional for some signed
measure `s`, then it admits a representing difference of **mutually singular** measures, namely the
Jordan parts of `s`. -/
theorem exists_measure_sub_measure_of_clm_of_eq_c0SignedIntegralCLM
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) (s : MeasureTheory.SignedMeasure X)
    [s.toJordanDecomposition.posPart.Regular]
    [s.toJordanDecomposition.negPart.Regular]
    (hΛ : Λ = ForMathlib.SignedMeasure.c0SignedIntegralCLM (X := X) s) :
    ∃ (μPlus μMinus : Measure X),
      IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
      Measure.Regular μPlus ∧ Measure.Regular μMinus ∧
      μPlus ⟂ₘ μMinus ∧
      (∀ f : C₀(X, ℝ), Λ f = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) := by
  classical
  refine ⟨s.toJordanDecomposition.posPart, s.toJordanDecomposition.negPart, inferInstance,
    inferInstance, ?_, ?_, s.toJordanDecomposition.mutuallySingular, ?_⟩
  · infer_instance
  · infer_instance
  · intro f
    -- Expand the definition of `c0SignedIntegralCLM`.
    simp [hΛ, ForMathlib.SignedMeasure.c0SignedIntegralCLM_apply]

/-- Signed Riesz–Markov–Kakutani with mutually singular parts: every bounded linear functional on
`C₀(X,ℝ)` is `f ↦ ∫ f dμPlus - ∫ f dμMinus` for finite, regular, mutually singular measures
`μPlus` and `μMinus`. -/
theorem exists_measure_sub_measure_of_clm_mutuallySingular
    (Λ : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ (μPlus μMinus : Measure X),
      IsFiniteMeasure μPlus ∧ IsFiniteMeasure μMinus ∧
      Measure.Regular μPlus ∧ Measure.Regular μMinus ∧
      μPlus ⟂ₘ μMinus ∧
      (∀ f : C₀(X, ℝ), Λ f = (∫ x, f x ∂μPlus) - (∫ x, f x ∂μMinus)) := by
  classical
  -- Start from an arbitrary decomposition produced by signed RMK.
  rcases SignedRMK.exists_measure_sub_measure_of_clm (X := X) (Λ := Λ) with
    ⟨μPlus0, μMinus0, hμPlus0_fin, hμMinus0_fin, hμPlus0_reg, hμMinus0_reg, hrepr0⟩
  letI : IsFiniteMeasure μPlus0 := hμPlus0_fin
  letI : IsFiniteMeasure μMinus0 := hμMinus0_fin
  -- Form the associated signed measure.
  let s : MeasureTheory.SignedMeasure X := μPlus0.toSignedMeasure - μMinus0.toSignedMeasure
  -- Identify `Λ` with the canonical `C₀` functional of `s`.
  have hΛs :
      Λ = ForMathlib.SignedMeasure.c0SignedIntegralCLM (X := X) s := by
    simpa [s] using
      (SignedRMK.clm_eq_c0SignedIntegralCLM_of_repr (X := X) (Λ := Λ)
        (μPlus := μPlus0) (μMinus := μMinus0) hrepr0)
  -- The Jordan parts of `s` are mutually singular.
  -- On a `σ`-compact pseudometrizable space, every locally finite measure is regular.
  haveI : Measure.Regular s.toJordanDecomposition.posPart := by infer_instance
  haveI : Measure.Regular s.toJordanDecomposition.negPart := by infer_instance
  exact
    SignedRMK.exists_measure_sub_measure_of_clm_of_eq_c0SignedIntegralCLM (X := X)
      (Λ := Λ) (s := s) (by simpa [hΛs] using rfl)

end SignedRMK

end

end ForMathlib
