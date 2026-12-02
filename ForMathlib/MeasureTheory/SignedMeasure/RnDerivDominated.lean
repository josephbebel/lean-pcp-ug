import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

import ForMathlib.MeasureTheory.BoundedDensityIntegrable
import ForMathlib.MeasureTheory.SignedMeasure.Bounds

/-!
# Bounding Radon–Nikodym derivatives by domination of the total variation

If a signed measure `s` has total variation dominated by a finite measure `μ`, then the
Radon–Nikodym derivative `s.rnDeriv μ` is `μ`-a.e. bounded by `1` in absolute value
(`ae_abs_rnDeriv_le_one_of_totalVariation_le`). This turns setwise domination into a pointwise
density bound, as used in polar-decomposition arguments for functions of bounded variation.
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

namespace SignedMeasure

variable {α : Type*} [MeasurableSpace α]

/-- If `s.totalVariation ≤ μ` for a finite measure `μ`, then `|s.rnDeriv μ| ≤ 1` `μ`-a.e. -/
theorem ae_abs_rnDeriv_le_one_of_totalVariation_le
    (s : MeasureTheory.SignedMeasure α) (μ : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure μ]
    (hdom : s.totalVariation ≤ μ) :
    (∀ᵐ x ∂μ, |s.rnDeriv μ x| ≤ (1 : ℝ)) := by
  classical
  have htv_ac : MeasureTheory.Measure.AbsolutelyContinuous s.totalVariation μ :=
    MeasureTheory.Measure.absolutelyContinuous_of_le hdom
  have hs_ac : MeasureTheory.VectorMeasure.AbsolutelyContinuous s μ.toENNRealVectorMeasure := by
    -- Use the characterization `s ≪ᵥ μ.toENNRealVectorMeasure ↔ s.totalVariation ≪ μ`.
    -- (Here `μ.toENNRealVectorMeasure.ennrealToMeasure = μ`.)
    have :
        MeasureTheory.Measure.AbsolutelyContinuous s.totalVariation
          μ.toENNRealVectorMeasure.ennrealToMeasure := by
      simpa using htv_ac
    exact
      (MeasureTheory.SignedMeasure.absolutelyContinuous_ennreal_iff s μ.toENNRealVectorMeasure).2 this

  have hwithDensity : μ.withDensityᵥ (s.rnDeriv μ) = s := by
    -- Since `μ` is finite, it is σ-finite, hence Lebesgue decomposition exists.
    have : MeasureTheory.SigmaFinite μ := by infer_instance
    simpa using (MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq (s := s) (μ := μ) hs_ac)

  have hsetIntegral :
      ∀ t : Set α, MeasurableSet t → s t = ∫ x in t, s.rnDeriv μ x ∂μ := by
    intro t ht
    have := congrArg (fun s' : MeasureTheory.SignedMeasure α => s' t) hwithDensity
    -- Expand `withDensityᵥ` on sets.
    have hwd :
        (μ.withDensityᵥ (s.rnDeriv μ)) t = ∫ x in t, s.rnDeriv μ x ∂μ := by
      simpa using (MeasureTheory.withDensityᵥ_apply
        (μ := μ) (f := s.rnDeriv μ) (E := ℝ)
        (MeasureTheory.SignedMeasure.integrable_rnDeriv s μ) ht)
    simpa [hwd] using this.symm

  have habs_apply : ∀ t : Set α, MeasurableSet t → ENNReal.ofReal |s t| ≤ μ t := by
    intro t ht
    have habs_le_tv :
        ENNReal.ofReal |s t| ≤ s.totalVariation t := by
      simpa using (ForMathlib.SignedMeasure.ofReal_abs_apply_le_totalVariation (s := s) ht)
    exact habs_le_tv.trans (by simpa using (hdom t))

  -- First show `s.rnDeriv μ ≤ 1` a.e. using `∫_t rnDeriv ≤ μ t`.
  have hle :
      (∀ᵐ x ∂μ, s.rnDeriv μ x ≤ (1 : ℝ)) := by
    refine MeasureTheory.ae_le_one_of_forall_setIntegral_le_measure
      (μ := μ) (g := fun x => s.rnDeriv μ x) (hg := MeasureTheory.SignedMeasure.integrable_rnDeriv s μ) ?_
    intro t ht
    have hAbsENN : ENNReal.ofReal |∫ x in t, s.rnDeriv μ x ∂μ| ≤ μ t := by
      have hEq : ∫ x in t, s.rnDeriv μ x ∂μ = s t := by
        simp [hsetIntegral t ht]
      simpa [hEq] using habs_apply t ht
    have hμt : μ t ≠ ⊤ := by
      simp only [ne_eq, MeasureTheory.measure_ne_top, not_false_eq_true]
    have hAbs : |∫ x in t, s.rnDeriv μ x ∂μ| ≤ (μ t).toReal := by
      exact (ENNReal.ofReal_le_iff_le_toReal hμt).1 hAbsENN
    exact le_trans (le_abs_self _) hAbs

  -- Similarly, `-s.rnDeriv μ ≤ 1` a.e.
  have hge :
      (∀ᵐ x ∂μ, -s.rnDeriv μ x ≤ (1 : ℝ)) := by
    refine MeasureTheory.ae_le_one_of_forall_setIntegral_le_measure
      (μ := μ) (g := fun x => -s.rnDeriv μ x)
      (hg := (MeasureTheory.SignedMeasure.integrable_rnDeriv s μ).neg) ?_
    intro t ht
    have hAbsENN : ENNReal.ofReal |∫ x in t, s.rnDeriv μ x ∂μ| ≤ μ t := by
      have hEq : ∫ x in t, s.rnDeriv μ x ∂μ = s t := by
        simp [hsetIntegral t ht]
      simpa [hEq] using habs_apply t ht
    have hμt : μ t ≠ ⊤ := by
      simp only [ne_eq, MeasureTheory.measure_ne_top, not_false_eq_true]
    have hAbs : |∫ x in t, s.rnDeriv μ x ∂μ| ≤ (μ t).toReal := by
      exact (ENNReal.ofReal_le_iff_le_toReal hμt).1 hAbsENN
    have hAbsNeg : |∫ x in t, -s.rnDeriv μ x ∂μ| ≤ (μ t).toReal := by
      simpa [MeasureTheory.integral_neg, abs_neg] using hAbs
    exact le_trans (le_abs_self _) hAbsNeg

  -- Combine the one-sided bounds into an absolute value bound.
  filter_upwards [hle, hge] with x hxle hxge
  have hxge' : -(1 : ℝ) ≤ s.rnDeriv μ x := by linarith
  have hxle' : s.rnDeriv μ x ≤ (1 : ℝ) := hxle
  exact abs_le.2 ⟨hxge', hxle'⟩

end SignedMeasure

end

end ForMathlib
