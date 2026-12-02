import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Basic.ENNReal.BigOperators
import ForMathlib.MeasureTheory.SignedMeasure.TotalVariationDominated

/-!
# Signed measures from densities

The signed measure `ofMeasureDensity μ g = μ.withDensityᵥ g`, given by `t ↦ ∫ₜ g dμ` (an
`ℝ`-valued vector measure, `MeasureTheory.SignedMeasure`). It is the signed measure against which
integration is `φ ↦ ∫ φ(x) * g(x) dμ`. Its total variation is at most `μ` when `|g| ≤ 1` a.e.
(`totalVariation_ofMeasureDensity_le`).
-/

namespace ForMathlib

open _root_.MeasureTheory

noncomputable section

variable {α : Type*} [MeasurableSpace α]

namespace SignedMeasure

/-- The signed measure `s` given by `s(t) = ∫ₜ g dμ` (as a vector measure). -/
def ofMeasureDensity (μ : Measure α) (g : α → ℝ) : SignedMeasure α :=
  μ.withDensityᵥ g

@[simp] lemma ofMeasureDensity_apply (μ : Measure α) (g : α → ℝ) (hg : Integrable g μ)
    (s : Set α) (hs : MeasurableSet s) :
    ofMeasureDensity (μ := μ) (g := g) s = ∫ x in s, g x ∂μ := by
  simpa [ofMeasureDensity] using (MeasureTheory.withDensityᵥ_apply (μ := μ) (f := g) hg hs)

/-- If `|g| ≤ 1` `μ`-a.e., then the total variation of `μ.withDensityᵥ g` is bounded by `μ`. -/
theorem totalVariation_ofMeasureDensity_le (μ : Measure α) [IsFiniteMeasure μ] {g : α → ℝ}
    (hg : Integrable g μ) (habs : ∀ᵐ x ∂μ, |g x| ≤ (1 : ℝ)) :
    (ofMeasureDensity (μ := μ) (g := g)).totalVariation ≤ μ := by
  classical
  -- Use the general domination lemma with the pointwise bound `|∫_t g| ≤ μ t`.
  refine ForMathlib.SignedMeasure.totalVariation_le_of_forall_abs_le
    (s := ofMeasureDensity (μ := μ) (g := g)) (μ := μ) ?_
  intro t ht
  -- Expand `s t` and bound by `μ t`.
  have hs_apply : (ofMeasureDensity (μ := μ) (g := g)) t = ∫ x in t, g x ∂μ := by
    simpa [ofMeasureDensity] using (MeasureTheory.withDensityᵥ_apply (μ := μ) (f := g) hg ht)
  -- `|∫ g| ≤ ∫ |g| ≤ ∫ 1 = μ t`.
  have h1 : |∫ x in t, g x ∂μ| ≤ ∫ x in t, |g x| ∂μ := by
    simpa using (MeasureTheory.abs_integral_le_integral_abs (μ := μ.restrict t) (f := fun x => g x))
  have hle : ∀ᵐ x ∂μ.restrict t, |g x| ≤ (1 : ℝ) := by
    -- Restrict the a.e. bound.
    simpa using (MeasureTheory.ae_restrict_of_ae (μ := μ) (s := t) habs)
  have h2 : ∫ x in t, |g x| ∂μ ≤ (μ t).toReal := by
    have hnonneg : (0 : α → ℝ) ≤ᵐ[μ.restrict t] fun x => |g x| := by
      filter_upwards with x
      exact abs_nonneg (g x)
    have hle' : (fun x => |g x|) ≤ᵐ[μ.restrict t] fun _ => (1 : ℝ) := by
      exact hle
    have : ∫ x, |g x| ∂(μ.restrict t) ≤ ∫ x, (1 : ℝ) ∂(μ.restrict t) :=
      integral_mono_of_nonneg hnonneg (integrable_const (1 : ℝ)) hle'
    -- `∫ 1 d(μ.restrict t) = (μ t).toReal`.
    simpa [MeasureTheory.integral_const, MeasureTheory.Measure.real, Measure.restrict_apply, ht,
      smul_eq_mul, mul_one] using this
  have habs_real : |(ofMeasureDensity (μ := μ) (g := g)) t| ≤ (μ t).toReal := by
    simpa [hs_apply] using (le_trans h1 h2)
  have hμt : μ t ≠ ⊤ := by
    simp only [ne_eq, measure_ne_top, not_false_eq_true]
  have : ENNReal.ofReal |(ofMeasureDensity (μ := μ) (g := g)) t| ≤ ENNReal.ofReal (μ t).toReal :=
    ENNReal.ofReal_le_ofReal habs_real
  simpa [ENNReal.ofReal_toReal hμt] using this

end SignedMeasure

end

end ForMathlib
