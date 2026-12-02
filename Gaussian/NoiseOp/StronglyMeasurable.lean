import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Gaussian.NoiseOp.Basic

/-!
# Measurability of the noise operator

For measurable `f`, `U_ρ f` is strongly measurable, hence a.e. strongly measurable for every
measure.
-/

namespace Gaussian
/-- For measurable `f`, the Gaussian noise operator `U_ρ f` is strongly measurable.

The integrand `(x, z) ↦ f (ρx + √(1-ρ²) z)` is `f` composed with a continuous map, hence
strongly measurable, and `StronglyMeasurable.integral_prod_right'` makes the integral over `z`
strongly measurable in `x`. -/
lemma stronglyMeasurable_gaussianNoiseOp (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) : MeasureTheory.StronglyMeasurable (gaussianNoiseOp n ρ f) := by
  unfold gaussianNoiseOp
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  -- The map `T : (x, z) ↦ ρx + √(1-ρ²) z` is continuous.
  let T : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun xz i => ρ * xz.1 i + Real.sqrt (1 - ρ^2) * xz.2 i
  have hT_cont : Continuous T := by
    apply continuous_pi
    intro i
    exact ((continuous_const.mul (continuous_apply i |>.comp continuous_fst)).add
           (continuous_const.mul (continuous_apply i |>.comp continuous_snd)))
  have hfT : MeasureTheory.StronglyMeasurable (f ∘ T) := hf.stronglyMeasurable.comp_measurable hT_cont.measurable
  exact hfT.integral_prod_right' (ν := γn)

/-- For measurable `f`, `U_ρ f` is a.e. strongly measurable with respect to every measure. -/
lemma aestronglyMeasurable_gaussianNoiseOp (n : ℕ) (ρ : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : Measurable f) (μ : MeasureTheory.Measure (Fin n → ℝ)) :
    MeasureTheory.AEStronglyMeasurable (gaussianNoiseOp n ρ f) μ :=
  (stronglyMeasurable_gaussianNoiseOp n ρ f hf).aestronglyMeasurable
end Gaussian
