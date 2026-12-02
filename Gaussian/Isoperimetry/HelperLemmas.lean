import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Gaussian.OU.Generator

/-!
# Gaussian decay and bounded integrals

Decay of `exp(-x²/2)` along filters where `x² → ∞`, and the bound `|∫ f dμ| ≤ M` for bounded `f`
under a probability measure.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical


/-- For any filter where x² → +∞, we have exp(-x²/2) → 0. -/
lemma exp_neg_sq_div_two_tendsto_zero (l : Filter ℝ)
    (hl : Filter.Tendsto (fun x : ℝ => x^2) l Filter.atTop) :
    Filter.Tendsto (fun x => Real.exp (-(x^2) / 2)) l (nhds 0) := by
  have h_neg : Filter.Tendsto (fun x : ℝ => -(x^2)) l Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hl
  have h_div : Filter.Tendsto (fun x : ℝ => -(x^2) / 2) l Filter.atBot :=
    Filter.Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 2) h_neg
  exact Real.tendsto_exp_atBot.comp h_div

/-- For probability measures, |∫ f dμ| ≤ M when |f| ≤ M everywhere. -/
lemma abs_integral_le_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [hμ : IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) : |∫ x, f x ∂μ| ≤ M := by
  calc |∫ x, f x ∂μ|
    ≤ ∫ x, |f x| ∂μ := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ _x, M ∂μ := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
        · exact MeasureTheory.integrable_const M
        · exact Filter.Eventually.of_forall hf
    _ = M := by rw [MeasureTheory.integral_const]; simp [MeasureTheory.probReal_univ]

end Gaussian
