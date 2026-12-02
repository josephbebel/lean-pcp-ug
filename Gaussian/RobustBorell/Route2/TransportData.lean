import Gaussian.RobustBorell.Epigraph.Reduction

/-!
# From a near-optimal function to a near-optimal epigraph set

For a measurable `f : ℝⁿ → (0,1)` with Gaussian mean `μ`, the epigraph set
`E(f) = {x ∈ ℝⁿ⁺¹ | x₀ ≤ Φ⁻¹(f(x₁, …, xₙ))}` is measurable, has Gaussian measure `μ`, and has the
same noise stability as `f`. So if `f` is within `δ` of Borell's bound `J(μ, μ; ρ)`, so is `E(f)`.
This reduces the one-function robust Borell inequality of Mossel–Neeman to the case of sets.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- If the noise stability of `f` is at least `J(μ, μ; ρ) - δ`, so is that of its epigraph set. -/
lemma near_opt_epigraphSet_of_near_opt_function
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    {μ : ℝ}
    (ρ : ℝ)
    (δ : ℝ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    gaussianNoiseStabilitySet (n := n + 1) (epigraphSet (n := n) f) ρ ≥ borellJ μ μ ρ - δ := by
  have h1 :
      gaussianNoiseStability (n + 1) ρ
          (gaussianIndicator (n := n + 1) (epigraphSet (n := n) f)) ≥
        borellJ μ μ ρ - δ := by
    simpa [gaussianNoiseStability_epigraphSet_eq_gaussianNoiseStabilityJ
      (n := n) (f := f) hf_meas hf_strict (ρ := ρ)] using h_near_opt
  simpa [gaussianNoiseStabilitySet, gaussianNoiseStabilitySet'] using h1

/-- The epigraph set of a function `f` with Gaussian mean `μ` has Gaussian measure `μ`. -/
lemma mean_epigraphSet_eq_half
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    {μ : ℝ}
    (h_mean : gaussianMean n f = μ) :
    gaussianMeasure' (n + 1) (epigraphSet (n := n) f) = μ := by
  have hμ :
      gaussianMeasure' (n + 1) (epigraphSet (n := n) f) = gaussianMean n f :=
    gaussianMeasure_epigraphSet_eq_gaussianMean (n := n)
      (f := f) hf_meas hf_strict
  linarith

/-- For a measurable `f` with values in `(0,1)`, Gaussian mean `μ` and noise stability at least
`J(μ, μ; ρ) - δ`, the epigraph set `E(f)` is measurable, has Gaussian measure `μ`, and has noise
stability at least `J(μ, μ; ρ) - δ`. -/
lemma epigraphSet_transport_data
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    {μ : ℝ}
    (h_mean : gaussianMean n f = μ)
    (ρ δ : ℝ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    MeasurableSet (epigraphSet (n := n) f) ∧
      gaussianMeasure' (n + 1) (epigraphSet (n := n) f) = μ ∧
      gaussianNoiseStabilitySet (n := n + 1) (epigraphSet (n := n) f) ρ ≥
        borellJ μ μ ρ - δ := by
  refine ⟨measurableSet_epigraphSet (n := n) (f := f) hf_meas, ?_, ?_⟩
  · exact mean_epigraphSet_eq_half (n := n) (f := f) hf_meas hf_strict h_mean
  · exact near_opt_epigraphSet_of_near_opt_function
      (n := n) (f := f) hf_meas hf_strict (ρ := ρ) (δ := δ) h_near_opt

end OneFunc

end

end Gaussian.RobustBorell
