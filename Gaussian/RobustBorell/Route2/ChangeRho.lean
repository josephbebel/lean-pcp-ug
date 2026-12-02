import Gaussian.RobustBorell.ChangeRhoDeficit
import Gaussian.RobustBorell.Route2.ToEpigraph.Basic

/-!
# Epigraph argument: correlation reduction with explicit `ρ₀`

This file combines the correlation reduction with explicit `ρ₀(ε) := cos(ε/2)`
(Proposition 6.8 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*) with the
passage from a function `f` to its epigraph set `E(f)`: from near-optimality of `f` for Borell's
noise stability at correlation `ρ`, we obtain near-optimality of `E(f)` at a smaller correlation
`θ ∈ [sin(ε/2), sin ε]`.

This is a step of the proof of Theorem 1.5 of the paper.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace OneFunc

variable {n : ℕ}

/--
Correlation reduction for the epigraph set `E(f)` with explicit `ρ₀(ε) := cos(ε/2)`.

Let `f` be measurable with values in `(0, 1)` and Gaussian mean `1/2`, let `ε ∈ (0, π/2]` and
`cos(ε/2) < ρ < 1`, and suppose the noise stability of `f` at `ρ` is within `δ ≥ 0` of
`borellJ (1/2) (1/2) ρ`. Then there is `θ ∈ [sin(ε/2), sin ε]` at which the noise stability of
`E(f)` is within `((π/2)/√(2(1-ρ)) + 1)·δ` of `borellJ (1/2) (1/2) θ`. (The proof takes
`θ = cos(k·arccos ρ)` for some `k : ℕ`.)
-/
theorem near_opt_epigraphSet_change_rho_explicit
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_strict : ∀ x, 0 < f x ∧ f x < 1)
    (h_mean : gaussianMean n f = 1/2)
    (ε : ℝ) (hε : 0 < ε) (hε_piDiv2 : ε ≤ π / 2)
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : ρ < 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ θ : ℝ,
      (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
      gaussianNoiseStabilitySet (n := n + 1) (epigraphSet (n := n) f) θ ≥
        borellJ (1/2) (1/2) θ -
          (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) := by
  -- Near-optimality of `f` at `ρ` is near-optimality of its epigraph set at `ρ`.
  obtain ⟨hE_meas, hμE', hnearE⟩ :=
    epigraphSet_transport_data (n := n) (f := f) hf_meas hf_strict h_mean ρ δ h_near_opt
  have hμE : gaussianMeasure (n := n + 1) (epigraphSet (n := n) f) = (1 / 2 : ℝ) := by
    simpa [gaussianMeasure, gaussianMeasure'] using hμE'
  have hdefE : borellJ (1/2) (1/2) ρ - gaussianNoiseStabilitySet (n := n + 1) (epigraphSet (n := n) f) ρ ≤ δ := by
    linarith

  -- Correlation reduction for sets (Proposition 6.8).
  rcases Borell.change_rho_deficit_bound_explicit (n := n + 1)
      (A := epigraphSet (n := n) f) (hA := hE_meas) (hμ := hμE)
      (ε := ε) (hε := hε) (hε_piDiv2 := hε_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ) (δ := δ) (hδ := hδ) (h_deficit := hdefE) with
    ⟨_k, θ, _hθ, hθ_interval, hdefθ⟩

  refine ⟨θ, hθ_interval, ?_⟩
  linarith

end OneFunc

end

end Gaussian.RobustBorell
