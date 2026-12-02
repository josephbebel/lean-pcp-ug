import Gaussian.RobustBorell.ChangeRhoDeficit
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Main
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Wrappers
import Gaussian.RobustBorell.PaperMoment.Witness.PowerBounds

/-!
# Robust Borell for sets: explicit change-ρ + paper time-reversal bound

This module packages the `borell.tex` correlation-reduction step (`prop:change-rho`) together with
the paper-sharp robust set theorem (explicit time-reversal form, absolute constant `8`).

It is a paper-faithful interface: it does not introduce a post-hoc constant `C` chosen after the
time-reversal witness is produced.
-/

namespace Gaussian

open RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

theorem robust_gaussian_stability_set_paperSharp_change_rho_explicit_timeRev
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = (1 / 2 : ℝ))
    (ε : ℝ) (hε : 0 < ε) (hε_lt_piDiv2 : ε < π / 2)
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1/2) (1/2) ρ - δ)
    (η : ℝ) (hη : 0 < η) :
    ∃ θ : ℝ,
      (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
      ∃ (a : Fin n → ℝ) (b εTR : ℝ),
        gaussianMeasure' n ({x | ∑ i : Fin n, a i * x i ≥ b}) = (1 / 2 : ℝ) ∧
        gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
          8 * max εTR
            ((Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR) := by
  have hρ_lt_one : ρ < 1 := hρ.2
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ
  have h_deficit :
      borellJ (1/2) (1/2) ρ - gaussianNoiseStabilitySet (n := n) A ρ ≤ δ := by
    linarith [h_near_opt]

  obtain ⟨k, θ, hθ_def, hθ_interval, h_deficit_θ⟩ :=
    Borell.change_rho_deficit_bound_explicit (n := n)
      (A := A) (hA := hA) (hμ := by simpa [gaussianMeasure] using hμ)
      (ε := ε) (hε := hε) (hε_piDiv2 := le_of_lt hε_lt_piDiv2)
      (ρ := ρ) (hρ0 := hρ0) (hρ := hρ_lt_one)
      (δ := δ) (hδ := hδ_nonneg) (h_deficit := h_deficit)

  have hθ_mem : θ ∈ Set.Icc (Real.sin (ε / 2)) (Real.sin ε) := hθ_interval
  have hθ_pos : 0 < θ :=
    BorellTexUniform.WitnessPower.theta_pos_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ_mem
  have hθ_lt_one : θ < 1 :=
    BorellTexUniform.WitnessPower.theta_lt_one_of_mem_thetaWindow
      (ε := ε) (θ := θ) hε hε_lt_piDiv2 hθ_mem

  have h_near_opt_θ :
      gaussianNoiseStabilitySet (n := n) A θ ≥ borellJ (1/2) (1/2) θ -
        (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) := by
    -- Rewrite the deficit inequality.
    have : borellJ (1/2) (1/2) θ - gaussianNoiseStabilitySet (n := n) A θ ≤
        (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) := by
      simpa using h_deficit_θ
    linarith

  have hδθ_pos : 0 < (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ) := by
    have hsqrt_pos : 0 < Real.sqrt (2 * (1 - ρ)) := by
      have : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
      exact Real.sqrt_pos.2 this
    have hfactor_pos : 0 < (π / 2) / Real.sqrt (2 * (1 - ρ)) + 1 := by
      have : 0 < (π / 2) / Real.sqrt (2 * (1 - ρ)) := div_pos (by positivity) hsqrt_pos
      linarith
    exact mul_pos hfactor_pos hδ

  rcases robust_gaussian_stability_set_paperSharp_of_eta_timeRev (n := n)
      (A := A) (hA := hA) (hμ := hμ)
      (ρ := θ) (hρ := ⟨hθ_pos, hθ_lt_one⟩)
      (δ := (((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ)) (hδ := hδθ_pos)
      (h_near_opt := h_near_opt_θ) (η := η) hη with
    ⟨a, b, εTR, hμB, hbound⟩

  refine ⟨θ, hθ_interval, a, b, εTR, hμB, ?_⟩
  -- Rewrite `-log θ` as the base time.
  simpa [section6_paperBaseTime] using hbound

end

end Gaussian
