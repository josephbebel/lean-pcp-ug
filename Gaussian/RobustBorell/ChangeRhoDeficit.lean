import Gaussian.Borell.Crossing
import Gaussian.RobustBorell.ChangeRhoChoice

/-!
# Change of correlation for sets of measure `1/2`, with explicit `ρ₀`

The change-of-correlation proposition of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*, in the form used for the one-function robust Borell theorem. For a set `A` of
Gaussian measure `1/2`, write `deficit(ρ) = J(1/2, 1/2; ρ) - S_ρ(A)` for the gap between the
Borell bound and the noise stability of `A`. The subadditivity of the deficit along a path of
correlations is `Gaussian.stability_subadditivity`; this file takes `ρ₀(ε) = cos(ε/2)`, chooses
`k` with `k * arccos ρ ∈ [π/2 - ε, π/2 - ε/2]`, and deduces that `θ = cos(k * arccos ρ)` lies in
`[sin(ε/2), sin ε]` and `deficit(θ) ≤ ((π/2) / √(2(1 - ρ)) + 1) · deficit(ρ)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

namespace Borell

variable {n : ℕ}

/--
Change of correlation for a measurable set `A` of Gaussian measure `1/2`.

Assume `0 < ε ≤ π/2`, `cos(ε/2) < ρ < 1`, and `J(1/2, 1/2; ρ) - S_ρ(A) ≤ δ` with `δ ≥ 0`. Then
there exist `k : ℕ` and `θ = cos(k * arccos ρ)` with `sin(ε/2) ≤ θ ≤ sin ε` and

`J(1/2, 1/2; θ) - S_θ(A) ≤ ((π/2) / √(2(1 - ρ)) + 1) * δ`.
-/
theorem change_rho_deficit_bound_explicit
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure A = (1 / 2 : ℝ))
    (ε : ℝ) (hε : 0 < ε) (hε_piDiv2 : ε ≤ π / 2)
    (ρ : ℝ) (hρ0 : Real.cos (ε / 2) < ρ) (hρ : ρ < 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h_deficit : borellJ (1/2) (1/2) ρ - gaussianNoiseStabilitySet A ρ ≤ δ) :
    ∃ (k : ℕ) (θ : ℝ),
      θ = Real.cos ((k : ℝ) * Real.arccos ρ) ∧
      (Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε) ∧
      borellJ (1/2) (1/2) θ - gaussianNoiseStabilitySet A θ ≤
        ((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ := by
  rcases exists_change_rho_window_explicit (ε := ε) (ρ := ρ)
      (hε := hε) (hε_piDiv2 := hε_piDiv2) (hρ0 := hρ0) (hρ := hρ) with
    ⟨k, hk1, hk2, hk_bound⟩
  let θ : ℝ := Real.cos ((k : ℝ) * Real.arccos ρ)
  have hθ_interval : Real.sin (ε / 2) ≤ θ ∧ θ ≤ Real.sin ε := by
    have hk0 : 0 ≤ (k : ℝ) * Real.arccos ρ := by
      have : 0 ≤ π / 2 - ε := by linarith [hε_piDiv2]
      exact le_trans (by linarith [this]) hk1
    have hkpi : (k : ℝ) * Real.arccos ρ ≤ Real.pi := by
      have : (Real.pi / 2 - ε / 2 : ℝ) ≤ Real.pi := by nlinarith [Real.pi_pos]
      exact le_trans hk2 this
    have hθ_lower : Real.cos (Real.pi / 2 - ε / 2) ≤ Real.cos ((k : ℝ) * Real.arccos ρ) := by
      have hy : (Real.pi / 2 - ε / 2) ≤ Real.pi := by nlinarith [Real.pi_pos]
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := (k : ℝ) * Real.arccos ρ)
        (y := (Real.pi / 2 - ε / 2)) hk0 hy hk2
      simpa using this
    have hθ_upper : Real.cos ((k : ℝ) * Real.arccos ρ) ≤ Real.cos (Real.pi / 2 - ε) := by
      have hx : 0 ≤ Real.pi / 2 - ε := by linarith [hε_piDiv2]
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := (Real.pi / 2 - ε))
        (y := (k : ℝ) * Real.arccos ρ) hx hkpi hk1
      simpa using this
    have h1 : Real.cos (Real.pi / 2 - ε / 2) = Real.sin (ε / 2) := by
      simpa using (Real.cos_pi_div_two_sub (ε / 2))
    have h2 : Real.cos (Real.pi / 2 - ε) = Real.sin ε := by
      simpa using (Real.cos_pi_div_two_sub ε)
    constructor
    · simpa [θ, h1] using hθ_lower
    · simpa [θ, h2] using hθ_upper

  have hρI : (-1 ≤ ρ ∧ ρ ≤ 1) := by
    refine ⟨?_, le_of_lt hρ⟩
    exact le_trans (Real.neg_one_le_cos (ε / 2)) (le_of_lt hρ0)
  have hρ_strict : (-1 < ρ ∧ ρ < 1) := by
    refine ⟨?_, hρ⟩
    exact lt_of_le_of_lt (Real.neg_one_le_cos (ε / 2)) hρ0
  have hk_angle : k * Real.arccos ρ ≤ Real.pi := by
    have : (k : ℝ) * Real.arccos ρ ≤ Real.pi := by
      have : (Real.pi / 2 - ε / 2 : ℝ) ≤ Real.pi := by nlinarith [Real.pi_pos]
      exact le_trans hk2 this
    simpa using this

  have hsub :
      borellJ (1/2) (1/2) (Real.cos (k * Real.arccos ρ)) -
          gaussianNoiseStabilitySet A (Real.cos (k * Real.arccos ρ)) ≤ k * δ := by
    -- `stability_subadditivity` is stated with `let θ := cos(k * arccos ρ)`.
    simpa using
      (Gaussian.stability_subadditivity (n := n) (A := A) (ρ := ρ) (k := k) (δ := δ)
        (hρ := hρI) (hρ_strict := hρ_strict) (hk := hk_angle) (hA := hA) (hμ := hμ)
        (h_deficit := h_deficit))

  have hkδ :
      k * δ ≤ ((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ := by
    have : (k : ℝ) * δ ≤ ((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ :=
      mul_le_mul_of_nonneg_right hk_bound hδ
    simpa [mul_assoc, mul_left_comm, mul_comm] using this

  refine ⟨k, θ, rfl, hθ_interval, ?_⟩
  have : borellJ (1/2) (1/2) θ - gaussianNoiseStabilitySet A θ ≤ ((π / 2) / Real.sqrt (2 * (1 - ρ)) + 1) * δ :=
    le_trans (by simpa [θ] using hsub) hkδ
  simpa [θ] using this

end Borell

end Gaussian.RobustBorell
