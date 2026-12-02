import Gaussian.RobustBorell.Route2.Entry.EtaDelta
import Gaussian.RobustBorell.Route2.AbsorbDelta

/-!
# The epigraph argument in single-scale form

This file combines two steps of the one-function robust Borell inequality:

1. `robust_gaussian_stability_1_func_route2_paperSharp_eta_eq_delta_of_numeric`: with `η := δ`,
   the `L¹` bound `δ + C·(2δ/√(1-ρ))^(1/4)` holds under two numeric hypotheses on `δ`, `ε0` and the
   constant `C`;
2. `route2_error_eta_eq_delta_le_mul_deficitScale`: for `δ ≤ 1` the additive `δ` is absorbed into
   the deficit scale `(δ/√(1-ρ))^(1/4)`.

The result is the `L¹` bound `(1 + C·2^(1/4))·(δ/√(1-ρ))^(1/4)`. The constant `C` is
existential and chosen after `f`, `ρ` and `δ`; as stated, the theorems hold trivially for
`C` large, since the hypothesis `(2δ/√(1-ρ))^(1/4) ≤ ε0/(4C)` then fails.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/--
One-function robust Borell inequality in single-scale form, conditional on numeric hypotheses.
For `f` with values in `[ε0, 1-ε0]`, mean `1/2`, and noise stability at `ρ ∈ (0, 1)` within
`δ > 0` of `borellJ (1/2) (1/2) ρ`, there is `C > 0` such that, if `δ ≤ ε0/4`, `δ ≤ 1` and
`(2δ/√(1-ρ))^(1/4) ≤ ε0/(4C)`, some `cdfAffine a b` is within `L¹` distance
`(1 + C·2^(1/4))·(δ/√(1-ρ))^(1/4)` of `f`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_final_of_numeric
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ C : ℝ, 0 < C ∧
      (δ ≤ ε0 / 4 →
        δ ≤ 1 →
        (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / (4 * C) →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_eta_eq_delta_of_numeric (n := n)
      (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt)
  refine ⟨C, hC, ?_⟩
  intro hδ_le hδ1 hpow
  obtain ⟨a, b, hL1⟩ := hImp hδ_le hpow

  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hδ0 : 0 ≤ δ := le_of_lt hδ

  have habsorb :
      δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤
        (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) :=
    route2_error_eta_eq_delta_le_mul_deficitScale (ρ := ρ) (δ := δ) (C := C)
      hρ0 hρ.2 hδ0 hδ1

  refine ⟨a, b, ?_⟩
  exact le_trans hL1 habsorb

/-- `robust_gaussian_stability_1_func_route2_paperSharp_final_of_numeric` for an arbitrary mean
`μ ∈ (0, 1)`, with near-optimality measured against `borellJ μ μ ρ`. -/
theorem robust_gaussian_stability_1_func_route2_paperSharp_final_of_numeric_of_mean
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_interior : ∀ x, ε0 ≤ f x ∧ f x ≤ 1 - ε0)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    ∃ C : ℝ, 0 < C ∧
      (δ ≤ ε0 / 4 →
        δ ≤ 1 →
        (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / (4 * C) →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_eta_eq_delta_of_numeric_of_mean (n := n)
      (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (hμIoo := hμIoo) (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt)
  refine ⟨C, hC, ?_⟩
  intro hδ_le hδ1 hpow
  obtain ⟨a, b, hL1⟩ := hImp hδ_le hpow

  have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
  have hδ0 : 0 ≤ δ := le_of_lt hδ

  have habsorb :
      δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤
        (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) :=
    route2_error_eta_eq_delta_le_mul_deficitScale (ρ := ρ) (δ := δ) (C := C)
      hρ0 hρ.2 hδ0 hδ1

  refine ⟨a, b, ?_⟩
  exact le_trans hL1 habsorb

end OneFunc

end

end Gaussian.RobustBorell
