import Gaussian.RobustBorell.Route2.Entry.Basic
import Gaussian.RobustBorell.Route2.SmallnessChoice

/-!
# The epigraph argument with `η := δ`

`robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_small` gives `C > 0` such
that the one-function robust Borell bound holds under the smallness hypothesis

`η + C * ((δ+η)/sqrt(1-ρ))^(1/4) < ε0`.

This file takes `η := δ` and uses `OneFunc.route2_error_lt_eps0_of_eta_eq_delta` to derive the
smallness hypothesis from `δ ≤ ε0/4` and `(2δ/√(1-ρ))^(1/4) ≤ ε0/(4C)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/--
One-function robust Borell inequality with `η := δ`, for `f` with values in `[ε0, 1-ε0]` and mean
`1/2`. There is `C > 0` such that, if `δ ≤ ε0/4` and `(2δ/√(1-ρ))^(1/4) ≤ ε0/(4C)`, then some
`cdfAffine a b` is within `L¹` distance `δ + C·((δ+δ)/√(1-ρ))^(1/4)` of `f`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_eta_eq_delta_of_numeric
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
        (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / (4 * C) →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_small (n := n)
      (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt) (η := δ) hδ
  refine ⟨C, hC, ?_⟩
  intro hδ_le hpow
  have hsmall :
      δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1/4 : ℝ) < ε0 :=
    route2_error_lt_eps0_of_eta_eq_delta (ρ := ρ) (δ := δ) (ε0 := ε0) (C := C)
      hε0 hC hδ_le hpow
  exact hImp hsmall

/-- `robust_gaussian_stability_1_func_route2_paperSharp_eta_eq_delta_of_numeric` for an arbitrary
mean `μ ∈ (0, 1)`, with near-optimality measured against `borellJ μ μ ρ`. -/
theorem robust_gaussian_stability_1_func_route2_paperSharp_eta_eq_delta_of_numeric_of_mean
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
        (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / (4 * C) →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1/4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_of_eta_assuming_small_of_mean (n := n)
      (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (hμIoo := hμIoo) (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt) (η := δ) hδ
  refine ⟨C, hC, ?_⟩
  intro hδ_le hpow
  have hsmall :
      δ + C * ((δ + δ) / (1 - ρ).sqrt) ^ (1/4 : ℝ) < ε0 :=
    route2_error_lt_eps0_of_eta_eq_delta (ρ := ρ) (δ := δ) (ε0 := ε0) (C := C)
      hε0 hC hδ_le hpow
  exact hImp hsmall

end OneFunc

end

end Gaussian.RobustBorell
