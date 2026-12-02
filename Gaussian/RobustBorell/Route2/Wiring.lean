import Gaussian.RobustBorell.Route2.FinalBound
import Gaussian.RobustBorell.Base.SmallnessSolve
import Gaussian.OU.Regularization.Main
import Gaussian.OU.Regularization.BorellJ
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.RobustBorell.Base.RegularizationFacts
import Gaussian.RobustBorell.Base.L1Triangle
import Gaussian.RobustBorell.Route2.WiringData

/-!
# The one-function robust Borell inequality with a one-scale bound

This file proves the one-function robust form of Borell's noise stability inequality
(Mossel–Neeman, *Robust optimality of Gaussian noise stability*) in the form "`f` is `L¹`-close to
some `Φ(⟪a, x⟫ - b)` with error `const * (δ / √(1-ρ))^(1/4)`", where `δ` is the noise stability
deficit of `f`.

* `robust_gaussian_stability_1_func_route2_paperSharp_wiring_final` and its `_of_mean` variant:
  for `f` with values in `[ε0, 1 - ε0]`, under explicit smallness conditions on `δ`. The
  condition `(2δ / √(1-ρ))^(1/4) ≤ ε0 / (4C)` needed by the set version is derived from a direct
  fourth-power bound on `δ`; the constant `C` is the one the robust inequality for sets supplies
  for the epigraph set of `f`, so the smallness conditions refer to it.
* The `_regularized` variants drop the interior hypothesis: `f` is replaced by a smooth
  regularization `f_reg` with values in `[ε0, 1 - ε0]` that is close to `f` in `L¹`, the interior
  theorem is applied to `f_reg`, and the bound transfers back to `f` by the triangle inequality.
* `robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized_unconditional_of_mean`
  has no smallness hypotheses at all: for every `[0,1]`-valued `f` with mean `μ ∈ (0,1)` and
  deficit `δ > 0` it gives the bound `δ + max 1 (1/ε0) * (δ + C * (4δ / √(1-ρ))^(1/4))`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/--
The one-function robust Borell inequality for mean `1/2`, for `f` with values in `[ε0, 1 - ε0]`
and noise stability deficit `δ > 0` at correlation `0 < ρ < 1`.

There is `C > 0` such that if `δ ≤ ε0 / 4`, `δ ≤ 1` and `δ ≤ (ε0 / (4C))⁴ * √(1-ρ) / 2`, then `f`
is within `(1 + C * 2^(1/4)) * (δ / √(1-ρ))^(1/4)` in Gaussian `L¹` of some `Φ(⟪a, x⟫ - b)`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_wiring_final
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
        δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_final_of_numeric (n := n)
      (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt)
  refine ⟨C, hC, ?_⟩
  intro hδ_le hδ1 hδ_fourth
  have hpow :
      (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / (4 * C) :=
    route2_rpow_small_of_delta_le (ρ := ρ) (δ := δ) (ε0 := ε0) (C := C)
      (hρ := hρ.2) (hδ0 := le_of_lt hδ) (hε0 := hε0) (hC := hC) hδ_fourth
  exact hImp hδ_le hδ1 hpow

/-- `robust_gaussian_stability_1_func_route2_paperSharp_wiring_final` for a general mean
`μ ∈ (0,1)`, with Borell's bound `J(μ, μ; ρ)` in place of `J(1/2, 1/2; ρ)`. -/
theorem robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_of_mean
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
        δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_final_of_numeric_of_mean (n := n)
      (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (hμIoo := hμIoo) (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt)
  refine ⟨C, hC, ?_⟩
  intro hδ_le hδ1 hδ_fourth
  have hpow :
      (2 * δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤ ε0 / (4 * C) :=
    route2_rpow_small_of_delta_le (ρ := ρ) (δ := δ) (ε0 := ε0) (C := C)
      (hρ := hρ.2) (hδ0 := le_of_lt hδ) (hε0 := hε0) (hC := hC) hδ_fourth
  exact hImp hδ_le hδ1 hpow

end OneFunc

namespace OneFunc

/--
The one-function robust Borell inequality for mean `1/2` and `[0,1]`-valued `f`, without an
interior hypothesis.

There is `C > 0` such that, if `δ ≤ 1`, some `ε0 > 0` satisfies: when `2δ ≤ ε0 / 4` and
`2δ ≤ (ε0 / (4C))⁴ * √(1-ρ) / 2`, `f` is within
`δ + (1 + C * 2^(1/4)) * (2δ / √(1-ρ))^(1/4)` in Gaussian `L¹` of some `Φ(⟪a, x⟫ - b)`.
The proof applies `robust_gaussian_stability_1_func_route2_paperSharp_wiring_final` to a smooth
regularization `f_reg` of `f` with values in `[ε0, 1 - ε0]`, within `δ` of `f` in `L¹` and with
deficit at most `2δ` (`route2_regularizedData`), and transfers back by the triangle inequality.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ C : ℝ, 0 < C ∧
      (δ ≤ 1 →
        ∃ ε0 : ℝ, 0 < ε0 ∧
          (2 * δ ≤ ε0 / 4 →
            2 * δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
              ∃ (a : Fin n → ℝ) (b : ℝ),
                gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
                  δ +
                    (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                      ((2 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ))) := by
  classical
  let data :=
    route2_regularizedData (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (η := δ) hδ

  -- The deficit of `f_reg` is at most `2δ`.
  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ data.f_reg data.f_reg ≥ borellJ (1/2) (1/2) ρ - (2 * δ) := by
    have hδ_reg :
        gaussianNoiseStabilityJ' n ρ data.f_reg data.f_reg ≥
          borellJ (1/2) (1/2) ρ - (δ + δ) := by
      exact data.h_deficit_transfer δ h_near_opt
    simpa [two_mul, add_comm, add_left_comm, add_assoc] using hδ_reg

  -- The interior theorem for `f_reg`, with deficit `2δ`.
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_wiring_final (n := n)
      (ε0 := data.ε0) data.hε0.1
      (f := data.f_reg) (hf_meas := data.hf_reg_meas) (hf_interior := data.hf_reg_interior)
      (h_mean := data.hf_reg_mean)
      (ρ := ρ) (hρ := hρ)
      (δ := (2 * δ)) (hδ := by nlinarith [hδ])
      (h_near_opt := h_near_opt_reg)

  refine ⟨C, hC, ?_⟩
  intro hδ1
  refine ⟨data.ε0, data.hε0.1, ?_⟩
  intro hsmall1 hsmall2

  have hδ_le_eps : 2 * δ ≤ data.ε0 / 4 := hsmall1
  have hδ_le_one : (2 * δ) ≤ 1 := by
    have hε0_lt_half : data.ε0 < (1 / 2 : ℝ) := data.hε0.2
    linarith [hδ_le_eps, hε0_lt_half]

  have hδ_fourth :
      (2 * δ) ≤ ((data.ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 := hsmall2

  obtain ⟨a, b, h_reg_close⟩ :=
    hImp (by
        exact hδ_le_eps)
      (by
        exact hδ_le_one)
      (by
        exact hδ_fourth)

  refine ⟨a, b, ?_⟩
  exact data.gaussianL1Distance'_cdfAffine_le hf_meas hf_range a b
    ((1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * ((2 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ))
    h_reg_close

end OneFunc

namespace OneFunc

/--
The one-function robust Borell inequality for mean `1/2` and `[0,1]`-valued `f`, with no
smallness hypotheses: for `0 < ρ < 1` and deficit `δ > 0` there are `ε0 > 0`, `C > 0`, `a` and
`b` with
`‖f - Φ(⟪a, x⟫ - b)‖₁ ≤ δ + max 1 (1/ε0) * (2δ + C * (4δ / √(1-ρ))^(1/4))`.

The proof applies `robust_gaussian_stability_1_func_route2_paperSharp_of_eta` to a regularization
`f_reg` of `f` with values in `[ε0, 1 - ε0]`, and transfers back by the `L¹` triangle inequality.
The margin `ε0` comes from the regularization, so it appears in the bound.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized_unconditional
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∃ C : ℝ, 0 < C ∧
        ∃ (a : Fin n → ℝ) (b : ℝ),
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
            δ +
              max (1 : ℝ) (1 / ε0) *
                (2 * δ +
                  C * (((2 * δ) + (2 * δ)) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  classical
  let data :=
    route2_regularizedData (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (η := δ) hδ

  -- The deficit of `f_reg` is at most `2δ`.
  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ data.f_reg data.f_reg ≥ borellJ (1/2) (1/2) ρ - (2 * δ) := by
    have hδ_reg :
        gaussianNoiseStabilityJ' n ρ data.f_reg data.f_reg ≥ borellJ (1/2) (1/2) ρ - (δ + δ) := by
      simpa [data] using data.h_deficit_transfer δ h_near_opt
    simpa [two_mul, add_comm, add_left_comm, add_assoc] using hδ_reg

  -- The unconditional interior theorem for `f_reg`, with deficit and `η` both `2δ`.
  obtain ⟨C, hC, a, b, h_reg_close⟩ :=
    Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_of_eta (n := n)
      (ε0 := data.ε0) data.hε0.1
      (f := data.f_reg) (hf_meas := data.hf_reg_meas) (hf_interior := data.hf_reg_interior)
      (h_mean := data.hf_reg_mean)
      (ρ := ρ) (hρ := hρ)
      (δ := (2 * δ)) (hδ := by nlinarith [hδ])
      (h_near_opt := h_near_opt_reg)
      (η := (2 * δ)) (hη := by nlinarith [hδ])

  refine ⟨data.ε0, data.hε0.1, C, hC, a, b, ?_⟩

  exact data.gaussianL1Distance'_cdfAffine_le hf_meas hf_range a b
    (max (1 : ℝ) (1 / data.ε0) *
      (2 * δ + C * (((2 * δ) + (2 * δ)) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)))
    (by simpa using h_reg_close)

/--
The one-function robust Borell inequality for mean `1/2` and `[0,1]`-valued `f`, with the
interior margin `ε0 ∈ (0, 1/2)` and the regularization error `η > 2ε0` chosen by the caller.

There is `C > 0` such that if `δ + η ≤ 1`, `2(δ + η) ≤ ε0 / 4` and
`2(δ + η) ≤ (ε0 / (4C))⁴ * √(1-ρ) / 2`, then `f` is within
`η + (1 + C * 2^(1/4)) * ((δ + η) / √(1-ρ))^(1/4)` in Gaussian `L¹` of some `Φ(⟪a, x⟫ - b)`.
Since `η > 2ε0`, the hypothesis `2(δ + η) ≤ ε0 / 4` never holds, so the conclusion is vacuous.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized_of_fixed_eps
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (h_mean : gaussianMean n f = 1/2)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (ε0 : ℝ) (hε0 : 0 < ε0 ∧ ε0 < (1/2 : ℝ))
    (η : ℝ) (hη : 0 < η) (hεη : ε0 < η / 2)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ (1/2) (1/2) ρ - δ) :
    ∃ C : ℝ, 0 < C ∧
      (δ + η ≤ 1 →
        (2 * (δ + η) ≤ ε0 / 4 →
          2 * (δ + η) ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
            ∃ (a : Fin n → ℝ) (b : ℝ),
              gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
                η +
                  (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                    ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ))) := by
  classical
  let data :=
    route2_regularizedData_of_fixed_eps (n := n) (f := f) (hf_meas := hf_meas)
      (hf_range := hf_range) (h_mean := h_mean) (ρ := ρ) (hρ := hρ)
      (ε0 := ε0) (hε0 := hε0) (η := η) hη hεη
  have hdata_eps0 : data.ε0 = ε0 := by
    simpa [data] using
      route2_regularizedData_of_fixed_eps_eps0 (n := n) (f := f) (hf_meas := hf_meas)
        (hf_range := hf_range) (h_mean := h_mean) (ρ := ρ) (hρ := hρ)
        (ε0 := ε0) (hε0 := hε0) (η := η) hη hεη

  -- The deficit of `f_reg` is at most `δ + η`.
  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ data.f_reg data.f_reg ≥ borellJ (1/2) (1/2) ρ - (δ + η) := by
    simpa [data] using data.h_deficit_transfer δ h_near_opt

  -- The interior theorem for `f_reg`, with deficit `δ + η`.
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_wiring_final (n := n)
      (ε0 := data.ε0) data.hε0.1
      (f := data.f_reg) (hf_meas := data.hf_reg_meas) (hf_interior := data.hf_reg_interior)
      (h_mean := data.hf_reg_mean)
      (ρ := ρ) (hρ := hρ)
      (δ := (δ + η)) (hδ := by linarith [hδ, hη])
      (h_near_opt := h_near_opt_reg)

  refine ⟨C, hC, ?_⟩
  intro hδη1 hsmall1 hsmall2
  have hδ'_le_one : (δ + η) ≤ 1 := hδη1

  obtain ⟨a, b, h_reg_close⟩ :=
    hImp (by
        have : (δ + η) ≤ ε0 / 4 := by linarith [hsmall1]
        simpa [hdata_eps0] using this)
      (by
        exact hδ'_le_one)
      (by
        have : (δ + η) ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 := by
          linarith [hsmall2]
        simpa [hdata_eps0] using this)

  refine ⟨a, b, ?_⟩
  exact data.gaussianL1Distance'_cdfAffine_le hf_meas hf_range a b
    ((1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * ((δ + η) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ))
    h_reg_close

/--
The one-function robust Borell inequality for mean `μ ∈ (0,1)` and `[0,1]`-valued `f`, with the
interior margin `ε0 ∈ (0, 1/2)` and the regularization error `η > 2ε0` chosen by the caller.

With `Δ = δ + η + 2ε0`, there is `C > 0` such that if `Δ ≤ 1`, `Δ ≤ ε0 / 4` and
`Δ ≤ (ε0 / (4C))⁴ * √(1-ρ) / 2`, then `f` is within `η + (1 + C * 2^(1/4)) * (Δ / √(1-ρ))^(1/4)`
in Gaussian `L¹` of some `Φ(⟪a, x⟫ - b)`. The term `2ε0` accounts for the regularization moving
the mean from `μ` to `ε0 + (1 - 2ε0)μ`, which changes `J` by at most `2ε0`. Since `Δ ≥ 2ε0`, the
hypothesis `Δ ≤ ε0 / 4` never holds, so the conclusion is vacuous.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized_of_fixed_eps_of_mean
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (ε0 : ℝ) (hε0 : 0 < ε0 ∧ ε0 < (1 / 2 : ℝ))
    (η : ℝ) (hη : 0 < η) (hεη : ε0 < η / 2)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    let Δ := δ + η + 2 * ε0
    ∃ C : ℝ, 0 < C ∧
      (Δ ≤ 1 →
        Δ ≤ ε0 / 4 →
        Δ ≤ ((ε0 / (4 * C)) ^ (4 : ℕ)) * (1 - ρ).sqrt / 2 →
          ∃ (a : Fin n → ℝ) (b : ℝ),
            gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
              η +
                (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                  (Δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  classical
  obtain ⟨t, ht, hf_reg_interior, hf_reg_mean_raw, hf_reg_smooth, hf_reg_grad, hf_reg_hess,
      hf_reg_third, hL1_close, h_deficit_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain_of_fixed_eps
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (μ := μ) (hμ := h_mean) (ρ := ρ) (hρ := hρ)
      (ε := ε0) (hε := hε0) (η := η) ( _hη := hη) (hεη := hεη)
  let f_reg := Gaussian.Regularization.regularize (n := n) ε0 t f
  let μ_reg : ℝ := ε0 + (1 - 2 * ε0) * μ
  have hf_reg_mean : gaussianMean n f_reg = μ_reg := by
    simpa [f_reg, μ_reg] using hf_reg_mean_raw
  obtain ⟨hf_reg_meas, hf_reg_range, _, _⟩ :=
    regularized_route2_data_of_mean
      n ε0 μ hε0.1 f_reg hf_reg_smooth.continuous hf_reg_interior
      (by simpa [f_reg, μ_reg] using hf_reg_mean_raw)
  have hμ_reg_pos : 0 < μ_reg := by
    dsimp [μ_reg]
    nlinarith [hε0.1, hε0.2, hμIoo.1, hμIoo.2]
  have hμ_reg_lt : μ_reg < 1 := by
    dsimp [μ_reg]
    nlinarith [hε0.1, hε0.2, hμIoo.1, hμIoo.2]
  have hμ_reg_Ioo : μ_reg ∈ Set.Ioo (0 : ℝ) 1 := ⟨hμ_reg_pos, hμ_reg_lt⟩
  have hμ_reg_dist : |μ_reg - μ| ≤ ε0 := by
    have hμ_abs : |1 - 2 * μ| ≤ (1 : ℝ) := by
      refine abs_le.2 ?_
      constructor <;> nlinarith [hμIoo.1, hμIoo.2]
    calc
      |μ_reg - μ| = |ε0 * (1 - 2 * μ)| := by
        dsimp [μ_reg]
        ring_nf
      _ = ε0 * |1 - 2 * μ| := by
        rw [abs_mul, abs_of_nonneg hε0.1.le]
      _ ≤ ε0 * 1 := by
        exact mul_le_mul_of_nonneg_left hμ_abs hε0.1.le
      _ = ε0 := by ring
  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥
        borellJ μ_reg μ_reg ρ - (δ + η + 2 * ε0) := by
    have hraw :
        gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η) := by
      exact h_deficit_transfer δ h_near_opt
    have hJ :
        |borellJ μ_reg μ_reg ρ - borellJ μ μ ρ| ≤ 2 * |μ_reg - μ| := by
      simpa [abs_sub_comm] using
        Gaussian.Regularization.borellJ_diagonal_lipschitz hρ
          ⟨hμIoo.1, hμIoo.2⟩ ⟨le_of_lt hμ_reg_pos, le_of_lt hμ_reg_lt⟩
    have hJ_le : borellJ μ_reg μ_reg ρ ≤ borellJ μ μ ρ + 2 * ε0 := by
      have hJ_le' : borellJ μ_reg μ_reg ρ - borellJ μ μ ρ ≤ 2 * |μ_reg - μ| := by
        exact (abs_le.mp hJ).2
      linarith [hμ_reg_dist]
    have htarget :
        borellJ μ_reg μ_reg ρ - (δ + η + 2 * ε0) ≤ borellJ μ μ ρ - (δ + η) := by
      linarith
    exact le_trans htarget hraw
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_of_mean (n := n)
      (ε0 := ε0) hε0.1
      (f := f_reg) (hf_meas := hf_reg_meas) (hf_interior := hf_reg_interior)
      (hμIoo := hμ_reg_Ioo) (h_mean := hf_reg_mean)
      (ρ := ρ) (hρ := hρ)
      (δ := (δ + η + 2 * ε0)) (hδ := by linarith [hδ, hη, hε0.1])
      (h_near_opt := h_near_opt_reg)
  refine ⟨C, hC, ?_⟩
  intro hΔ1 hΔeps hΔfourth
  obtain ⟨a, b, h_reg_close⟩ := hImp hΔeps hΔ1 hΔfourth
  refine ⟨a, b, ?_⟩
  have htri :=
    gaussianL1Distance'_triangle_of_range01_cdfAffine
      (n := n) (f := f) (g := f_reg) hf_meas hf_reg_meas hf_range hf_reg_range a b
  have hL1_ffreg : gaussianL1Distance' n f f_reg ≤ η := by
    exact gaussianL1Distance'_le_of_integral_norm_sub_le (n := n) f f_reg hL1_close
  calc
    gaussianL1Distance' n f (cdfAffine (n := n) a b)
        ≤ gaussianL1Distance' n f f_reg + gaussianL1Distance' n f_reg (cdfAffine (n := n) a b) := htri
    _ ≤ η +
          ((1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
            ((δ + η + 2 * ε0) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
          linarith

/--
The one-function robust Borell inequality of Mossel–Neeman, with no smallness hypotheses: for a
measurable `f` with values in `[0,1]`, Gaussian mean `μ ∈ (0,1)`, correlation `0 < ρ < 1` and
noise stability at least `J(μ, μ; ρ) - δ` with `δ > 0`, there are `ε0 > 0`, `C > 0`, `a` and `b`
with
`‖f - Φ(⟪a, x⟫ - b)‖₁ ≤ δ + max 1 (1/ε0) * (δ + C * (4δ / √(1-ρ))^(1/4))`.

The proof regularizes `f` with margin `ε0 = min (δ/4) (1/4)` and `L¹` error `δ`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized_unconditional_of_mean
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {μ : ℝ}
    (hμIoo : μ ∈ Set.Ioo (0 : ℝ) 1)
    (h_mean : gaussianMean n f = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ : ℝ) (hδ : 0 < δ)
    (h_near_opt : gaussianNoiseStabilityJ' n ρ f f ≥ borellJ μ μ ρ - δ) :
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∃ C : ℝ, 0 < C ∧
        ∃ (a : Fin n → ℝ) (b : ℝ),
          gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
            δ +
              max (1 : ℝ) (1 / ε0) *
                (δ + C * ((4 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
  classical
  let ε0 : ℝ := min (δ / 4) (1 / 4)
  have hε0_pos : 0 < ε0 := by
    dsimp [ε0]
    refine lt_min ?_ ?_
    · linarith [hδ]
    · norm_num
  have hε0 : 0 < ε0 ∧ ε0 < (1 / 2 : ℝ) := by
    refine ⟨hε0_pos, ?_⟩
    dsimp [ε0]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεη : ε0 < δ / 2 := by
    dsimp [ε0]
    have : ε0 ≤ δ / 4 := min_le_left _ _
    linarith [hδ]
  obtain ⟨t, ht, hf_reg_interior, hf_reg_mean_raw, hf_reg_smooth, hf_reg_grad, hf_reg_hess,
      hf_reg_third, hL1_close, h_deficit_transfer⟩ :=
    Gaussian.Regularization.exists_regularized_for_derivative_chain_of_fixed_eps
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
      (μ := μ) (hμ := h_mean) (ρ := ρ) (hρ := hρ)
      (ε := ε0) (hε := hε0) (η := δ) ( _hη := hδ) (hεη := hεη)
  let f_reg := Gaussian.Regularization.regularize (n := n) ε0 t f
  let μ_reg : ℝ := ε0 + (1 - 2 * ε0) * μ
  have hf_reg_mean : gaussianMean n f_reg = μ_reg := by
    simpa [f_reg, μ_reg] using hf_reg_mean_raw
  obtain ⟨hf_reg_meas, hf_reg_range, _, _⟩ :=
    regularized_route2_data_of_mean
      n ε0 μ hε0.1 f_reg hf_reg_smooth.continuous hf_reg_interior
      (by simpa [f_reg, μ_reg] using hf_reg_mean_raw)
  have hμ_reg_pos : 0 < μ_reg := by
    dsimp [μ_reg]
    nlinarith [hε0.1, hε0.2, hμIoo.1, hμIoo.2]
  have hμ_reg_lt : μ_reg < 1 := by
    dsimp [μ_reg]
    nlinarith [hε0.1, hε0.2, hμIoo.1, hμIoo.2]
  have hμ_reg_Ioo : μ_reg ∈ Set.Ioo (0 : ℝ) 1 := ⟨hμ_reg_pos, hμ_reg_lt⟩
  have hμ_reg_dist : |μ_reg - μ| ≤ ε0 := by
    have hμ_abs : |1 - 2 * μ| ≤ (1 : ℝ) := by
      refine abs_le.2 ?_
      constructor <;> nlinarith [hμIoo.1, hμIoo.2]
    calc
      |μ_reg - μ| = |ε0 * (1 - 2 * μ)| := by
        dsimp [μ_reg]
        ring_nf
      _ = ε0 * |1 - 2 * μ| := by
        rw [abs_mul, abs_of_nonneg hε0.1.le]
      _ ≤ ε0 * 1 := by
        exact mul_le_mul_of_nonneg_left hμ_abs hε0.1.le
      _ = ε0 := by ring
  have h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥
        borellJ μ_reg μ_reg ρ - (2 * δ + 2 * ε0) := by
    have hraw :
        gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + δ) := by
      exact h_deficit_transfer δ h_near_opt
    have hJ :
        |borellJ μ_reg μ_reg ρ - borellJ μ μ ρ| ≤ 2 * |μ_reg - μ| := by
      simpa [abs_sub_comm] using
        Gaussian.Regularization.borellJ_diagonal_lipschitz hρ
          ⟨hμIoo.1, hμIoo.2⟩ ⟨le_of_lt hμ_reg_pos, le_of_lt hμ_reg_lt⟩
    have hJ_le : borellJ μ_reg μ_reg ρ ≤ borellJ μ μ ρ + 2 * ε0 := by
      have hJ_le' : borellJ μ_reg μ_reg ρ - borellJ μ μ ρ ≤ 2 * |μ_reg - μ| := by
        exact (abs_le.mp hJ).2
      linarith [hμ_reg_dist]
    have htarget :
        borellJ μ_reg μ_reg ρ - (2 * δ + 2 * ε0) ≤ borellJ μ μ ρ - (δ + δ) := by
      linarith
    exact le_trans htarget hraw
  obtain ⟨C, hC, a, b, h_reg_close⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_of_eta_of_mean (n := n)
      (ε0 := ε0) (hε0 := hε0.1)
      (f := f_reg) (hf_meas := hf_reg_meas) (hf_interior := hf_reg_interior)
      (hμIoo := hμ_reg_Ioo) (h_mean := hf_reg_mean)
      (ρ := ρ) (hρ := hρ)
      (δ := (2 * δ + 2 * ε0)) (hδ := by linarith [hδ, hε0.1])
      (h_near_opt := h_near_opt_reg)
      (η := δ) hδ
  refine ⟨ε0, hε0.1, C, hC, a, b, ?_⟩
  have hscale_base :
      ((2 * δ + 2 * ε0) + δ) / (1 - ρ).sqrt ≤ (4 * δ) / (1 - ρ).sqrt := by
    have hden_pos : 0 < (1 - ρ).sqrt := by
      exact Real.sqrt_pos.2 (by linarith [hρ.2])
    have hnum : (2 * δ + 2 * ε0) + δ ≤ 4 * δ := by
      have hε0_le : ε0 ≤ δ / 4 := by
        dsimp [ε0]
        exact min_le_left _ _
      linarith
    have hrecip_nonneg : 0 ≤ ((1 - ρ).sqrt)⁻¹ := by
      positivity
    calc
      ((2 * δ + 2 * ε0) + δ) / (1 - ρ).sqrt
          = (((2 * δ + 2 * ε0) + δ) * ((1 - ρ).sqrt)⁻¹) := by
              rw [div_eq_mul_inv]
      _ ≤ (4 * δ) * ((1 - ρ).sqrt)⁻¹ := by
        gcongr
      _ = (4 * δ) / (1 - ρ).sqrt := by
        rw [div_eq_mul_inv]
  have hscale :
      (((2 * δ + 2 * ε0) + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) ≤
        ((4 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ) := by
    have hbase_nonneg : 0 ≤ ((2 * δ + 2 * ε0) + δ) / (1 - ρ).sqrt := by
      have hden_pos : 0 < (1 - ρ).sqrt := by
        exact Real.sqrt_pos.2 (by linarith [hρ.2])
      positivity
    exact Real.rpow_le_rpow hbase_nonneg hscale_base (by norm_num)
  have h_reg_close' :
      gaussianL1Distance' n f_reg (cdfAffine (n := n) a b) ≤
        max (1 : ℝ) (1 / ε0) *
          (δ + C * ((4 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
    refine le_trans h_reg_close ?_
    have hinner :
        δ + C * ((((2 * δ + 2 * ε0) + δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) ≤
          δ + C * (((4 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
      gcongr
    have hmult_nonneg : 0 ≤ max (1 : ℝ) (1 / ε0) := by
      positivity
    exact mul_le_mul_of_nonneg_left hinner hmult_nonneg
  have htri :=
    gaussianL1Distance'_triangle_of_range01_cdfAffine
      (n := n) (f := f) (g := f_reg) hf_meas hf_reg_meas hf_range hf_reg_range a b
  have hL1_ffreg : gaussianL1Distance' n f f_reg ≤ δ := by
    exact gaussianL1Distance'_le_of_integral_norm_sub_le (n := n) f f_reg hL1_close
  calc
    gaussianL1Distance' n f (cdfAffine (n := n) a b)
        ≤ gaussianL1Distance' n f f_reg + gaussianL1Distance' n f_reg (cdfAffine (n := n) a b) := htri
    _ ≤ δ + gaussianL1Distance' n f_reg (cdfAffine (n := n) a b) := by
          gcongr
    _ ≤ δ + max (1 : ℝ) (1 / ε0) *
          (δ + C * ((4 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) := by
          gcongr

end OneFunc

end

end Gaussian.RobustBorell
