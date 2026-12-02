import Gaussian.RobustBorell.Route2.Entry.ChangeRho
import Gaussian.RobustBorell.Route2.Wiring
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.RobustBorell.Base.ScaleSplitFacts
import Gaussian.RobustBorell.TimeReversal.Integrated

/-!
# One-function robust Borell inequality for `[0,1]`-valued functions

Forms of the one-function robust Borell inequality (Theorem 1.5 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*) for measurable `f` with values in `[0, 1]`, phrased as
Gaussian `L¹`-closeness to a function `Φ(⟪a, x⟫ - b)` (`cdfAffine a b`). They are obtained by
regularizing `f` and applying the epigraph argument to the regularization:

* `robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry`: the conditional form
  with exponent `1/4`;
* `..._regularized_entry_of_fixed_eps_of_mean` and `..._unconditional_of_mean`: arbitrary mean
  `μ ∈ (0, 1)`;
* `..._regularized_entry_sub_eps` and `..._sub_eps_oneScale`: exponent `1/4 - ε`;
* `..._regularized_entry_unconditional`: no smallness hypotheses.

In all of them `C` (and, where present, `ε0`) is existential and chosen after `f`, `ρ` and `δ`.
As stated, each is satisfied by taking `C` large or `ε0` small: a smallness hypothesis then
fails, or the bound exceeds the trivial bound `L¹ ≤ 1`.
-/

namespace Gaussian.RobustBorell

namespace OneFunc

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-- One-function robust Borell inequality, conditional form, for `[0,1]`-valued `f` with mean
`1/2` and noise stability at `ρ ∈ (0, 1)` within `δ > 0` of `borellJ (1/2) (1/2) ρ`. There is
`C > 0` such that, if `δ ≤ 1`, some `ε0 > 0` satisfies: when `2δ ≤ ε0/4` and
`2δ ≤ (ε0/(4C))⁴·√(1-ρ)/2`, some `cdfAffine a b` is within `L¹` distance
`δ + (1 + C·2^(1/4))·(2δ/√(1-ρ))^(1/4)` of `f`. -/

theorem robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry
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
                      ((2 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ))) :=
  Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized
    (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (h_mean := h_mean)
    (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)

/-- The conditional one-function robust Borell inequality for mean `μ ∈ (0, 1)` with a prescribed
regularization margin `ε0 ∈ (0, 1/2)`, `ε0 < η/2`. With `Δ := δ + η + 2ε0`, there is `C > 0`
such that, if `Δ ≤ 1`, `Δ ≤ ε0/4` and `Δ ≤ (ε0/(4C))⁴·√(1-ρ)/2`, some `cdfAffine a b` is within
`L¹` distance `η + (1 + C·2^(1/4))·(Δ/√(1-ρ))^(1/4)` of `f`.

Since `Δ > 2ε0 > ε0/4`, the hypothesis `Δ ≤ ε0/4` never holds, so the implication is vacuous. -/
theorem robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_of_fixed_eps_of_mean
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
                  (Δ / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) :=
  Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized_of_fixed_eps_of_mean
    (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
    (hμIoo := hμIoo) (h_mean := h_mean)
    (ρ := ρ) (hρ := hρ)
    (ε0 := ε0) (hε0 := hε0) (η := η) (hη := hη) (hεη := hεη)
    (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)

/-- One-function robust Borell inequality for mean `μ ∈ (0, 1)` without smallness hypotheses:
there are `ε0 > 0`, `C > 0` and `a, b` with
`‖f - cdfAffine a b‖₁ ≤ δ + max 1 (1/ε0)·(δ + C·(4δ/√(1-ρ))^(1/4))`. -/
theorem robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_unconditional_of_mean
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
                (δ + C * ((4 * δ) / (1 - ρ).sqrt) ^ (1 / 4 : ℝ)) :=
  Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized_unconditional_of_mean
    (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range)
    (hμIoo := hμIoo) (h_mean := h_mean)
    (ρ := ρ) (hρ := hρ)
    (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)

/-- `robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry` with exponent
`1/4 - ε` for `0 < ε < 1/4`. When `x := 2δ/√(1-ρ) ≤ 1`, `x^(1/4) ≤ x^(1/4-ε)`; when `x > 1`,
the bound is at least `1` and `cdfAffine 0 0` satisfies it. -/
theorem robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_sub_eps
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1/4 : ℝ))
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
                      ((2 * δ) / (1 - ρ).sqrt) ^ (1 / 4 - ε : ℝ))) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry (n := n)
      (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
  refine ⟨C, hC, ?_⟩
  intro hδ1
  obtain ⟨ε0, hε0, hImpε⟩ := hImp hδ1
  refine ⟨ε0, hε0, ?_⟩
  intro hsmall1 hsmall2
  set x : ℝ := ((2 * δ) / (1 - ρ).sqrt) with hx
  by_cases hx1 : x ≤ 1
  · obtain ⟨a, b, hL1⟩ := hImpε hsmall1 hsmall2
    refine ⟨a, b, ?_⟩
    have hx0 : 0 < x := by
      have hden := sqrt_one_sub_pos hρ
      have hnum : 0 < 2 * δ := by nlinarith [hδ]
      simpa [hx] using (div_pos hnum hden)
    have hpow :
        x ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 - ε : ℝ) := by
      have hle : (1 / 4 - ε : ℝ) ≤ (1 / 4 : ℝ) := by linarith
      exact rpow_antitone_of_pos_le_one hx0 hx1 hle
    have hconst0 : 0 ≤ (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by positivity
    have :
        (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) ≤
          (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - ε : ℝ) :=
      mul_le_mul_of_nonneg_left hpow hconst0
    have hL1' :
        gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
          δ + (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) := by
      simpa [hx] using hL1
    have hAdd :
        δ + (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 : ℝ) ≤
          δ + (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - ε : ℝ) := by
      have h := add_le_add_left this δ
      simpa [add_assoc, add_comm, add_left_comm] using h
    exact le_trans hL1' (by simpa [hx] using hAdd)
  · have hx1' : 1 < x := lt_of_not_ge hx1
    refine ⟨0, 0, ?_⟩
    have hconst_ge_one : 1 ≤ (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
      have : 0 ≤ C * (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith
    have hp_nonneg : 0 ≤ (1 / 4 - ε : ℝ) := by linarith [le_of_lt hε_lt]
    exact le_trans
      (gaussianL1Distance'_le_add_mul_rpow_of_range01_cdfAffine_zero_zero
        (n := n) (f := f) hf_range hf_meas hδ hconst_ge_one (le_of_lt hx1') hp_nonneg)
      (by simp [hx])

/-- `robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_sub_eps` with the
additive `δ` absorbed: the `L¹` bound is `(2 + C·2^(1/4))·(2δ/√(1-ρ))^(1/4-ε)`, using
`δ ≤ 2δ/√(1-ρ)`. -/
theorem robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_sub_eps_oneScale
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1/4 : ℝ))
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
                  (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                    ((2 * δ) / (1 - ρ).sqrt) ^ (1 / 4 - ε : ℝ))) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_sub_eps (n := n)
      (ε := ε) (hε := hε) (hε_lt := hε_lt)
      (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt)
  refine ⟨C, hC, ?_⟩
  intro hδ1
  obtain ⟨ε0, hε0, hImpε⟩ := hImp hδ1
  refine ⟨ε0, hε0, ?_⟩
  intro hsmall1 hsmall2
  obtain ⟨a, b, hL1⟩ := hImpε hsmall1 hsmall2
  set x : ℝ := ((2 * δ) / (1 - ρ).sqrt) with hx
  have hxpos : 0 < x := by
    have hden : 0 < (1 - ρ).sqrt := by
      have : 0 < 1 - ρ := by linarith [hρ.2]
      exact Real.sqrt_pos.2 this
    have hnum : 0 < 2 * δ := by nlinarith [hδ]
    simpa [hx] using (div_pos hnum hden)
  by_cases hx1 : x ≤ 1
  · refine ⟨a, b, ?_⟩
    have hL1' :
        gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
          δ + (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - ε : ℝ) := by
      simpa [hx] using hL1
    have hδ_le_x : δ ≤ x := by
      simpa [hx] using self_le_two_mul_div_sqrt_one_sub hρ hδ.le
    have hx_le_xpow : x ≤ x ^ (1 / 4 - ε : ℝ) := by
      have hle : (1 / 4 - ε : ℝ) ≤ (1 : ℝ) := by linarith [le_of_lt hε_lt]
      have := rpow_antitone_of_pos_le_one hxpos hx1 hle
      simpa [Real.rpow_one] using this
    have hδ_le_xpow : δ ≤ x ^ (1 / 4 - ε : ℝ) := le_trans hδ_le_x hx_le_xpow
    have hδ_add :
        δ + (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - ε : ℝ) ≤
          (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - ε : ℝ) := by
      have hδ' : δ ≤ 1 * x ^ (1 / 4 - ε : ℝ) := by simpa using hδ_le_xpow
      have hδ'' :
          δ + (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - ε : ℝ) ≤
            (1 * x ^ (1 / 4 - ε : ℝ)) +
              (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - ε : ℝ) :=
        add_le_add hδ' (le_rfl)
      have :
          (1 * x ^ (1 / 4 - ε : ℝ)) +
              (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - ε : ℝ) =
            (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * x ^ (1 / 4 - ε : ℝ) := by
        ring
      exact hδ''.trans_eq this
    exact le_trans hL1' (by simpa [hx] using hδ_add)
  · have hx1' : 1 < x := lt_of_not_ge hx1
    refine ⟨0, 0, ?_⟩
    have hconst_ge_one : 1 ≤ (2 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
      have : 0 ≤ C * (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith
    have hp_nonneg : 0 ≤ (1 / 4 - ε : ℝ) := by linarith [le_of_lt hε_lt]
    exact le_trans
      (gaussianL1Distance'_le_mul_rpow_of_range01_cdfAffine_zero_zero
        (n := n) (f := f) hf_range hf_meas hconst_ge_one (le_of_lt hx1') hp_nonneg)
      (by simp [hx])

/-- One-function robust Borell inequality for `[0,1]`-valued `f` with mean `1/2`, without
smallness hypotheses: there are `ε0 > 0`, `C > 0` and `a, b` with
`‖f - cdfAffine a b‖₁ ≤ δ + max 1 (1/ε0)·(2δ + C·(4δ/√(1-ρ))^(1/4))`.

The interior margin `ε0` comes from the regularization of `f` and depends on `f`; Theorem 1.5
of the paper has no such dependence. -/

theorem robust_gaussian_stability_1_func_route2_paperSharp_regularized_entry_unconditional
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
  simpa using
    (Gaussian.RobustBorell.OneFunc.robust_gaussian_stability_1_func_route2_paperSharp_wiring_final_regularized_unconditional
      (n := n) (f := f) (hf_meas := hf_meas) (hf_range := hf_range) (h_mean := h_mean)
      (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ) (h_near_opt := h_near_opt))

end OneFunc

end Gaussian.RobustBorell
