import Gaussian.RobustBorell.Route2.FinalBound
import Gaussian.RobustBorell.CdfAffine.Facts
import Gaussian.Measure.L1Distance

/-!
# The exponent `1/4 - ε`

Theorem 1.5 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, has exponent
`1/4 - ε`. The epigraph argument gives a bound with exponent `1/4` under numeric hypotheses
(`robust_gaussian_stability_1_func_route2_paperSharp_final_of_numeric`). This file deduces the
`1/4 - ε` bound with the same constant, using

* `r^(1/4) ≤ r^(1/4 - ε)` for `0 < r ≤ 1`, and
* the trivial bound `L¹ ≤ 1` for `r > 1`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

namespace OneFunc

/-- For `0 < r ≤ 1`, `r^(1/4) ≤ r^(1/4 - ε)`. -/
lemma rpow_quarter_le_rpow_quarter_sub_eps_of_le_one
    {r ε : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (_hε : 0 < ε) :
    r ^ (1 / 4 : ℝ) ≤ r ^ (1 / 4 - ε : ℝ) := by
  have hle : (1 / 4 - ε : ℝ) ≤ (1 / 4 : ℝ) := by linarith
  simpa using (Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hle)

/--
`robust_gaussian_stability_1_func_route2_paperSharp_final_of_numeric` with exponent `1/4 - ε`,
`0 < ε < 1/4`: under the same hypotheses, there is `C > 0` such that, if `δ ≤ ε0/4`, `δ ≤ 1` and
`(2δ/√(1-ρ))^(1/4) ≤ ε0/(4C)`, some `cdfAffine a b` is within `L¹` distance
`(1 + C·2^(1/4))·(δ/√(1-ρ))^(1/4-ε)` of `f`.
-/
theorem robust_gaussian_stability_1_func_route2_paperSharp_final_of_numeric_sub_eps
    (ε0 : ℝ) (hε0 : 0 < ε0)
    (ε : ℝ) (hε : 0 < ε) (hε_lt : ε < (1/4 : ℝ))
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
              (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) *
                (δ / (1 - ρ).sqrt) ^ (1 / 4 - ε : ℝ)) := by
  classical
  obtain ⟨C, hC, hImp⟩ :=
    robust_gaussian_stability_1_func_route2_paperSharp_final_of_numeric (n := n)
      (ε0 := ε0) hε0 (f := f) (hf_meas := hf_meas) (hf_interior := hf_interior)
      (h_mean := h_mean) (ρ := ρ) (hρ := hρ) (δ := δ) (hδ := hδ)
      (h_near_opt := h_near_opt)
  refine ⟨C, hC, ?_⟩
  intro hδ_le hδ1 hpow
  obtain ⟨a, b, hL1⟩ := hImp hδ_le hδ1 hpow
  refine ⟨a, b, ?_⟩

  set r : ℝ := δ / (1 - ρ).sqrt
  have hr0 : 0 < r := by
    have : 0 < (1 - ρ).sqrt := by
      have : 0 < 1 - ρ := by linarith [hρ.2]
      exact Real.sqrt_pos.2 this
    exact div_pos hδ this

  -- If `r ≤ 1`, then `r^(1/4) ≤ r^(1/4 - ε)`. Otherwise use the trivial bound `L¹ ≤ 1`.
  by_cases hr1 : r ≤ 1
  · have hrpow :
        r ^ (1 / 4 : ℝ) ≤ r ^ (1 / 4 - ε : ℝ) :=
      rpow_quarter_le_rpow_quarter_sub_eps_of_le_one (r := r) (ε := ε) hr0 hr1 hε
    have hconst0 : 0 ≤ (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
      have : 0 ≤ C := le_of_lt hC
      have : 0 ≤ C * (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith
    have :
        (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * r ^ (1 / 4 : ℝ) ≤
          (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * r ^ (1 / 4 - ε : ℝ) :=
      mul_le_mul_of_nonneg_left hrpow hconst0
    simpa [r, mul_assoc] using le_trans hL1 this
  · have hr_ge : 1 < r := lt_of_not_ge hr1
    have hconst_ge_one : 1 ≤ (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by
      have : 0 ≤ C * (2 : ℝ) ^ (1 / 4 : ℝ) := by
        have : 0 ≤ C := le_of_lt hC
        positivity
      linarith
    have hrpow_ge_one : 1 ≤ r ^ (1 / 4 - ε : ℝ) := by
      have hexp_nonneg : 0 ≤ (1 / 4 - ε : ℝ) := by linarith [le_of_lt hε_lt]
      have hr_ge1 : 1 ≤ r := le_of_lt hr_ge
      simpa using (Real.one_le_rpow hr_ge1 hexp_nonneg)
    have htriv :
        gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤ 1 := by
      have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
        intro x
        have hx := hf_interior x
        constructor
        · exact le_trans (le_of_lt hε0) hx.1
        · have : 1 - ε0 ≤ (1 : ℝ) := by linarith [le_of_lt hε0]
          exact le_trans hx.2 this
      exact gaussianL1Distance'_le_one_of_range01_cdfAffine
        (n := n) (f := f) hf_range hf_meas a b
    calc
      gaussianL1Distance' n f (cdfAffine (n := n) a b)
          ≤ 1 := htriv
      _ ≤ (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * r ^ (1 / 4 - ε : ℝ) := by
        have hconst0 : 0 ≤ (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) := by positivity
        have :
            (1 : ℝ) ≤ (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * r ^ (1 / 4 - ε : ℝ) := by
          have : (1 : ℝ) * (1 : ℝ) ≤ (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * r ^ (1 / 4 - ε : ℝ) := by
            exact mul_le_mul hconst_ge_one hrpow_ge_one (by norm_num) hconst0
          simpa using this
        exact this
      _ = (1 + C * (2 : ℝ) ^ (1 / 4 : ℝ)) * (δ / (1 - ρ).sqrt) ^ (1 / 4 - ε : ℝ) := by
        simp [r]

end OneFunc

end

end Gaussian.RobustBorell
