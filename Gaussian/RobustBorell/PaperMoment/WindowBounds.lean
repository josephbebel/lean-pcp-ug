import Gaussian.RobustBorell.PaperMoment.SetWitness.Uniform

/-!
# Closed forms and bounds for `β`, `r` and the time-reversal factor

Elementary facts about the Section 6 parameters of Mossel–Neeman, *Robust optimality of Gaussian
noise stability*, as functions of the correlation `θ`: `e^{2t₀} - 1 = 1/θ² - 1` at
`t₀ = -log θ`, so the factor `(e^{2t₀} - 1)^{1/4}` is antitone in `θ`; the closed forms
`β = (1 - ρ²) / (6ρ²)` and `r = β / (1 + β) = (1 - ρ²) / (1 + 5ρ²)`; `0 < r < 1`; and
`1 - 4ε ≤ r` when `ρ² ≤ 2ε / (3 - 10ε)`. They are used to make the constant `C(ε)` of the final
theorem uniform over the window `θ ∈ [sin(ε/2), sin ε]`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

lemma exp_two_neglog_sub_one_eq_one_div_sq_sub_one
    {θ : ℝ} (hθ : 0 < θ) :
    Real.exp (2 * (-Real.log θ)) - 1 = (1 / θ ^ 2) - 1 := by
  have hexp_neglog : Real.exp (-Real.log θ) = 1 / θ := by
    simp [Real.exp_neg, Real.exp_log hθ]
  have htwo : (2 * (-Real.log θ) : ℝ) = (-Real.log θ) + (-Real.log θ) := by ring
  have hθ_ne : (θ : ℝ) ≠ 0 := ne_of_gt hθ
  calc
    Real.exp (2 * (-Real.log θ)) - 1
        = Real.exp ((-Real.log θ) + (-Real.log θ)) - 1 := by simp [htwo]
    _ = (Real.exp (-Real.log θ) * Real.exp (-Real.log θ)) - 1 := by
          simp [Real.exp_add]
    _ = ((1 / θ) * (1 / θ)) - 1 := by simp [hexp_neglog]
    _ = (1 / θ ^ 2) - 1 := by
          have : ((1 / θ) * (1 / θ) : ℝ) = 1 / θ ^ 2 := by
            field_simp [hθ_ne, pow_two]
          simpa [this]

lemma timeRev_base_le_of_ge
    {θ θMin : ℝ} (hθMin : 0 < θMin) (hθ : θMin ≤ θ) :
    Real.exp (2 * (-Real.log θ)) - 1 ≤ Real.exp (2 * (-Real.log θMin)) - 1 := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le hθMin hθ
  have hform :
      Real.exp (2 * (-Real.log θ)) - 1 = (1 / θ ^ 2) - 1 :=
    exp_two_neglog_sub_one_eq_one_div_sq_sub_one (hθ := hθ_pos)
  have hformMin :
      Real.exp (2 * (-Real.log θMin)) - 1 = (1 / θMin ^ 2) - 1 :=
    exp_two_neglog_sub_one_eq_one_div_sq_sub_one (hθ := hθMin)
  -- `θMin ≤ θ` implies `1/θ^2 ≤ 1/θMin^2`.
  have hinv : (1 / θ ^ 2 : ℝ) ≤ (1 / θMin ^ 2 : ℝ) := by
    have hsq_le : (θMin ^ 2 : ℝ) ≤ θ ^ 2 := by
      nlinarith [hθ]
    have hsq_pos : 0 < (θMin ^ 2 : ℝ) := pow_pos hθMin 2
    exact (one_div_le_one_div_of_le hsq_pos hsq_le)
  linarith [hform, hformMin, hinv]

/-- For `0 < θMin ≤ θ < 1`, `(e^{2(-log θ)} - 1)^{1/4} ≤ (e^{2(-log θMin)} - 1)^{1/4}`. -/
lemma timeRev_factor_rpow_quarter_le_of_ge
    {θ θMin : ℝ} (hθMin : 0 < θMin)
    (hθ : θMin ≤ θ) (hθ1 : θ < 1) :
    (Real.exp (2 * (-Real.log θ)) - 1) ^ ((1 : ℝ) / 4) ≤
      (Real.exp (2 * (-Real.log θMin)) - 1) ^ ((1 : ℝ) / 4) := by
  have hbase_le :
      Real.exp (2 * (-Real.log θ)) - 1 ≤ Real.exp (2 * (-Real.log θMin)) - 1 :=
    timeRev_base_le_of_ge (hθMin := hθMin) hθ
  have hθ_pos : 0 < θ := lt_of_lt_of_le hθMin hθ
  have hbase_nonneg : 0 ≤ Real.exp (2 * (-Real.log θ)) - 1 := by
    -- Use the closed form and `θ < 1`.
    have hform := exp_two_neglog_sub_one_eq_one_div_sq_sub_one (hθ := hθ_pos)
    have hθsq_pos : 0 < (θ ^ 2 : ℝ) := pow_pos hθ_pos 2
    have hθsq_lt : (θ ^ 2 : ℝ) < 1 := by
      have : (θ : ℝ) < 1 := hθ1
      nlinarith
    have hone_lt : (1 : ℝ) < (1 / θ ^ 2 : ℝ) := by
      -- `1 < 1/θ^2 ↔ θ^2 < 1` for `θ^2 > 0`.
      have := (one_lt_div hθsq_pos).2 hθsq_lt
      simpa using this
    have : 0 ≤ (1 / θ ^ 2 : ℝ) - 1 := by linarith
    linarith [hform]
  have hexp_nonneg : 0 ≤ ((1 : ℝ) / 4) := by norm_num
  exact Real.rpow_le_rpow hbase_nonneg hbase_le hexp_nonneg

lemma paperBeta_eq_one_sub_sq_div_six_sq
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    section6_paperBeta ρ = (1 - ρ ^ 2) / (6 * ρ ^ 2) :=
  section6_paperBeta_baseTime_eq (hρ := hρ) (hρ1 := hρ1)

/-- For `0 < ρ < 1`, `r = β / (1 + β) = (1 - ρ²) / (1 + 5ρ²)`. -/
lemma paperR_eq_one_sub_sq_div_one_add_five_sq
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    section6_paperR ρ = (1 - ρ ^ 2) / (1 + 5 * ρ ^ 2) := by
  have hβ :
      section6_paperBeta ρ = (1 - ρ ^ 2) / (6 * ρ ^ 2) :=
    paperBeta_eq_one_sub_sq_div_six_sq (hρ := hρ) (hρ1 := hρ1)
  unfold section6_paperR
  -- `β/(1+β)` with `β = (1-ρ^2)/(6ρ^2)` simplifies to `(1-ρ^2)/(1+5ρ^2)`.
  have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ
  set d : ℝ := 6 * ρ ^ 2
  have hd_ne : (d : ℝ) ≠ 0 := by
    have : (ρ ^ 2 : ℝ) ≠ 0 := by
      have : (ρ : ℝ) ≠ 0 := hρ_ne
      exact pow_ne_zero 2 this
    simp [d, this]
  calc
    section6_paperBeta ρ / (1 + section6_paperBeta ρ)
        = ((1 - ρ ^ 2) / d) / (1 + (1 - ρ ^ 2) / d) := by
            simp [hβ, d]
    _ = ((1 - ρ ^ 2) / d) / ((d + (1 - ρ ^ 2)) / d) := by
          field_simp [hd_ne]
    _ = (1 - ρ ^ 2) / (d + (1 - ρ ^ 2)) := by
          field_simp [hd_ne]
    _ = (1 - ρ ^ 2) / (1 + 5 * ρ ^ 2) := by
          have hd' : d + (1 - ρ ^ 2) = (1 + 5 * ρ ^ 2) := by
            simp [d]
            ring
          simp [hd']

lemma paperR_pos
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 < section6_paperR ρ := by
  have hR :
      section6_paperR ρ = (1 - ρ ^ 2) / (1 + 5 * ρ ^ 2) :=
    paperR_eq_one_sub_sq_div_one_add_five_sq (hρ := hρ) (hρ1 := hρ1)
  have hnum : 0 < 1 - ρ ^ 2 := by nlinarith
  have hden : 0 < 1 + 5 * ρ ^ 2 := by nlinarith
  simpa [hR] using div_pos hnum hden

lemma paperR_lt_one
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    section6_paperR ρ < 1 := by
  have hR :
      section6_paperR ρ = (1 - ρ ^ 2) / (1 + 5 * ρ ^ 2) :=
    paperR_eq_one_sub_sq_div_one_add_five_sq (hρ := hρ) (hρ1 := hρ1)
  have hden : 0 < 1 + 5 * ρ ^ 2 := by nlinarith
  have hineq : (1 - ρ ^ 2) < (1 + 5 * ρ ^ 2) := by nlinarith
  have : (1 - ρ ^ 2) / (1 + 5 * ρ ^ 2) < 1 := by
    exact (div_lt_one hden).2 hineq
  simpa [hR] using this

/-- If `ε < 1/4`, `0 < ρ < 1` and `ρ² ≤ 2ε / (3 - 10ε)`, then `1 - 4ε ≤ r(ρ)`. -/
lemma paperR_ge_one_sub_four_eps_of_sq_le
    {ε ρ : ℝ} (hε_lt : ε < (1 / 4 : ℝ))
    (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hρsq : ρ ^ 2 ≤ (2 * ε) / (3 - 10 * ε)) :
    1 - 4 * ε ≤ section6_paperR ρ := by
  have hden_pos : 0 < 3 - 10 * ε := by nlinarith
  have hR :
      section6_paperR ρ = (1 - ρ ^ 2) / (1 + 5 * ρ ^ 2) :=
    paperR_eq_one_sub_sq_div_one_add_five_sq (hρ := hρ) (hρ1 := hρ1)
  have hineq :
      (1 - 4 * ε) ≤ (1 - ρ ^ 2) / (1 + 5 * ρ ^ 2) := by
    have hden : 0 < 1 + 5 * ρ ^ 2 := by nlinarith
    have hmul :
        (1 - 4 * ε) * (1 + 5 * ρ ^ 2) ≤ (1 - ρ ^ 2) := by
      -- With `u = ρ²`: `(1 - 4ε)(1 + 5u) ≤ 1 - u ↔ u(6 - 20ε) ≤ 4ε`.
      have h6 : 0 < 6 - 20 * ε := by nlinarith
      have hmain : ρ ^ 2 * (6 - 20 * ε) ≤ 4 * ε := by
        have hmul_le :
            ρ ^ 2 * (6 - 20 * ε) ≤ ((2 * ε) / (3 - 10 * ε)) * (6 - 20 * ε) := by
          exact mul_le_mul_of_nonneg_right hρsq (by linarith)
        -- Simplify RHS: `(2ε)/(3-10ε) * (6-20ε) = 4ε`.
        have hsimp :
            ((2 * ε) / (3 - 10 * ε)) * (6 - 20 * ε) = 4 * ε := by
          have hden_ne : (3 - 10 * ε : ℝ) ≠ 0 := ne_of_gt hden_pos
          have hrew : (6 - 20 * ε : ℝ) = 2 * (3 - 10 * ε) := by ring
          have hcancel :
              ((2 * ε) / (3 - 10 * ε)) * (3 - 10 * ε) = (2 * ε) := by
            calc
              ((2 * ε) / (3 - 10 * ε)) * (3 - 10 * ε)
                  = (2 * ε) * (3 - 10 * ε) / (3 - 10 * ε) := by
                      simp [div_mul_eq_mul_div]
              _ = (2 * ε) := by
                    simp [hden_ne]
          calc
            ((2 * ε) / (3 - 10 * ε)) * (6 - 20 * ε)
                = ((2 * ε) / (3 - 10 * ε)) * (2 * (3 - 10 * ε)) := by simp [hrew]
            _ = 2 * (((2 * ε) / (3 - 10 * ε)) * (3 - 10 * ε)) := by ring
            _ = 2 * (2 * ε) := by simp [hcancel]
            _ = 4 * ε := by ring
        simpa [hsimp] using hmul_le
      have : (1 - 4 * ε) * (1 + 5 * ρ ^ 2) - (1 - ρ ^ 2) ≤ 0 := by
        have : (1 - 4 * ε) * (1 + 5 * ρ ^ 2) - (1 - ρ ^ 2) =
            (ρ ^ 2) * (6 - 20 * ε) - 4 * ε := by ring
        rw [this]
        linarith
      linarith
    exact (le_div_iff₀ hden).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul)
  simpa [hR] using hineq

end BorellTexUniform

end

end Gaussian.RobustBorell
