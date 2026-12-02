import Gaussian.RobustBorell.PaperMoment.SetWitness.Defs

/-!
# Monotonicity of the `K_min` quantities

The lower bound `K_min` is monotone in the variance bound `Vmin`, and the deficit parameter
`section6_paperMomentDeltaPrimeKmin` is monotone in `η`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

lemma section6_K_paperMoment_simplified_lower_le_of_Vmin_le
    {ρ r tLeft Vmin Vmin' : ℝ}
    (hρ : 0 ≤ ρ)
    (htLeft : 0 < tLeft)
    (hVmin_nonneg : 0 ≤ Vmin)
    (hVmin_le : Vmin ≤ Vmin') :
    section6_K_paperMoment_simplified_lower ρ r tLeft Vmin ≤
      section6_K_paperMoment_simplified_lower ρ r tLeft Vmin' := by
  have hconst_nonneg :
      0 ≤ ρ / (2 * Real.pi * Real.sqrt (1 - ρ ^ 2)) := by
    have hden_nonneg : 0 ≤ 2 * Real.pi * Real.sqrt (1 - ρ ^ 2) := by
      have : 0 ≤ Real.sqrt (1 - ρ ^ 2) := Real.sqrt_nonneg _
      nlinarith [Real.pi_pos, this]
    exact div_nonneg hρ hden_nonneg
  have hsqrt6_nonneg : 0 ≤ (Real.sqrt 6 : ℝ) ^ (-(1 - r) / r) := by
    exact Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hexp_nonneg : 0 ≤ section6_paperMomentExponentUpper ρ tLeft := by
    have hkt_pos : 0 < k_t tLeft := k_t_pos tLeft htLeft
    have h1k_nonneg : 0 ≤ (1 + k_t tLeft : ℝ) := by linarith
    have hfrac_nonneg : 0 ≤ (6 / (1 + ρ) : ℝ) := by
      have hden_pos : 0 < (1 + ρ : ℝ) := by linarith [hρ]
      exact div_nonneg (by norm_num) hden_pos.le
    unfold section6_paperMomentExponentUpper
    exact mul_nonneg (sq_nonneg _) hfrac_nonneg
  have hbase_nonneg : 0 ≤ c * Vmin := by
    exact mul_nonneg reverseHolderConst_pos.le hVmin_nonneg
  have hbase_le : c * Vmin ≤ c * Vmin' := by
    exact mul_le_mul_of_nonneg_left hVmin_le reverseHolderConst_pos.le
  have hpow_le :
      (c * Vmin) ^ (section6_paperMomentExponentUpper ρ tLeft) ≤
        (c * Vmin') ^ (section6_paperMomentExponentUpper ρ tLeft) := by
    exact Real.rpow_le_rpow hbase_nonneg hbase_le hexp_nonneg
  unfold section6_K_paperMoment_simplified_lower
  have hinner :
      (Real.sqrt 6) ^ (-(1 - r) / r) * (c * Vmin) ^ section6_paperMomentExponentUpper ρ tLeft ≤
        (Real.sqrt 6) ^ (-(1 - r) / r) * (c * Vmin') ^ section6_paperMomentExponentUpper ρ tLeft := by
    exact mul_le_mul_of_nonneg_left hpow_le hsqrt6_nonneg
  have := mul_le_mul_of_nonneg_left hinner hconst_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using this

lemma section6_paperMomentDeltaPrimeKmin_le_of_eta_le
    {ρ r tLeft η η' Δ : ℝ}
    (hρ : 0 < ρ ∧ ρ < 1)
    (hr0 : 0 < r)
    (htLeft : 0 < tLeft)
    (hη_le : η ≤ η')
    (hη'_lt_half : η' < (1 / 2 : ℝ))
    (hΔ_nonneg : 0 ≤ Δ) :
    section6_paperMomentDeltaPrimeKmin ρ r tLeft η Δ ≤
      section6_paperMomentDeltaPrimeKmin ρ r tLeft η' Δ := by
  have hη_lt_half : η < (1 / 2 : ℝ) := lt_of_le_of_lt hη_le hη'_lt_half
  have hsub_le : (1 / 2 : ℝ) - η' ≤ (1 / 2 : ℝ) - η := by linarith
  have hsub'_nonneg : 0 ≤ (1 / 2 : ℝ) - η' := by linarith [hη'_lt_half.le]
  have hsub_nonneg : 0 ≤ (1 / 2 : ℝ) - η := by linarith [hη_lt_half.le]
  have hVmin_le :
      (((1 / 2 : ℝ) - η') ^ 2) ≤ (((1 / 2 : ℝ) - η) ^ 2) := by
    -- `0 ≤ a ≤ b` implies `a^2 ≤ b^2`.
    have hmul :
        ((1 / 2 : ℝ) - η') * ((1 / 2 : ℝ) - η') ≤
          ((1 / 2 : ℝ) - η) * ((1 / 2 : ℝ) - η) := by
      exact mul_le_mul hsub_le hsub_le hsub'_nonneg hsub_nonneg
    simpa [pow_two] using hmul
  have hK_le :
      section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η') ^ 2) ≤
        section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η) ^ 2) := by
    have hV_nonneg : 0 ≤ (((1 / 2 : ℝ) - η') ^ 2) := by exact sq_nonneg _
    exact section6_K_paperMoment_simplified_lower_le_of_Vmin_le
      (ρ := ρ) (r := r) (tLeft := tLeft)
      (Vmin := (((1 / 2 : ℝ) - η') ^ 2)) (Vmin' := (((1 / 2 : ℝ) - η) ^ 2))
      (hρ := hρ.1.le) (htLeft := htLeft)
      (hVmin_nonneg := hV_nonneg) (hVmin_le := hVmin_le)
  have hK_pos :
      0 < section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η') ^ 2) := by
    have hV_pos : 0 < (((1 / 2 : ℝ) - η') ^ 2) := by
      have : 0 < (1 / 2 : ℝ) - η' := by linarith
      exact sq_pos_of_pos this
    exact section6_K_paperMoment_simplified_lower_pos (ρ := ρ) (r := r) (tLeft := tLeft)
      (Vmin := (((1 / 2 : ℝ) - η') ^ 2)) hρ hV_pos
  have hdiv_le :
      Δ / section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η) ^ 2) ≤
        Δ / section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η') ^ 2) := by
    exact div_le_div_of_nonneg_left hΔ_nonneg hK_pos hK_le
  -- Apply monotonicity of `Real.rpow` with exponent `r > 0`.
  unfold section6_paperMomentDeltaPrimeKmin
  have hbase_nonneg :
      0 ≤ Δ / section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η) ^ 2) := by
    have hden_pos :
        0 < section6_K_paperMoment_simplified_lower ρ r tLeft (((1 / 2 : ℝ) - η) ^ 2) := by
      have hV_pos : 0 < (((1 / 2 : ℝ) - η) ^ 2) := by
        have : 0 < (1 / 2 : ℝ) - η := by linarith
        exact sq_pos_of_pos this
      exact section6_K_paperMoment_simplified_lower_pos (ρ := ρ) (r := r) (tLeft := tLeft)
        (Vmin := (((1 / 2 : ℝ) - η) ^ 2)) hρ hV_pos
    exact div_nonneg hΔ_nonneg hden_pos.le
  have hr_nonneg : 0 ≤ r := hr0.le
  exact Real.rpow_le_rpow hbase_nonneg hdiv_le hr_nonneg

end

end Gaussian.RobustBorell
