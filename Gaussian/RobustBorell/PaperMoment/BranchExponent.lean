import Gaussian.RobustBorell.PaperMoment.BranchWindowFacts

/-!
# The variance exponent at the base time

For `0 < θ ≤ 1/4`, the exponent `section6_paperMomentExponentUpper θ t₀` of the variance factor in
`K(t)`, at the base time `t₀ = -log θ`, is at most `24`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

namespace BorellTexUniform

namespace WitnessPower

/-- At the base time `t₀ = -log θ`, with `0 < θ ≤ 1/4`, the variance exponent
`(1 + k_{t₀})² · 6 / (1 + θ)` is at most `24`. The proof uses `k_{t₀} = θ / √(1 - θ²) ≤ 1/2`. -/
lemma paperMomentExponentUpper_baseTime_le_twentyFour
    {θ : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ (1 / 4 : ℝ)) :
    section6_paperMomentExponentUpper θ (section6_paperBaseTime θ) ≤ (24 : ℝ) := by
  have hθ1 : θ < 1 := by linarith [hθ_le]
  have hk :
      k_t (section6_paperBaseTime θ) = θ / Real.sqrt (1 - θ ^ 2) :=
    BorellTexUniform.k_t_baseTime_eq_div_sqrt_one_sub_sq (ρ := θ) hθ hθ1
  have hsqrt_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt (1 - θ ^ 2) := by
    have hden_nonneg : (0 : ℝ) ≤ 1 - θ ^ 2 := by nlinarith
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ 1 - θ ^ 2 := by
      have : θ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have h := (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)) hden_nonneg).2 hsq
    simpa using h
  have hkt_le_half : k_t (section6_paperBaseTime θ) ≤ (1 / 2 : ℝ) := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - θ ^ 2) := by
      have hden_nonneg : (0 : ℝ) ≤ 1 - θ ^ 2 := by nlinarith
      exact Real.sqrt_nonneg _
    have hstep1 :
        θ / Real.sqrt (1 - θ ^ 2) ≤ (1 / 4 : ℝ) / Real.sqrt (1 - θ ^ 2) := by
      exact div_le_div_of_nonneg_right hθ_le hsqrt_nonneg
    have hstep2 :
        (1 / 4 : ℝ) / Real.sqrt (1 - θ ^ 2) ≤ (1 / 4 : ℝ) / (1 / 2 : ℝ) := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge_half
    have : θ / Real.sqrt (1 - θ ^ 2) ≤ (1 / 4 : ℝ) / (1 / 2 : ℝ) :=
      le_trans hstep1 hstep2
    have hconst_le : ((1 / 4 : ℝ) / (1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) := by
      norm_num
    have hineq : θ / Real.sqrt (1 - θ ^ 2) ≤ (1 / 2 : ℝ) :=
      le_trans this hconst_le
    rw [hk]
    exact hineq
  have h1k_sq_le : ((1 + k_t (section6_paperBaseTime θ)) ^ 2 : ℝ) ≤ (9 / 4 : ℝ) := by
    have h1k_le : (1 + k_t (section6_paperBaseTime θ) : ℝ) ≤ (3 / 2 : ℝ) := by linarith
    have h1k_nonneg : (0 : ℝ) ≤ 1 + k_t (section6_paperBaseTime θ) := by
      have hkt_nonneg : (0 : ℝ) ≤ k_t (section6_paperBaseTime θ) := by
        have hden_nonneg : (0 : ℝ) ≤ 1 - θ ^ 2 := by nlinarith
        have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt (1 - θ ^ 2) := Real.sqrt_nonneg _
        have : 0 ≤ θ / Real.sqrt (1 - θ ^ 2) := by
          exact div_nonneg hθ.le hsqrt_nonneg
        simpa [hk] using this
      linarith
    nlinarith
  have h6_div_le : (6 / (1 + θ) : ℝ) ≤ 6 := by
    have : (1 : ℝ) ≤ 1 + θ := by linarith [hθ.le]
    exact div_le_self (by norm_num) this
  unfold section6_paperMomentExponentUpper
  nlinarith [h1k_sq_le, h6_div_le]

end WitnessPower

end BorellTexUniform

end

end Gaussian.RobustBorell
