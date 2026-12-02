import Gaussian.Calculus.Arithmetic
import Gaussian.RobustBorell.PaperMoment.DeltaPrimeFacts

/-!
# Bounds on `Eclose` on the correlation window

For `0 < θ ≤ 1/4`, the base-time factor satisfies `k_{t₀} ≤ 1/2` at `t₀ = -log θ`, and in the
set case `η = 0` the Section 6 approximation error `Eclose` of Mossel–Neeman, *Robust optimality
of Gaussian noise stability*, at any later time is at most `√δ'`. These bounds are used for the
same-time witness.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

namespace BorellTexUniform

namespace WitnessPower

lemma k_t_baseTime_le_half_of_theta_le_quarter
    {θ : ℝ} (hθ : 0 < θ) (hθ_le : θ ≤ (1 / 4 : ℝ)) :
    k_t (section6_paperBaseTime θ) ≤ (1 / 2 : ℝ) := by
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
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - θ ^ 2) := Real.sqrt_nonneg _
  have hstep1 :
      θ / Real.sqrt (1 - θ ^ 2) ≤ (1 / 4 : ℝ) / Real.sqrt (1 - θ ^ 2) := by
    exact div_le_div_of_nonneg_right hθ_le hsqrt_nonneg
  have hstep2 :
      (1 / 4 : ℝ) / Real.sqrt (1 - θ ^ 2) ≤ (1 / 4 : ℝ) / (1 / 2 : ℝ) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_ge_half
  have hconst_le : ((1 / 4 : ℝ) / (1 / 2 : ℝ)) ≤ (1 / 2 : ℝ) := by norm_num
  have hineq :
      θ / Real.sqrt (1 - θ ^ 2) ≤ (1 / 2 : ℝ) :=
    le_trans (le_trans hstep1 hstep2) hconst_le
  simpa [hk] using hineq

/-- In the set case `η = 0`, for `0 < θ ≤ 1/4`, `t₀ > -log θ` and `X ≥ 0`, the error
`Eclose` at time `t₀` with `r = r(θ)` and `δ' = section6_paperMomentDeltaPrimeKmin ...` is at most
`√δ'`: each of the factors `(2π)^{-1/2}`, `√(1/(4(1-θ)))` and `((2 k_{t₀})²)^{1-r}` is at
most `1`. -/
lemma section6_paperMomentEclose_le_sqrt_deltaPrime_of_mem_thetaWindow
    {ε θ t₀ X : ℝ}
    (hε : 0 < ε) (hε_lt : ε < (1 / 4 : ℝ))
    (hθ_pos : 0 < θ) (hθ1 : θ < 1)
    (hθ_le_quarter : θ ≤ (1 / 4 : ℝ))
    (ht₀_left : section6_paperBaseTime θ < t₀)
    (hX0 : 0 ≤ X) :
    section6_paperMomentEclose (η := 0) (ρ := θ) (t := t₀) (r := section6_paperR θ)
        (section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ) 0
          (section6_paperDelta ε θ X 0)) ≤
      Real.sqrt
        (section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ) 0
          (section6_paperDelta ε θ X 0)) := by
  unfold section6_paperMomentEclose
  simp only [Real.sqrt_zero, zero_add]
  have hInv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_sqrt_two_pi_le_one
  have hsqrt_le_one :
      Real.sqrt (1 / (4 * (1 - θ))) ≤ 1 := by
    have hden_ge : (1 : ℝ) ≤ 4 * (1 - θ) := by nlinarith [hθ_le_quarter]
    have harg_le_one : (1 / (4 * (1 - θ)) : ℝ) ≤ 1 := by
      have : (1 : ℝ) / (4 * (1 - θ)) ≤ 1 / 1 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hden_ge
      simpa using this
    have : Real.sqrt (1 / (4 * (1 - θ))) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt harg_le_one
    simpa using this
  have hmul_le :
      Real.sqrt (((((2 * k_t t₀) ^ 2) ^ (1 - section6_paperR θ)) *
          section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ) 0
            (section6_paperDelta ε θ X 0))) ≤
        Real.sqrt
          (section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ) 0
            (section6_paperDelta ε θ X 0)) := by
    have hkBase_pos : 0 < section6_paperBaseTime θ := baseTime_pos_of_theta hθ_pos hθ1
    have ht0_pos : 0 < t₀ := lt_trans hkBase_pos ht₀_left
    have hk_le : k_t t₀ ≤ k_t (section6_paperBaseTime θ) := by
      have ht_mem : t₀ ∈ Set.Ioi (0 : ℝ) := by simpa [Set.mem_Ioi] using ht0_pos
      have htBase_mem : section6_paperBaseTime θ ∈ Set.Ioi (0 : ℝ) := by
        simpa [Set.mem_Ioi] using hkBase_pos
      exact k_t_antitoneOn_Ioi htBase_mem ht_mem (le_of_lt ht₀_left)
    have hkBase_le_half : k_t (section6_paperBaseTime θ) ≤ (1 / 2 : ℝ) :=
      k_t_baseTime_le_half_of_theta_le_quarter hθ_pos hθ_le_quarter
    have hk_le_half : k_t t₀ ≤ (1 / 2 : ℝ) := le_trans hk_le hkBase_le_half
    have h2k_le_one : (2 * k_t t₀ : ℝ) ≤ 1 := by nlinarith
    have h2k_nonneg : (0 : ℝ) ≤ 2 * k_t t₀ := by
      have hk0 : 0 ≤ k_t t₀ := k_t_nonneg t₀ (le_of_lt ht0_pos)
      nlinarith
    have hsq_le_one : ((2 * k_t t₀) ^ 2 : ℝ) ≤ 1 := by nlinarith [h2k_le_one, h2k_nonneg]
    have hpow_le_one :
        (((2 * k_t t₀) ^ 2) ^ (1 - section6_paperR θ) : ℝ) ≤ 1 := by
      have hx0 : 0 ≤ ((2 * k_t t₀) ^ 2 : ℝ) := by positivity
      have hr1 : section6_paperR θ < 1 :=
        BorellTexUniform.paperR_lt_one (ρ := θ) hθ_pos hθ1
      have ha0 : 0 ≤ (1 - section6_paperR θ : ℝ) := by linarith [hr1.le]
      simpa using Real.rpow_le_one hx0 hsq_le_one ha0
    have hδPrime_nonneg :
        0 ≤ section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ) 0
            (section6_paperDelta ε θ X 0) :=
      section6_paperMomentDeltaPrimeKmin_nonneg (ε := ε) (θ := θ) (X := X)
        (r := section6_paperR θ) hε hθ_pos hθ1 hX0
    have hmain :
        (((2 * k_t t₀) ^ 2) ^ (1 - section6_paperR θ)) *
            section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ) 0
              (section6_paperDelta ε θ X 0) ≤
          1 *
            section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ) 0
              (section6_paperDelta ε θ X 0) := by
      exact mul_le_mul_of_nonneg_right hpow_le_one hδPrime_nonneg
    have := Real.sqrt_le_sqrt hmain
    simpa [one_mul, mul_assoc] using this
  have hcoeff_le_one :
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (1 / (4 * (1 - θ))) : ℝ) ≤ 1 := by
    have :
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (1 / (4 * (1 - θ))) ≤ (1 : ℝ) * 1 := by
      exact mul_le_mul hInv_le hsqrt_le_one (Real.sqrt_nonneg _) (by norm_num)
    simpa using this
  have hsqrt_nonneg :
      (0 : ℝ) ≤
        Real.sqrt
          ((((2 * k_t t₀) ^ 2) ^ (1 - section6_paperR θ)) *
            section6_paperMomentDeltaPrimeKmin θ (section6_paperR θ) (section6_paperBaseTime θ) 0
              (section6_paperDelta ε θ X 0)) :=
    Real.sqrt_nonneg _
  have hmain := mul_le_mul hcoeff_le_one hmul_le hsqrt_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmain

end WitnessPower

end BorellTexUniform

end

end Gaussian.RobustBorell
