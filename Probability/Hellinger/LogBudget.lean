import Probability.Hellinger.PowerMiss

/-!
# Logarithmic sample thresholds

The choice of threshold in the sampled-cover bounds: with `s = log(1/ζ) / N`, the probability
`(1 - s)^N` that `N` independent samples all miss a point of mass at least `s` is at most `ζ`,
provided `s ≤ 1`. Substituting this into
`avg_twoSidedPowerMissMass_le_two_zeta_add_two_card_mul_add_two_sqrt_value_deficit` gives
`avg_twoSidedPowerMissMass_le_logBudget_value_deficit`.
-/

open scoped BigOperators

noncomputable section

namespace Probability
namespace Hellinger

variable {Ω C : Type*}

/-- The sample threshold `s = log(1 / ζ) / N`. -/
def logSampleThreshold (N : ℕ) (ζ : ℝ) : ℝ :=
  Real.log (1 / ζ) / (N : ℝ)

/-- `(1 - s)^N ≤ exp (-s N)` for `s ≤ 1`. -/
theorem one_sub_pow_le_exp_neg_nat_mul {s : ℝ} (hs_le_one : s ≤ 1) (N : ℕ) :
    (1 - s) ^ N ≤ Real.exp (-s * (N : ℝ)) := by
  have hstep : 1 - s ≤ Real.exp (-s) := by
    simpa using Real.one_sub_le_exp_neg s
  have hbase0 : 0 ≤ 1 - s := by linarith
  calc
    (1 - s) ^ N ≤ (Real.exp (-s)) ^ N := by
      exact pow_le_pow_left₀ hbase0 hstep N
    _ = Real.exp (-s * (N : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- The logarithmic sample threshold is nonnegative for `0 < ζ ≤ 1`. -/
theorem logSampleThreshold_nonneg {N : ℕ} {ζ : ℝ}
    (hζ_pos : 0 < ζ) (hζ_le_one : ζ ≤ 1) :
    0 ≤ logSampleThreshold N ζ := by
  unfold logSampleThreshold
  have hone_le : 1 ≤ 1 / ζ := by
    rw [le_div_iff₀ hζ_pos]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (1 / ζ) :=
    Real.log_nonneg hone_le
  exact div_nonneg hlog_nonneg (by positivity)

/-- For `N > 0` and `ζ > 0`, `exp (-s N) = ζ` at `s = log(1/ζ)/N`. -/
theorem exp_neg_logSampleThreshold_mul_nat {N : ℕ} {ζ : ℝ}
    (hN : 0 < N) (hζ_pos : 0 < ζ) :
    Real.exp (-logSampleThreshold N ζ * (N : ℝ)) = ζ := by
  unfold logSampleThreshold
  have hN_ne : (N : ℝ) ≠ 0 := by
    exact_mod_cast hN.ne'
  have hlog_inv : Real.log (1 / ζ) = -Real.log ζ := by
    simp [one_div, Real.log_inv]
  have hexp_arg :
      -(Real.log (1 / ζ) / (N : ℝ)) * (N : ℝ) = Real.log ζ := by
    rw [hlog_inv]
    field_simp [hN_ne]
  rw [hexp_arg, Real.exp_log hζ_pos]

/--
For `N > 0`, `ζ > 0` and `s = logSampleThreshold N ζ ≤ 1`, `(1 - s) ^ N ≤ ζ`. The hypothesis
`s ≤ 1` says the number of samples is large enough: `N ≥ log(1/ζ)`.
-/
theorem logSampleThreshold_power_budget {N : ℕ} {ζ : ℝ}
    (hN : 0 < N) (hζ_pos : 0 < ζ)
    (hthreshold_le_one : logSampleThreshold N ζ ≤ 1) :
    (1 - logSampleThreshold N ζ) ^ N ≤ ζ := by
  have hpow := one_sub_pow_le_exp_neg_nat_mul hthreshold_le_one N
  rw [exp_neg_logSampleThreshold_mul_nat hN hζ_pos] at hpow
  exact hpow

variable [Fintype Ω] [Nonempty Ω] [Fintype C] [DecidableEq C]

/--
Two-sided sampled-cover bound at the threshold `s = log(1/ζ)/N`. For probability masses
`μ ω`, `ν ω` on `C`, with `N > 0`, `0 < ζ ≤ 1`, `s ≤ 1`, `τ < 1` and
`1 - ε ≤ V ≤ τ + (1 - τ) 𝔼_ω[H(μ ω, ν ω)]`, the average of `twoSidedPowerMissMass N (μ ω) (ν ω)`
is at most `2ζ + 2 |C| s + 2 √(2 ε / (1 - τ))`.
-/
theorem avg_twoSidedPowerMissMass_le_logBudget_value_deficit
    (N : ℕ) (μ ν : Ω → C → ℝ) {ζ V τ ε : ℝ}
    (hN : 0 < N)
    (hζ_pos : 0 < ζ)
    (hζ_le_one : ζ ≤ 1)
    (hthreshold_le_one : logSampleThreshold N ζ ≤ 1)
    (hμ_nonneg : ∀ ω c, 0 ≤ μ ω c)
    (hν_nonneg : ∀ ω c, 0 ≤ ν ω c)
    (hμ_sum : ∀ ω, ∑ c : C, μ ω c = 1)
    (hν_sum : ∀ ω, ∑ c : C, ν ω c = 1)
    (hτ : τ < 1)
    (hV_lower : 1 - ε ≤ V)
    (hV_upper :
      V ≤ τ + (1 - τ) * Probability.avg
        (fun ω : Ω => hellingerOverlap (μ ω) (ν ω))) :
    Probability.avg (fun ω : Ω =>
        twoSidedPowerMissMass N (μ ω) (ν ω)) ≤
      2 * ζ + 2 * (Fintype.card C : ℝ) * logSampleThreshold N ζ
        + 2 * Real.sqrt (2 * (ε / (1 - τ))) := by
  have hs : 0 ≤ logSampleThreshold N ζ :=
    logSampleThreshold_nonneg hζ_pos hζ_le_one
  have hpow : (1 - logSampleThreshold N ζ) ^ N ≤ ζ :=
    logSampleThreshold_power_budget hN hζ_pos hthreshold_le_one
  exact avg_twoSidedPowerMissMass_le_two_zeta_add_two_card_mul_add_two_sqrt_value_deficit
    N μ ν hs hμ_nonneg hν_nonneg hμ_sum hν_sum hζ_pos.le hpow
    hτ hV_lower hV_upper

end Hellinger
end Probability

end
