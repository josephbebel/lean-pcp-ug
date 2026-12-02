import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Sharp

/-!
# Time reversal: the halfspace time-shift bound in `rexp` form

Restatements of the quantitative halfspace time-shift bound
`l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le` (module
`Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Sharp`): for a halfspace
`H = {x | ⟪a, x⟫ ≥ b}` with `‖a‖ = 1`, the `L²` distance between `P_t 1_H` and `P_{t+s} 1_H`
is at most an explicit constant `C(t, b)` times `|s|`, for `|s| ≤ min (t/2) (1/2)`. The file also
gives the existential form `norm_noise_sens_halfspace_timeShift`, with `C` uniform in `a`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

/-!
## Restatements

The bound is stated with `rexp` (the notation for `Real.exp`).
-/

/-- For a unit normal `a`, `t > 0` and `|s| ≤ t/2`, `|s| ≤ 1/2`, the `L²` distance between
`P_t 1_H` and `P_{t+s} 1_H` for the halfspace `H = {x | ⟪a, x⟫ ≥ b}` is at most
`(2π)^{-1/2} (2e^{2t}/(e^t - 1)^{3/2} + 2|b|/(1 - e^{-t})^{3/2}) |s|`. This is
`l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le` written with `rexp`. -/
theorem l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp
    (a : Fin n → ℝ) (ha_norm : ∑ i, (a i) ^ 2 = 1)
    (b t s : ℝ) (ht : 0 < t)
    (hs_time : |s| ≤ t / 2) (hs_small : |s| ≤ 1 / 2) :
    l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
      (ornsteinUhlenbeck' n (t + s) (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ *
          ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
            |b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s| :=
  l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le (n := n) a ha_norm b t s ht hs_time hs_small

/-- The same bound with the two smallness hypotheses combined into `|s| ≤ min (t/2) (1/2)`. -/
theorem l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp_min
    (a : Fin n → ℝ) (ha_norm : ∑ i, (a i) ^ 2 = 1)
    (b t s : ℝ) (ht : 0 < t)
    (hs : |s| ≤ min (t / 2) (1 / 2)) :
    l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
      (ornsteinUhlenbeck' n (t + s) (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
      ((Real.sqrt (2 * Real.pi))⁻¹ *
          ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
            |b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s| := by
  have hs_time : |s| ≤ t / 2 := le_trans hs (min_le_left _ _)
  have hs_small : |s| ≤ 1 / 2 := le_trans hs (min_le_right _ _)
  exact l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp (n := n)
    a ha_norm b t s ht hs_time hs_small

/--
Existential form of the halfspace time-shift bound: for `t > 0` and every threshold `b` there is
`C ≥ 0` such that, for every unit normal `a` and every `s` with `|s| ≤ t/2` and `|s| ≤ 1/2`, the
`L²` distance between `P_t 1_H` and `P_{t+s} 1_H` (with `H = {x | ⟪a, x⟫ ≥ b}`) is at most
`C * |s|`.
-/
theorem norm_noise_sens_halfspace_timeShift
    (t : ℝ) (ht : 0 < t) :
    ∀ (b : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : Fin n → ℝ) (_ha_norm : ∑ i, (a i) ^ 2 = 1) (s : ℝ),
        |s| ≤ t / 2 →
        |s| ≤ 1 / 2 →
        l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))
          (ornsteinUhlenbeck' n (t + s) (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤
          C * |s| := by
  intro b
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ *
      ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
        |b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ))), ?_, ?_⟩
  · -- `C ≥ 0`, since `e^t - 1 > 0` and `1 - e^{-t} > 0` for `t > 0`
    have h1 : 0 < rexp t - 1 := by
      have : 1 < rexp t := Real.one_lt_exp_iff.2 ht
      linarith
    have h2 : 0 < 1 - rexp (-t) := by
      have : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
      linarith
    positivity
  · intro a ha_norm s hs_time hs_small
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp (n := n)
        a ha_norm b t s ht hs_time hs_small)

end Gaussian.RobustBorell
