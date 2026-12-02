import Gaussian.RobustBorell.TimeReversal.Synchronize
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.PaperSharp
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Halfspace

/-!
# Time reversal: synchronization with the halfspace time-shift bound

Corollaries of `Gaussian.RobustBorell.time_reversal_synchronize` that supply its `h_noise`
hypothesis for a halfspace `B` from the quantitative bound
`‖P_t 1_B - P_{t+s} 1_B‖₂ ≤ C(t,b) |s|` (for `|s| ≤ min (t/2) (1/2)`): for a unit normal via
`l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp_min`, and for any nonzero normal via
`l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_of_nonzero`, with `b` replaced by the
normalized threshold `halfspaceThreshold a b = b/‖a‖`.

The closeness `‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ ε₁` is a hypothesis of both corollaries.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/--
Synchronization followed by time reversal for a normalized halfspace
`B = {x | ⟨a,x⟩ ≥ b}` (`∑ a_i^2 = 1`): if `t > 0`, `|s| ≤ min (t/2) (1/2)` and
`‖P_t 1_A - P_{t+s} 1_B‖₂ ≤ ε₁`, then there is `C > 0` with
`γ(A △ B) ≤ C max(ε₁ + C(t,b)|s|, (e^{2t} - 1)^{1/4} √(ε₁ + C(t,b)|s|))`, where `C(t,b)` is the
explicit constant of `l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp`.
-/
theorem time_reversal_synchronize_halfspace_of_sharp
    (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A)
    (a : Fin n → ℝ) (ha_norm : ∑ i, (a i) ^ 2 = 1)
    (b t s : ℝ) (ht : 0 < t)
    (hs : |s| ≤ min (t / 2) (1 / 2))
    (ε₁ : ℝ) (hε₁ : 0 ≤ ε₁)
    (h_close :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ ε₁) :
    ∃ C : ℝ, 0 < C ∧
      gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
        C * max (ε₁ +
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
                |b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s|)
          ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt (ε₁ +
              ((Real.sqrt (2 * Real.pi))⁻¹ *
                ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
                  |b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s|)) := by
  -- Apply `Gaussian.RobustBorell.time_reversal_synchronize` with
  -- `B := {x | ⟨a,x⟩ ≥ b}` and `ε₂ := C(t,b) * |s|`.
  let B : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  have hB : IsHalfspace B := ⟨a, b, rfl⟩

  have hs_time : |s| ≤ t / 2 := le_trans hs (min_le_left _ _)
  have hs_small : |s| ≤ 1 / 2 := le_trans hs (min_le_right _ _)

  let ε₂ : ℝ :=
    ((Real.sqrt (2 * Real.pi))⁻¹ *
        ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
          |b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s|
  have hε₂ : 0 ≤ ε₂ := by
    dsimp [ε₂]
    have hs0 : 0 ≤ |s| := abs_nonneg s
    have h1 : 0 < rexp t - 1 := by
      have : 1 < rexp t := Real.one_lt_exp_iff.2 ht
      linarith
    have h2 : 0 < 1 - rexp (-t) := by
      have : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
      linarith
    positivity

  have h_noise :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator B))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator B)) ≤ ε₂ := by
    dsimp [B, ε₂]
    exact l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_rexp_min (n := n)
      a ha_norm b t s ht hs

  simpa [B, ε₂, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
    (time_reversal_synchronize (n := n) (A := A) (B := B)
      hA_meas hB t s ht ε₁ ε₂ hε₁ hε₂ h_close h_noise)

/--
The same as `time_reversal_synchronize_halfspace_of_sharp` for a halfspace `B = halfspaceSet a b`
with `a ≠ 0` (not necessarily normalized), with `b` replaced by `halfspaceThreshold a b` in the
constant `C(t,b)`.
-/
theorem time_reversal_synchronize_halfspace_of_sharp_nonzero
    (A : Set (Fin n → ℝ))
    (hA_meas : MeasurableSet A)
    (a : Fin n → ℝ) (ha : a ≠ 0)
    (b t s : ℝ) (ht : 0 < t)
    (hs : |s| ≤ min (t / 2) (1 / 2))
    (ε₁ : ℝ) (hε₁ : 0 ≤ ε₁)
    (h_close :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (halfspaceSet (n := n) a b))) ≤ ε₁) :
    ∃ C : ℝ, 0 < C ∧
      gaussianMeasure' n (symmDiff A (halfspaceSet (n := n) a b)) ≤
        C * max (ε₁ +
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
                |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s|)
          ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt (ε₁ +
              ((Real.sqrt (2 * Real.pi))⁻¹ *
                ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
                  |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s|)) := by
  let B : Set (Fin n → ℝ) := halfspaceSet (n := n) a b
  have hB : IsHalfspace B := by
    refine ⟨a, b, ?_⟩
    ext x
    simp [B, halfspaceSet]

  let ε₂ : ℝ :=
    ((Real.sqrt (2 * Real.pi))⁻¹ *
        ((2 * rexp (2 * t) / (rexp t - 1) ^ (3 / 2 : ℝ)) +
          |halfspaceThreshold (n := n) a b| * (2 / (1 - rexp (-t)) ^ (3 / 2 : ℝ)))) * |s|
  have hε₂ : 0 ≤ ε₂ := by
    dsimp [ε₂]
    have h1 : 0 < rexp t - 1 := by
      have : 1 < rexp t := Real.one_lt_exp_iff.2 ht
      linarith
    have h2 : 0 < 1 - rexp (-t) := by
      have : rexp (-t) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
      linarith
    positivity

  have h_noise :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator B))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator B)) ≤ ε₂ := by
    dsimp [B, ε₂]
    -- rewrite `{x | …}` as `halfspaceSet` and apply the nonzero-normal bound
    simpa [halfspaceSet, mul_assoc, mul_left_comm, mul_comm] using
      (l2Dist_ornsteinUhlenbeck'_halfspace_timeShift_le_of_nonzero (n := n)
        (a := a) (b := b) (t := t) (s := s) ha ht hs)

  simpa [B, ε₂, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
    (time_reversal_synchronize (n := n) (A := A) (B := B)
      hA_meas hB t s ht ε₁ ε₂ hε₁ hε₂ h_close h_noise)
end
end Gaussian.RobustBorell
