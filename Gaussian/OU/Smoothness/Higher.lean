import Gaussian.OU.Smoothness.HigherHelpers
import Gaussian.OU.Smoothness.Basic
import Gaussian.OU.Smoothness.PointwiseDerivatives

/-!
# `C³` regularity of the Ornstein–Uhlenbeck semigroup on bounded functions

For `t > 0` and bounded measurable `g`, `P_t g` is `C^k` for every `k ≤ 3`
(`ornsteinUhlenbeck'_contDiff_of_bdd`). For `k = 2, 3` the proof uses that the derivative of
`P_t g` is the integral `x ↦ ∫ g(y) D_x K_t(x, y) dy` against the derivative of the kernel, which
is `C^(k-1)` by `Gaussian.OU.Smoothness.HigherHelpers`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

noncomputable section

namespace Regularization

open KernelInterior

set_option maxHeartbeats 180000 in
/-- For `t > 0`, `P_t g` is `C²` when `g` is bounded and measurable: its derivative
`x ↦ ∫ g(y) D_x K_t(x, y) dy` is `C¹` (`ornsteinUhlenbeck'_fderivIntegral_contDiff_one_of_bdd`). -/
lemma ornsteinUhlenbeck'_contDiff_two_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    ContDiff ℝ 2 (ornsteinUhlenbeck' n t g) := by
  show ContDiff ℝ ((1 : ℕ) + 1) (ornsteinUhlenbeck' n t g)
  rw [contDiff_succ_iff_hasFDerivAt]
  let f' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    fun x => ∫ y, g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x
  use f'
  constructor
  · simpa [f'] using ornsteinUhlenbeck'_fderivIntegral_contDiff_one_of_bdd
      (n := n) (t := t) ht hg_meas hg_bdd
  · -- derivative at each point
    intro x
    exact ornsteinUhlenbeck'_hasFDerivAt_of_bdd ht hg_meas hg_bdd x

set_option maxSynthPendingDepth 2 in set_option maxHeartbeats 220000 in set_option synthInstance.maxHeartbeats 80000 in
/-- For `t > 0`, `P_t g` is `C³` when `g` is bounded and measurable: its derivative
`x ↦ ∫ g(y) D_x K_t(x, y) dy` is `C²` (`ornsteinUhlenbeck'_fderivIntegral_contDiff_two_of_bdd`). -/
lemma ornsteinUhlenbeck'_contDiff_three_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    ContDiff ℝ 3 (ornsteinUhlenbeck' n t g) := by
  have h2 := ornsteinUhlenbeck'_contDiff_two_of_bdd ht hg_meas hg_bdd
  show ContDiff ℝ ((2 : ℕ) + 1) (ornsteinUhlenbeck' n t g)
  rw [contDiff_succ_iff_hasFDerivAt]
  let f' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    fun x => ∫ y, g y • fderiv ℝ (fun x' => ouKernelDensity t x' y) x
  use f'
  refine ⟨?_, ornsteinUhlenbeck'_hasFDerivAt_of_bdd ht hg_meas hg_bdd⟩
  change ContDiff ℝ (2 : ℕ) f'
  simpa [f'] using ornsteinUhlenbeck'_fderivIntegral_contDiff_two_of_bdd
    (n := n) (t := t) ht hg_meas hg_bdd

/-- For `t > 0` and `k ≤ 3`, the Ornstein–Uhlenbeck semigroup maps bounded measurable functions to
`C^k` functions.

`P_t g(x) = ∫ g(y) K_t(x, y) dy` is smooth although `g` is only bounded and measurable, because
the kernel `K_t` can be differentiated under the integral. The cases `k = 0, 1, 2, 3` are
`ornsteinUhlenbeck'_continuous_of_bdd`, `ornsteinUhlenbeck'_contDiff_one_of_bdd`,
`ornsteinUhlenbeck'_contDiff_two_of_bdd` and `ornsteinUhlenbeck'_contDiff_three_of_bdd`. -/
theorem ornsteinUhlenbeck'_contDiff_of_bdd {n : ℕ} {t : ℝ} (ht : 0 < t)
    (k : ℕ) (hk : k ≤ 3)
    {g : (Fin n → ℝ) → ℝ} (hg_meas : Measurable g)
    (hg_bdd : ∃ M : ℝ, ∀ y, |g y| ≤ M) :
    ContDiff ℝ k (ornsteinUhlenbeck' n t g) := by
  interval_cases k
  · -- k = 0: continuity
    exact contDiff_zero.mpr (ornsteinUhlenbeck'_continuous_of_bdd ht hg_meas hg_bdd)
  · -- k = 1
    exact ornsteinUhlenbeck'_contDiff_one_of_bdd ht hg_meas hg_bdd
  · -- k = 2
    exact ornsteinUhlenbeck'_contDiff_two_of_bdd ht hg_meas hg_bdd
  · -- k = 3
    exact ornsteinUhlenbeck'_contDiff_three_of_bdd ht hg_meas hg_bdd

end Regularization

end
end Gaussian
