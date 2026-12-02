import Gaussian.Hypercontractivity.Gross.DerivativeReduction
import Gaussian.Hypercontractivity.Gross.Entropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The `A_ε` differential inequality from the local step

This file derives the differential inequality `q A_ε' ≤ q' A_ε log A_ε` of Gross's argument
(`MooGaussianGrossNelsonAεLogBound`), and from it the monotonicity statement
`MooGaussianGrossNelsonDerivNonpos`, from `MooGaussianAεLocalStep`, which combines

1. the derivative formula for `A_ε(t)`;
2. the Gaussian entropy/log-Sobolev estimate for the regularized Ornstein–Uhlenbeck orbit at
   time `t`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The local step at time `t`: for every nonnegative `f`, `ε > 0` and `t ∈ (0, log √2)` there
are `A'`, `D` with `A_ε'(t) = A'`, `A_ε(t) > 0`, `A' = q'(t) E[u^q log u] - q(q-1) D` and
`Ent(u^q) ≤ (q²/2) D`, where `u = P_t f + ε` and `q = q(t)`. It quantifies over all nonnegative
`f`, with no smoothness or integrability assumption. -/
def MooGaussianAεLocalStep : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    (∀ x, 0 ≤ f x) →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
      ∃ A' D,
        HasDerivAt (gaussianAε n f ε) A' t ∧
        0 < gaussianAε n f ε t ∧
        A' =
          deriv gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
          gaussianGrossQ t * (gaussianGrossQ t - 1) * D ∧
        gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
          ((gaussianGrossQ t)^2 / 2) * D

theorem mooGaussianGrossNelsonAεLogBound_of_localStep
    (hstep : MooGaussianAεLocalStep) :
    MooGaussianGrossNelsonAεLogBound := by
  intro n f ε hf_nonneg hε t ht
  rcases hstep (n := n) f ε hf_nonneg hε t ht with ⟨A', D, hA', hApos, hAeq, hEnt⟩
  refine ⟨A', hA', hApos, ?_⟩
  have hu_pos : ∀ x, 0 < gaussianUε n f ε t x := gaussianUε_pos hf_nonneg hε
  have hq_pos : 0 < gaussianGrossQ t := by
    exact lt_trans zero_lt_one (gaussianGrossQ_one_lt t)
  have hqprime_nonneg : 0 ≤ deriv gaussianGrossQ t := by
    rw [deriv_gaussianGrossQ_eq_two_mul_sub_one]
    have : 0 ≤ gaussianGrossQ t - 1 := by linarith [gaussianGrossQ_one_lt t]
    positivity
  have hEnt' :
      gaussianGrossQ t *
          gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
        gaussianAε n f ε t * Real.log (gaussianAε n f ε t) ≤
          ((gaussianGrossQ t)^2 / 2) * D := by
    simpa [gaussianAε, gaussianGrossEntropy_eq hu_pos] using hEnt
  have hmul :=
    mul_le_mul_of_nonneg_left hEnt' hqprime_nonneg
  have hmul' :
      deriv gaussianGrossQ t *
          (gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
            gaussianAε n f ε t * Real.log (gaussianAε n f ε t)) ≤
        deriv gaussianGrossQ t * (((gaussianGrossQ t)^2 / 2) * D) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hmain :
      gaussianGrossQ t * A' ≤
        deriv gaussianGrossQ t * gaussianAε n f ε t * Real.log (gaussianAε n f ε t) := by
    rw [hAeq]
    rw [deriv_gaussianGrossQ_eq_two_mul_sub_one] at hmul'
    have hright :
        (2 * (gaussianGrossQ t - 1)) * (((gaussianGrossQ t)^2 / 2) * D) =
          (gaussianGrossQ t)^2 * (gaussianGrossQ t - 1) * D := by ring
    rw [hright] at hmul'
    have hleft :
        (2 * (gaussianGrossQ t - 1)) *
            (gaussianGrossQ t *
              gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
              gaussianAε n f ε t * Real.log (gaussianAε n f ε t)) =
          deriv gaussianGrossQ t * gaussianGrossQ t *
              gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
            deriv gaussianGrossQ t * gaussianAε n f ε t *
              Real.log (gaussianAε n f ε t) := by
      rw [deriv_gaussianGrossQ_eq_two_mul_sub_one]
      ring
    rw [hleft] at hmul'
    linarith
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmain

theorem mooGaussianGrossNelsonDerivNonpos_of_localStep
    (hstep : MooGaussianAεLocalStep) :
    MooGaussianGrossNelsonDerivNonpos := by
  exact
    mooGaussianGrossNelsonDerivNonpos_of_AεLogBound
      (mooGaussianGrossNelsonAεLogBound_of_localStep hstep)

end

end Gaussian
