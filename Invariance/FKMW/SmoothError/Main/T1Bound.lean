import Invariance.FKMW.SmoothError.Main.Split
import Invariance.FKMW.Helpers.MollifierIntegralNonneg
import Invariance.FKMW.Helpers.SigmaPowerSqrt
import Mathlib.Tactic
open Finset

/-!
# Closed form of `√T₁/σ`

For `σ > 0`, the first summand `T₁ = enSmoothMainT1 p τ σ d` of the main smooth-error term
satisfies `√T₁/σ = √(130³ · ∫|K₀'''|) · σ⁻⁴ · √(magTerm p τ d)`, where `K₀ = mollifierKernel 0`.
This is an algebraic identity; no regime hypothesis is used.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open LipschitzSmoothApprox1D

/-- `√(enSmoothMainT1 p τ σ d)/σ = √(130³ · ∫|K₀'''|) · σ⁻⁴ · √(magTerm p τ d)` for `σ > 0`. -/
lemma sqrt_enSmoothMainT1_over_sigma_eq
    {p τ σ : ℝ} {d : ℕ}
    (hσ_pos : 0 < σ) :
    Real.sqrt (enSmoothMainT1 p τ σ d) / σ =
      (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
        (σ⁻¹ ^ (4 : ℕ)) * Real.sqrt (magTerm p τ d) := by
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
  have hconst_nonneg :
      0 ≤ (130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) := by
    exact mollifierKernel_t1_const_nonneg
  have hσpow_nonneg : 0 ≤ (σ⁻¹ : ℝ) ^ (6 : ℕ) := by positivity

  have hsqrt_sigma :
      Real.sqrt (σ⁻¹ ^ (6 : ℕ)) / σ = σ⁻¹ ^ (4 : ℕ) := by
    simpa using sqrt_inv_pow_even_div_sigma (σ := σ) hσ_pos 3

  dsimp [enSmoothMainT1]
  have hsqrt_mul1 :
      Real.sqrt
          (((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) *
              (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
            magTerm p τ d)
        =
      Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) *
            (σ⁻¹ ^ (6 : ℕ))) *
        Real.sqrt (magTerm p τ d) := by
    have hfirst_nonneg :
        0 ≤
          ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) *
              (σ⁻¹ ^ (6 : ℕ))) := by
      positivity [mollifierKernel_iteratedDeriv_three_integral_abs_nonneg]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Real.sqrt_mul hfirst_nonneg (magTerm p τ d))
  have hsqrt_mul2 :
      Real.sqrt
          ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) *
                (σ⁻¹ ^ (6 : ℕ)))
        =
      Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
        Real.sqrt (σ⁻¹ ^ (6 : ℕ)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Real.sqrt_mul hconst_nonneg (σ⁻¹ ^ (6 : ℕ)))
  calc
    Real.sqrt
          (((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) *
              (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
            magTerm p τ d) / σ
        =
        (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) *
                (σ⁻¹ ^ (6 : ℕ))) *
            Real.sqrt (magTerm p τ d)) / σ := by
          rw [hsqrt_mul1]
    _ =
        (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
              Real.sqrt (σ⁻¹ ^ (6 : ℕ)) *
            Real.sqrt (magTerm p τ d)) / σ := by
          rw [hsqrt_mul2]
    _ =
        Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (Real.sqrt (σ⁻¹ ^ (6 : ℕ)) / σ) * Real.sqrt (magTerm p τ d) := by
          simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ =
        Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (σ⁻¹ ^ (4 : ℕ)) * Real.sqrt (magTerm p τ d) := by
          rw [hsqrt_sigma]

end

end

end

end Invariance.FKMW
