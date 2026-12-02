import Invariance.FKMW.SmoothError.Main.Split
import Invariance.FKMW.Helpers.MollifierIntegralNonneg
import Invariance.FKMW.Helpers.SigmaPowerSqrt
import Mathlib.Tactic
open Finset

/-!
# Closed form of `√T₂/σ`

For `n > 0` and `σ > 0`, the second summand `T₂ = enSmoothMainT2 n p σ d` of the main
smooth-error term satisfies
`√T₂/σ = √(3 · 130² ∫|K₀''| · 130 ∫|K₀'|) · σ⁻⁵ · √(1/√n) · √(magTerm_twoThird p d)`, where
`K₀ = mollifierKernel 0`. This is an algebraic identity; no regime hypothesis is used.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open LipschitzSmoothApprox1D

/-- `√(enSmoothMainT2 n p σ d)/σ = √(3 · 130² ∫|K₀''| · 130 ∫|K₀'|) · σ⁻⁵ · √(1/√n) ·
√(magTerm_twoThird p d)` for `n > 0` and `σ > 0`. -/
lemma sqrt_enSmoothMainT2_over_sigma_eq
    {n : ℕ} {p σ : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    Real.sqrt (enSmoothMainT2 n p σ d) / σ =
      (Real.sqrt
          ((3 : ℝ) *
            (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
              (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)))) *
        (σ⁻¹ ^ (5 : ℕ)) *
        Real.sqrt (1 / Real.sqrt (n : ℝ)) *
        Real.sqrt (magTerm_twoThird p d) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn0.le
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos

  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have habs : |(1 / Real.sqrt (n : ℝ))| = (1 / Real.sqrt (n : ℝ)) := by
    have : 0 ≤ (1 / Real.sqrt (n : ℝ) : ℝ) := (one_div_pos.2 hsqrt_pos).le
    simp

  have hconst_nonneg :
      0 ≤ (3 : ℝ) *
          (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
            (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) := by
    exact mollifierKernel_t23_const_nonneg

  have hsqrt_sigma :
      Real.sqrt (σ⁻¹ ^ (8 : ℕ)) / σ = σ⁻¹ ^ (5 : ℕ) := by
    simpa using sqrt_inv_pow_even_div_sigma (σ := σ) hσ_pos 4

  have hT2_eq :
      enSmoothMainT2 n p σ d =
        ((3 : ℝ) *
            (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
              (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
          (σ⁻¹ ^ (8 : ℕ)) * (1 / Real.sqrt (n : ℝ)) * (magTerm_twoThird p d) := by
    -- Combine `σ⁻¹^4 · σ⁻¹^4` into `σ⁻¹^8` and remove the absolute value.
    have hpow : (σ⁻¹ : ℝ) ^ (8 : ℕ) = (σ⁻¹ : ℝ) ^ (4 : ℕ) * (σ⁻¹ : ℝ) ^ (4 : ℕ) := by
      simpa using (pow_add (σ⁻¹ : ℝ) 4 4)
    dsimp [enSmoothMainT2]
    rw [habs]
    rw [hpow]
    ac_rfl

  calc
    Real.sqrt (enSmoothMainT2 n p σ d) / σ
        =
        Real.sqrt
            (((3 : ℝ) *
                (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                  (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
              (σ⁻¹ ^ (8 : ℕ)) * (1 / Real.sqrt (n : ℝ)) * (magTerm_twoThird p d)) / σ := by
          simp [hT2_eq, mul_assoc]
    _ =
        (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                  (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
            Real.sqrt (σ⁻¹ ^ (8 : ℕ)) *
            Real.sqrt (1 / Real.sqrt (n : ℝ)) *
            Real.sqrt (magTerm_twoThird p d)) / σ := by
          have hab_nonneg :
              0 ≤
                ((3 : ℝ) *
                    (((130 : ℝ) ^ (2 : ℕ) *
                          (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                      (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                  (σ⁻¹ : ℝ) ^ (8 : ℕ) := by
            positivity [hconst_nonneg]
          have habc_nonneg :
              0 ≤
                (((3 : ℝ) *
                      (((130 : ℝ) ^ (2 : ℕ) *
                            (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                        (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                    (σ⁻¹ : ℝ) ^ (8 : ℕ)) *
                  (1 / Real.sqrt (n : ℝ)) := by
            have : 0 ≤ (1 / Real.sqrt (n : ℝ) : ℝ) := (one_div_pos.2 hsqrt_pos).le
            exact mul_nonneg hab_nonneg this
          have hsqrt1 :
              Real.sqrt
                  (((3 : ℝ) *
                      (((130 : ℝ) ^ (2 : ℕ) *
                            (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                        (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                    (σ⁻¹ : ℝ) ^ (8 : ℕ) * (1 / Real.sqrt (n : ℝ)) *
                      (magTerm_twoThird p d))
                =
                Real.sqrt
                    (((3 : ℝ) *
                          (((130 : ℝ) ^ (2 : ℕ) *
                                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                            (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                        (σ⁻¹ : ℝ) ^ (8 : ℕ) * (1 / Real.sqrt (n : ℝ))) *
                  Real.sqrt (magTerm_twoThird p d) := by
            exact Real.sqrt_mul habc_nonneg (magTerm_twoThird p d)
          have hsqrt2 :
              Real.sqrt
                    (((3 : ℝ) *
                          (((130 : ℝ) ^ (2 : ℕ) *
                                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                            (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                        (σ⁻¹ : ℝ) ^ (8 : ℕ) * (1 / Real.sqrt (n : ℝ)))
                =
                Real.sqrt
                    (((3 : ℝ) *
                          (((130 : ℝ) ^ (2 : ℕ) *
                                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                            (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                        (σ⁻¹ : ℝ) ^ (8 : ℕ)) *
                  Real.sqrt (1 / Real.sqrt (n : ℝ)) := by
            have hnonneg : 0 ≤ (1 / Real.sqrt (n : ℝ) : ℝ) := (one_div_pos.2 hsqrt_pos).le
            exact Real.sqrt_mul hab_nonneg (1 / Real.sqrt (n : ℝ))
          have hsqrt3 :
              Real.sqrt
                    (((3 : ℝ) *
                          (((130 : ℝ) ^ (2 : ℕ) *
                                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                            (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                        (σ⁻¹ : ℝ) ^ (8 : ℕ))
                =
                Real.sqrt
                    ((3 : ℝ) *
                      (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                        (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                  Real.sqrt (σ⁻¹ ^ (8 : ℕ)) := by
            exact Real.sqrt_mul hconst_nonneg (σ⁻¹ ^ (8 : ℕ))
          have hsqrt_numer :
              Real.sqrt
                  (((3 : ℝ) *
                        (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                          (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                      (σ⁻¹ ^ (8 : ℕ)) * (1 / Real.sqrt (n : ℝ)) * (magTerm_twoThird p d))
                =
              Real.sqrt
                    ((3 : ℝ) *
                      (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                        (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                Real.sqrt (σ⁻¹ ^ (8 : ℕ)) *
                Real.sqrt (1 / Real.sqrt (n : ℝ)) *
                Real.sqrt (magTerm_twoThird p d) := by
            calc
              Real.sqrt
                  (((3 : ℝ) *
                        (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                          (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                      (σ⁻¹ ^ (8 : ℕ)) * (1 / Real.sqrt (n : ℝ)) * (magTerm_twoThird p d))
                  =
                  Real.sqrt
                      (((3 : ℝ) *
                            (((130 : ℝ) ^ (2 : ℕ) *
                                  (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                              (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                          (σ⁻¹ : ℝ) ^ (8 : ℕ) * (1 / Real.sqrt (n : ℝ))) *
                    Real.sqrt (magTerm_twoThird p d) := by
                    rw [hsqrt1]
              _ =
                  (Real.sqrt
                        (((3 : ℝ) *
                              (((130 : ℝ) ^ (2 : ℕ) *
                                    (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                                (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                            (σ⁻¹ : ℝ) ^ (8 : ℕ)) *
                      Real.sqrt (1 / Real.sqrt (n : ℝ))) *
                    Real.sqrt (magTerm_twoThird p d) := by
                    rw [hsqrt2]
              _ =
                  ((Real.sqrt
                        ((3 : ℝ) *
                          (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                            (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                      Real.sqrt (σ⁻¹ ^ (8 : ℕ))) *
                    Real.sqrt (1 / Real.sqrt (n : ℝ))) *
                    Real.sqrt (magTerm_twoThird p d) := by
                    rw [hsqrt3]
              _ =
                  Real.sqrt
                      ((3 : ℝ) *
                        (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                          (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
                    Real.sqrt (σ⁻¹ ^ (8 : ℕ)) *
                    Real.sqrt (1 / Real.sqrt (n : ℝ)) *
                    Real.sqrt (magTerm_twoThird p d) := by
                    simp [mul_assoc]
          rw [hsqrt_numer]
    _ =
        (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                  (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
            (Real.sqrt (σ⁻¹ ^ (8 : ℕ)) / σ) *
            Real.sqrt (1 / Real.sqrt (n : ℝ)) *
            Real.sqrt (magTerm_twoThird p d)) := by
          simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ =
        (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                  (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|))) *
            (σ⁻¹ ^ (5 : ℕ)) *
            Real.sqrt (1 / Real.sqrt (n : ℝ)) *
            Real.sqrt (magTerm_twoThird p d)) := by
          rw [hsqrt_sigma]

end

end

end

end Invariance.FKMW
