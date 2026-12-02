import Invariance.FKMW.SmoothError.Main.Split
import Invariance.FKMW.Helpers.MollifierIntegralNonneg
import Invariance.FKMW.Helpers.NSqrtFactor
import Invariance.FKMW.Helpers.SigmaPowerSqrt
import Mathlib.Tactic
open Finset

/-!
# Closed form of `√T₃/σ`

For `n > 0` and `σ > 0`, the third summand `T₃ = enSmoothMainT3 n p σ d` of the main
smooth-error term satisfies
`√T₃/σ = √(3 · 130 ∫|K₀'| · 130² ∫|K₀''|) · σ⁻⁶ · (1/√n) · √(magTerm_oneThird n p d)`, where
`K₀ = mollifierKernel 0`. This is an algebraic identity; no regime hypothesis is used.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open LipschitzSmoothApprox1D

/-- `√(enSmoothMainT3 n p σ d)/σ = √(3 · 130 ∫|K₀'| · 130² ∫|K₀''|) · σ⁻⁶ · (1/√n) ·
√(magTerm_oneThird n p d)` for `n > 0` and `σ > 0`. -/
lemma sqrt_enSmoothMainT3_over_sigma_eq
    {n : ℕ} {p σ : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    Real.sqrt (enSmoothMainT3 n p σ d) / σ =
      (Real.sqrt
          ((3 : ℝ) *
            (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
              (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)))) *
        (σ⁻¹ ^ (6 : ℕ)) *
        (1 / Real.sqrt (n : ℝ)) *
        Real.sqrt (magTerm_oneThird n p d) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn0.le
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0

  have habs : |(1 / Real.sqrt (n : ℝ))| = (1 / Real.sqrt (n : ℝ)) := by
    have : 0 ≤ (1 / Real.sqrt (n : ℝ) : ℝ) := (one_div_pos.2 hsqrt_pos).le
    simp

  have hconst_nonneg :
      0 ≤ (3 : ℝ) *
          (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
            (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) := by
    exact mollifierKernel_t32_const_nonneg

  have hmag_oneThird_nonneg : 0 ≤ magTerm_oneThird n p d := by
    dsimp [magTerm_oneThird]
    have hn_sqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hT_sqrt_nonneg : 0 ≤ Real.sqrt (enSmoothT p d) := Real.sqrt_nonneg _
    have hA_rpow_nonneg : 0 ≤ (Real.sqrt (enSmoothA p d)) ^ ((1 : ℝ) / 3) :=
      Real.rpow_nonneg (Real.sqrt_nonneg _) _
    have hab_nonneg :
        0 ≤ (Real.sqrt (enSmoothA p d)) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) :=
      mul_nonneg hA_rpow_nonneg hn_sqrt_nonneg
    exact mul_nonneg hab_nonneg hT_sqrt_nonneg

  have hsqrt_sigma :
      Real.sqrt (σ⁻¹ ^ (10 : ℕ)) / σ = σ⁻¹ ^ (6 : ℕ) := by
    simpa using sqrt_inv_pow_even_div_sigma (σ := σ) hσ_pos 5

  have hsqrt_nfac :
      Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) = (1 / Real.sqrt (n : ℝ) : ℝ) := by
    exact sqrt_abs_one_div_sqrt_nat_sq (n := n) hn_pos

  have hT3_eq :
      enSmoothMainT3 n p σ d =
        ((3 : ℝ) *
            (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
              (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
          (σ⁻¹ ^ (10 : ℕ)) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (magTerm_oneThird n p d) := by
    -- Combine `σ⁻¹^2 · σ⁻¹^8` into `σ⁻¹^10`.
    have hpow : (σ⁻¹ : ℝ) ^ (10 : ℕ) = (σ⁻¹ : ℝ) ^ (2 : ℕ) * (σ⁻¹ : ℝ) ^ (8 : ℕ) := by
      simpa [pow_add, add_comm, add_left_comm, add_assoc] using (pow_add (σ⁻¹ : ℝ) 2 8)
    dsimp [enSmoothMainT3]
    rw [hpow]
    ac_rfl

  calc
    Real.sqrt (enSmoothMainT3 n p σ d) / σ
        =
        Real.sqrt
            (((3 : ℝ) *
                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                  (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                (σ⁻¹ ^ (10 : ℕ)) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                  (magTerm_oneThird n p d)) / σ := by
            simp [hT3_eq, mul_assoc]
    _ =
        (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                  (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
            Real.sqrt (σ⁻¹ ^ (10 : ℕ)) *
            Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
            Real.sqrt (magTerm_oneThird n p d)) / σ := by
          have hab_nonneg :
              0 ≤
                ((3 : ℝ) *
                    (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                      (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                  (σ⁻¹ : ℝ) ^ (10 : ℕ) := by
            positivity [hconst_nonneg]
          have habc_nonneg :
              0 ≤
                (((3 : ℝ) *
                      (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                        (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                    (σ⁻¹ : ℝ) ^ (10 : ℕ)) *
                  (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := by
            exact mul_nonneg hab_nonneg (by positivity)
          have hsqrt_numer :
              Real.sqrt
                  ((((3 : ℝ) *
                        (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                          (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                      (σ⁻¹ : ℝ) ^ (10 : ℕ)) *
                    (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                    (magTerm_oneThird n p d))
                =
              Real.sqrt
                    (((3 : ℝ) *
                        (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                          (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                      (σ⁻¹ : ℝ) ^ (10 : ℕ)) *
                Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                Real.sqrt (magTerm_oneThird n p d) := by
            have :=
              Real.sqrt_mul habc_nonneg (magTerm_oneThird n p d)
            have hsqrt_ab :
                Real.sqrt
                    (((3 : ℝ) *
                        (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                          (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                      (σ⁻¹ : ℝ) ^ (10 : ℕ) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)))
                  =
                Real.sqrt
                      ((3 : ℝ) *
                        (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                          (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                  Real.sqrt (σ⁻¹ ^ (10 : ℕ)) *
                  Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := by
                have hab_nonneg' :
                    0 ≤
                      ((3 : ℝ) *
                          (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                            (130 : ℝ) ^ (2 : ℕ) *
                              (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                        (σ⁻¹ : ℝ) ^ (10 : ℕ) := hab_nonneg
                have := Real.sqrt_mul hab_nonneg' (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ))
                have hsqrt_const :
                    Real.sqrt
                        (((3 : ℝ) *
                              (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                                (130 : ℝ) ^ (2 : ℕ) *
                                  (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                            (σ⁻¹ : ℝ) ^ (10 : ℕ))
                      =
                    Real.sqrt
                          ((3 : ℝ) *
                            (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                              (130 : ℝ) ^ (2 : ℕ) *
                                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                      Real.sqrt (σ⁻¹ ^ (10 : ℕ)) := by
                  exact Real.sqrt_mul hconst_nonneg (σ⁻¹ ^ (10 : ℕ))
                calc
                  Real.sqrt
                      (((3 : ℝ) *
                            (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                              (130 : ℝ) ^ (2 : ℕ) *
                                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                          (σ⁻¹ : ℝ) ^ (10 : ℕ) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)))
                      =
                    Real.sqrt
                        (((3 : ℝ) *
                              (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                                (130 : ℝ) ^ (2 : ℕ) *
                                  (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                            (σ⁻¹ : ℝ) ^ (10 : ℕ)) *
                      Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := by
                        simpa [mul_assoc] using this
                  _ =
                    (Real.sqrt
                          ((3 : ℝ) *
                            (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                              (130 : ℝ) ^ (2 : ℕ) *
                                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                        Real.sqrt (σ⁻¹ ^ (10 : ℕ))) *
                      Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := by
                        rw [hsqrt_const]
                  _ =
                    Real.sqrt
                          ((3 : ℝ) *
                            (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                              (130 : ℝ) ^ (2 : ℕ) *
                                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                      Real.sqrt (σ⁻¹ ^ (10 : ℕ)) *
                      Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := by
                        simp [mul_assoc]
            have hs := Real.sqrt_mul habc_nonneg (magTerm_oneThird n p d)
            calc
              Real.sqrt
                  ((((3 : ℝ) *
                        (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                          (130 : ℝ) ^ (2 : ℕ) *
                            (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                      (σ⁻¹ : ℝ) ^ (10 : ℕ)) *
                    (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                    (magTerm_oneThird n p d))
                  =
                  Real.sqrt
                      (((3 : ℝ) *
                            (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                              (130 : ℝ) ^ (2 : ℕ) *
                                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                          (σ⁻¹ : ℝ) ^ (10 : ℕ) * (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ))) *
                    Real.sqrt (magTerm_oneThird n p d) := by
                    simpa [mul_assoc] using hs
              _ =
                  (Real.sqrt
                        ((3 : ℝ) *
                          (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                            (130 : ℝ) ^ (2 : ℕ) *
                              (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                      Real.sqrt (σ⁻¹ ^ (10 : ℕ)) *
                      Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ))) *
                    Real.sqrt (magTerm_oneThird n p d) := by
                    rw [hsqrt_ab]
              _ =
                  Real.sqrt
                        ((3 : ℝ) *
                          (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                            (130 : ℝ) ^ (2 : ℕ) *
                              (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                    Real.sqrt (σ⁻¹ ^ (10 : ℕ)) *
                    Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                    Real.sqrt (magTerm_oneThird n p d) := by
                    simp [mul_assoc]
              _ =
                  Real.sqrt
                        (((3 : ℝ) *
                              (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                                (130 : ℝ) ^ (2 : ℕ) *
                                  (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                          (σ⁻¹ ^ (10 : ℕ))) *
                    Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                    Real.sqrt (magTerm_oneThird n p d) := by
                  have hsqrt_constσ_symm :
                      Real.sqrt
                            ((3 : ℝ) *
                              (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                                (130 : ℝ) ^ (2 : ℕ) *
                                  (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                          Real.sqrt (σ⁻¹ ^ (10 : ℕ))
                        =
                      Real.sqrt
                          (((3 : ℝ) *
                                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                                  (130 : ℝ) ^ (2 : ℕ) *
                                    (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                            (σ⁻¹ ^ (10 : ℕ))) := by
                    exact (Real.sqrt_mul hconst_nonneg (σ⁻¹ ^ (10 : ℕ))).symm
                  have :
                      Real.sqrt
                            ((3 : ℝ) *
                              (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                                (130 : ℝ) ^ (2 : ℕ) *
                                  (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                          Real.sqrt (σ⁻¹ ^ (10 : ℕ)) *
                          Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                          Real.sqrt (magTerm_oneThird n p d)
                        =
                      (Real.sqrt
                            ((3 : ℝ) *
                              (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                                (130 : ℝ) ^ (2 : ℕ) *
                                  (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                          Real.sqrt (σ⁻¹ ^ (10 : ℕ))) *
                        Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
                        Real.sqrt (magTerm_oneThird n p d) := by
                    simp [mul_assoc]
                  rw [this]
                  rw [hsqrt_constσ_symm]
          rw [hsqrt_numer]
          have hsqrt_constσ :
              Real.sqrt
                  (((3 : ℝ) *
                        (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                          (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                      (σ⁻¹ ^ (10 : ℕ)))
                =
              Real.sqrt
                    ((3 : ℝ) *
                      (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                        (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
                Real.sqrt (σ⁻¹ ^ (10 : ℕ)) := by
            exact Real.sqrt_mul hconst_nonneg (σ⁻¹ ^ (10 : ℕ))
          rw [hsqrt_constσ]
    _ =
        (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                  (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
            (Real.sqrt (σ⁻¹ ^ (10 : ℕ)) / σ) *
            Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) *
            Real.sqrt (magTerm_oneThird n p d)) := by
          simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ =
        (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                  (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
            (σ⁻¹ ^ (6 : ℕ)) *
            (Real.sqrt (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ))) *
            Real.sqrt (magTerm_oneThird n p d)) := by
          rw [hsqrt_sigma]
    _ =
        (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                  (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
            (σ⁻¹ ^ (6 : ℕ)) *
            (1 / Real.sqrt (n : ℝ)) *
            Real.sqrt (magTerm_oneThird n p d)) := by
          rw [hsqrt_nfac]
    _ =
        (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                  (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) *
            (σ⁻¹ ^ (6 : ℕ)) *
            (1 / Real.sqrt (n : ℝ)) *
            Real.sqrt (magTerm_oneThird n p d)) := by rfl

end

end

end

end Invariance.FKMW
