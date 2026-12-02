import Invariance.FKMW.SmoothError.Main.Split
import Invariance.FKMW.Helpers.MollifierIntegralNonneg
import Invariance.FKMW.Helpers.NSqrtFactor
import Invariance.FKMW.Helpers.SigmaPowerSqrt
import Mathlib.Tactic
open Finset

/-!
# Bounds for the fourth summand of the `EnSmooth` main term

Algebraic bounds on `√(enSmoothMainT4 n σ) / σ`, the fourth piece of the cutoffPow4 `EnSmooth`
main term: an upper bound `√(130³·‖K'''‖₁) · σ⁻⁷`, and an exact form keeping the factor `√(1/√n)`.
No assumption on the parameter regime is used.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open LipschitzSmoothApprox1D

/-- `√(enSmoothMainT4 n σ) / σ ≤ √(130³·‖K'''‖₁) · σ⁻⁷` for `n > 0` and `σ > 0`, where `‖K'''‖₁` is
the `L¹` norm of the third derivative of `mollifierKernel 0`. -/
lemma sqrt_enSmoothMainT4_over_sigma_le
    {n : ℕ} {σ : ℝ}
    (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    Real.sqrt (enSmoothMainT4 n σ) / σ ≤
      (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
        (σ⁻¹ ^ (7 : ℕ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn0.le
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
  -- The auxiliary `n`-factor satisfies `|(1/√n)|^3 * n = 1/√n ≤ 1`.
  have hn_factor_le_one : (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ) ≤ 1 := by
    have hident :
        (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ) = (1 / Real.sqrt (n : ℝ) : ℝ) := by
      simpa using abs_one_div_sqrt_nat_pow_three_mul_eq (n := n) hn_pos
    calc
      (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)
          = (1 / Real.sqrt (n : ℝ) : ℝ) := hident
      _ ≤ 1 := one_div_sqrt_nat_le_one hn_pos

  -- Unfold `T4` and bound away the `n` factor.
  have hT4_le :
      enSmoothMainT4 n σ ≤
        ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (σ⁻¹ ^ (12 : ℕ)) := by
    dsimp [enSmoothMainT4]
    -- `* (|(1/√n)|^3) * n ≤ * 1`
    have hbase_nonneg :
        0 ≤ ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) *
              (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) : ℝ) := by
      positivity [mollifierKernel_iteratedDeriv_three_integral_abs_nonneg]
    have := mul_le_mul_of_nonneg_left hn_factor_le_one hbase_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this

  have hconst_nonneg :
      0 ≤ (130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) := by
    exact mollifierKernel_t1_const_nonneg
  have hσpow_nonneg : 0 ≤ (σ⁻¹ : ℝ) ^ (12 : ℕ) := by positivity

  have hsqrt_le :
      Real.sqrt (enSmoothMainT4 n σ) ≤
        Real.sqrt (((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (σ⁻¹ ^ (12 : ℕ))) := by
    exact Real.sqrt_le_sqrt hT4_le
  have hsqrt_div_le : Real.sqrt (enSmoothMainT4 n σ) / σ ≤
        Real.sqrt (((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (σ⁻¹ ^ (12 : ℕ))) / σ := by
    exact div_le_div_of_nonneg_right hsqrt_le hσ_nonneg
  -- Split the sqrt of the product and simplify the `σ`-power.
  have hsqrt_mul :
      Real.sqrt (((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (σ⁻¹ ^ (12 : ℕ)))
        =
      Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
        Real.sqrt (σ⁻¹ ^ (12 : ℕ)) := by
    -- `Real.sqrt_mul` only needs nonnegativity of the first factor.
    exact Real.sqrt_mul hconst_nonneg (σ⁻¹ ^ (12 : ℕ))
  have hsqrt_sigma :
      Real.sqrt (σ⁻¹ ^ (12 : ℕ)) / σ = σ⁻¹ ^ (7 : ℕ) := by
    simpa using sqrt_inv_pow_even_div_sigma (σ := σ) hσ_pos 6
  calc
    Real.sqrt (enSmoothMainT4 n σ) / σ
        ≤ Real.sqrt (((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
              (σ⁻¹ ^ (12 : ℕ))) / σ := hsqrt_div_le
    _ = (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
            Real.sqrt (σ⁻¹ ^ (12 : ℕ))) / σ := by
          rw [hsqrt_mul]
    _ = Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (Real.sqrt (σ⁻¹ ^ (12 : ℕ)) / σ) := by
          simp [div_eq_mul_inv, mul_assoc, mul_comm]
    _ = Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (σ⁻¹ ^ (7 : ℕ)) := by rw [hsqrt_sigma]

/-- `√(enSmoothMainT4 n σ) / σ = √(130³·‖K'''‖₁) · σ⁻⁷ · √(1/√n)` for `n > 0` and `σ > 0`, where
`‖K'''‖₁` is the `L¹` norm of the third derivative of `mollifierKernel 0`.

This sharper form of `sqrt_enSmoothMainT4_over_sigma_le` keeps the exact `n`-dependence coming
from `|(1/√n)|^3 * n = 1/√n`, so that in the paper's parameter regime the growth assumption
`n ≥ I_p^d / δ^K` can be used to make the `n` term small. -/

lemma sqrt_enSmoothMainT4_over_sigma_eq
    {n : ℕ} {σ : ℝ}
    (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    Real.sqrt (enSmoothMainT4 n σ) / σ =
      (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
        (σ⁻¹ ^ (7 : ℕ)) * Real.sqrt (1 / Real.sqrt (n : ℝ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn0.le
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
  have hident :
      (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ) = (1 / Real.sqrt (n : ℝ) : ℝ) := by
    simpa using abs_one_div_sqrt_nat_pow_three_mul_eq (n := n) hn_pos

  have hT4_eq :
      enSmoothMainT4 n σ =
        ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (σ⁻¹ ^ (12 : ℕ)) * (1 / Real.sqrt (n : ℝ)) := by
    dsimp [enSmoothMainT4]
    -- Replace the `n` factor exactly, without rewriting `σ⁻¹ ^ 12`.
    calc
      (((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
            (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ))) * (n : ℝ)
          =
          ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
            ((|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) := by
            simp [mul_assoc]
      _ =
          ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
            (1 / Real.sqrt (n : ℝ) : ℝ) := by
            rw [hident]
      _ =
          ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
            (σ⁻¹ ^ (12 : ℕ)) * (1 / Real.sqrt (n : ℝ) : ℝ) := by
            ac_rfl

  have hconst_nonneg :
      0 ≤ (130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) := by
    exact mollifierKernel_t1_const_nonneg
  have hσpow_nonneg : 0 ≤ (σ⁻¹ : ℝ) ^ (12 : ℕ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hnfac_nonneg : 0 ≤ (1 / Real.sqrt (n : ℝ) : ℝ) := (one_div_pos.2 hsqrt_pos).le

  have hsqrt_sigma :
      Real.sqrt (σ⁻¹ ^ (12 : ℕ)) / σ = σ⁻¹ ^ (7 : ℕ) := by
    simpa using sqrt_inv_pow_even_div_sigma (σ := σ) hσ_pos 6

  -- Now take square roots, split products, and divide by `σ`.
  calc
    Real.sqrt (enSmoothMainT4 n σ) / σ
        = Real.sqrt
            (((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
              (σ⁻¹ ^ (12 : ℕ)) * (1 / Real.sqrt (n : ℝ))) / σ := by
              simp [hT4_eq, mul_assoc]
    _ = (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
            Real.sqrt ((σ⁻¹ : ℝ) ^ (12 : ℕ)) * Real.sqrt (1 / Real.sqrt (n : ℝ))) / σ := by
          -- split `sqrt` over the three factors, using `Real.sqrt_mul` twice
          have hab_nonneg :
              0 ≤
                ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                  (σ⁻¹ : ℝ) ^ (12 : ℕ) := by
            positivity [hconst_nonneg]
          have hsqrt_abc :
              Real.sqrt
                  (((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                      (σ⁻¹ : ℝ) ^ (12 : ℕ) * (1 / Real.sqrt (n : ℝ))) =
                Real.sqrt
                    (((130 : ℝ) ^ (3 : ℕ) *
                          (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                        (σ⁻¹ : ℝ) ^ (12 : ℕ)) *
                  Real.sqrt (1 / Real.sqrt (n : ℝ)) := by
            -- reassociate to `(a*b)*c`
            exact Real.sqrt_mul hab_nonneg (1 / Real.sqrt (n : ℝ))
          have hsqrt_ab :
              Real.sqrt
                  (((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                      (σ⁻¹ : ℝ) ^ (12 : ℕ)) =
                Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                  Real.sqrt ((σ⁻¹ : ℝ) ^ (12 : ℕ)) := by
            exact Real.sqrt_mul hconst_nonneg ((σ⁻¹ : ℝ) ^ (12 : ℕ))
          have hsqrt_numer :
              Real.sqrt
                  (((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                      (σ⁻¹ : ℝ) ^ (12 : ℕ) * (1 / Real.sqrt (n : ℝ))) =
                Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                  Real.sqrt ((σ⁻¹ : ℝ) ^ (12 : ℕ)) * Real.sqrt (1 / Real.sqrt (n : ℝ)) := by
            calc
              Real.sqrt
                  (((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                      (σ⁻¹ : ℝ) ^ (12 : ℕ) * (1 / Real.sqrt (n : ℝ)))
                  =
                  Real.sqrt
                      (((130 : ℝ) ^ (3 : ℕ) *
                            (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                          (σ⁻¹ : ℝ) ^ (12 : ℕ)) *
                    Real.sqrt (1 / Real.sqrt (n : ℝ)) := by
                    rw [hsqrt_abc]
              _ =
                  (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                      Real.sqrt ((σ⁻¹ : ℝ) ^ (12 : ℕ))) *
                    Real.sqrt (1 / Real.sqrt (n : ℝ)) := by
                    rw [hsqrt_ab]
              _ =
                  Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
                    Real.sqrt ((σ⁻¹ : ℝ) ^ (12 : ℕ)) * Real.sqrt (1 / Real.sqrt (n : ℝ)) := by
                    simp [mul_assoc]
          rw [hsqrt_numer]
    _ = Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (Real.sqrt ((σ⁻¹ : ℝ) ^ (12 : ℕ)) / σ) * Real.sqrt (1 / Real.sqrt (n : ℝ)) := by
          simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    _ = Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (σ⁻¹ ^ (7 : ℕ)) * Real.sqrt (1 / Real.sqrt (n : ℝ)) := by
          -- avoid simp rewriting `σ⁻¹ ^ 12` to `(σ^12)⁻¹`
          rw [hsqrt_sigma]

end

end

end

end Invariance.FKMW
