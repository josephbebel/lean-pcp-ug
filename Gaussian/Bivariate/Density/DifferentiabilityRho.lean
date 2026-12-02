import Gaussian.Bivariate.Density.Differentiability
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Differentiability in the correlation parameter

The bivariate Gaussian PDF is differentiable in the correlation parameter ρ
for any |ρ| < 1. -/

/-- `2π ≠ 0`. -/
private lemma two_pi_ne_zero : (2 : ℝ) * Real.pi ≠ 0 := by
  apply mul_ne_zero; linarith; exact Real.pi_ne_zero

/-- For `|ρ| < 1`, the bivariate Gaussian PDF is differentiable in the correlation parameter `ρ`.
Used in the dominated convergence arguments for Plackett's formula. -/
lemma bivariateGaussianPDF_differentiableAt_rho (t x y : ℝ) (ht : |t| < 1) :
    DifferentiableAt ℝ (fun s => bivariateGaussianPDF s x y) t := by
  unfold bivariateGaussianPDF
  have hσsq_pos : 1 - t^2 > 0 := one_sub_sq_pos_of_abs_lt t ht
  have hσ_pos : Real.sqrt (1 - t^2) > 0 := Real.sqrt_pos.mpr hσsq_pos
  have h_denom_ne : 2 * Real.pi * Real.sqrt (1 - t^2) ≠ 0 := by
    apply mul_ne_zero
    · exact two_pi_ne_zero
    · linarith
  have h_denom2_ne : 2 * (1 - t^2) ≠ 0 := by linarith
  apply DifferentiableAt.mul
  · exact DifferentiableAt.inv (by
      apply DifferentiableAt.mul (differentiableAt_const _)
      exact DifferentiableAt.sqrt (DifferentiableAt.sub (differentiableAt_const _)
        (differentiableAt_pow 2)) (ne_of_gt hσsq_pos)) h_denom_ne
  · apply DifferentiableAt.exp
    apply DifferentiableAt.div
    · apply DifferentiableAt.neg
      apply DifferentiableAt.add
      · apply DifferentiableAt.sub (differentiableAt_const _)
        apply DifferentiableAt.mul
        · apply DifferentiableAt.mul
          · apply DifferentiableAt.mul (differentiableAt_const _) differentiableAt_id
          · exact differentiableAt_const _
        · exact differentiableAt_const _
      · exact differentiableAt_const _
    · apply DifferentiableAt.mul (differentiableAt_const _)
      exact DifferentiableAt.sub (differentiableAt_const _) (differentiableAt_pow 2)
    · exact h_denom2_ne

end Gaussian
