import Gaussian.Bivariate.Basic
import Gaussian.Bivariate.Product
import Gaussian.Calculus.Arithmetic
import Gaussian.Borell.Common
open Finset
/-!
# Further estimates for the Borell inequality

Estimates shared by the proofs in `Gaussian.Borell` that need measure-theoretic and
Gaussian-distribution imports.

## Main topics

1. Coordinate norm bounds for points of `Fin n → ℝ × ℝ`.
2. The conditional-CDF argument `cdfInnerArg a ρ σ v = (a - ρ v)/σ` and its derivative.
3. The identity `σ² + ρ² = 1` for `σ = √(1 - ρ²)`.
4. Positivity of `1 - ρ²` and `√(1 - ρ²)` for `|ρ| < 1`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-!
## Coordinate Norm Bounds for Bivariate Gaussians
-/

/-- The sum `∑ᵢ (‖(xy i).1‖ + ‖(xy i).2‖)` is nonnegative. -/
lemma sum_bivariate_norms_nonneg {n : ℕ} (xy : Fin n → ℝ × ℝ) :
    0 ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
  apply Finset.sum_nonneg
  intro i _
  linarith [norm_nonneg (xy i).1, norm_nonneg (xy i).2]

/-- The norm of the first coordinates: `‖i ↦ (xy i).1‖ ≤ ∑ᵢ (‖(xy i).1‖ + ‖(xy i).2‖)`. -/
lemma x_coords_norm_le_sum {n : ℕ} (xy : Fin n → ℝ × ℝ) :
    ‖fun i => (xy i).1‖ ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
  have h_le : ‖fun i => (xy i).1‖ ≤ ∑ i : Fin n, ‖(xy i).1‖ := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg ((xy i).1)))]
    intro i
    exact Finset.single_le_sum (fun j _ => norm_nonneg ((xy j).1)) (Finset.mem_univ i)
  calc ‖fun i => (xy i).1‖ ≤ ∑ i : Fin n, ‖(xy i).1‖ := h_le
    _ ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
        apply Finset.sum_le_sum
        intro i _
        linarith [norm_nonneg (xy i).2]

/-- The norm of the second coordinates: `‖i ↦ (xy i).2‖ ≤ ∑ᵢ (‖(xy i).1‖ + ‖(xy i).2‖)`. -/
lemma y_coords_norm_le_sum {n : ℕ} (xy : Fin n → ℝ × ℝ) :
    ‖fun i => (xy i).2‖ ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
  have h_le : ‖fun i => (xy i).2‖ ≤ ∑ i : Fin n, ‖(xy i).2‖ := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg ((xy i).2)))]
    intro i
    exact Finset.single_le_sum (fun j _ => norm_nonneg ((xy j).2)) (Finset.mem_univ i)
  calc ‖fun i => (xy i).2‖ ≤ ∑ i : Fin n, ‖(xy i).2‖ := h_le
    _ ≤ ∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖) := by
        apply Finset.sum_le_sum
        intro i _
        linarith [norm_nonneg (xy i).1]

/-- Single coordinate bound: `‖(xy i).1‖ + ‖(xy i).2‖ ≤ ∑ⱼ (‖(xy j).1‖ + ‖(xy j).2‖)`. -/
lemma bivariate_single_le_sum {n : ℕ} (xy : Fin n → ℝ × ℝ) (i : Fin n) :
    ‖(xy i).1‖ + ‖(xy i).2‖ ≤ ∑ j : Fin n, (‖(xy j).1‖ + ‖(xy j).2‖) := by
  exact bivariate_sum_single_le' xy i

/-!
## The Conditional-CDF Argument
-/

/-- The argument `(a - ρ v)/σ` of the conditional CDF, as a function of `v`. -/
def cdfInnerArg (a ρ σ : ℝ) : ℝ → ℝ := fun v => (a - ρ * v) / σ

/-- `cdfInnerArg a ρ σ` is differentiable. -/
lemma differentiable_cdfInnerArg (a ρ σ : ℝ) (_hσ : σ ≠ 0) :
    Differentiable ℝ (cdfInnerArg a ρ σ) := by
  intro v
  unfold cdfInnerArg
  apply DifferentiableAt.div_const
  apply DifferentiableAt.sub
  · exact differentiableAt_const a
  · exact differentiableAt_const ρ |>.mul differentiableAt_id

/-- The derivative of `cdfInnerArg a ρ σ` is the constant `-ρ/σ`. -/
lemma deriv_cdfInnerArg (a ρ σ : ℝ) (_hσ : σ ≠ 0) (v : ℝ) :
    deriv (cdfInnerArg a ρ σ) v = -ρ / σ := by
  unfold cdfInnerArg
  have h1 : deriv (fun v => a - ρ * v) v = -ρ := by
    have h_const : deriv (fun _ : ℝ => a) v = 0 := deriv_const v a
    have h_lin : deriv (fun v => ρ * v) v = ρ := by
      rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
    calc deriv (fun v => a - ρ * v) v
        = deriv (fun _ => a) v - deriv (fun v => ρ * v) v := by
            apply deriv_sub (differentiableAt_const _)
            exact (differentiableAt_const _).mul differentiableAt_id
      _ = 0 - ρ := by rw [h_const, h_lin]
      _ = -ρ := by ring
  simp only [deriv_div_const, h1]

/-!
## Resampling Coefficients
-/

/-- The coefficients of the resampling `Y = ρX + σZ`, `σ = √(1-ρ²)`, satisfy `σ² + ρ² = 1`;
this is why `(X, Y)` is a standard bivariate Gaussian with correlation `ρ` when `X`, `Z` are
independent standard Gaussians. -/
lemma gaussian_resampling_identity (ρ : ℝ) (hρ : |ρ| < 1) :
    let σ := Real.sqrt (1 - ρ^2)
    σ^2 + ρ^2 = 1 := by
  simp only
  have h_pos : 0 < 1 - ρ^2 := one_sub_sq_pos_of_abs_lt_one ρ hρ
  rw [Real.sq_sqrt (le_of_lt h_pos)]
  ring

/-!
## Positivity of `1 - ρ²`
-/

/-- For |ρ| < 1, we have σ² = 1 - ρ² > 0. -/
lemma sigma_sq_pos' (ρ : ℝ) (hρ : |ρ| < 1) : 0 < 1 - ρ^2 :=
  one_sub_sq_pos_of_abs_lt_one ρ hρ

/-- For |ρ| < 1, we have σ = √(1 - ρ²) > 0. -/
lemma sigma_pos' (ρ : ℝ) (hρ : |ρ| < 1) : 0 < Real.sqrt (1 - ρ^2) :=
  Real.sqrt_pos.mpr (sigma_sq_pos' ρ hρ)

/-- For |ρ| < 1, we have σ = √(1 - ρ²) ≠ 0. -/
lemma sigma_ne_zero' (ρ : ℝ) (hρ : |ρ| < 1) : Real.sqrt (1 - ρ^2) ≠ 0 :=
  ne_of_gt (sigma_pos' ρ hρ)

/-- For ρ ∈ (0, 1), we have σ² = 1 - ρ² > 0. -/
lemma sigma_sq_pos_of_mem_Ioo' (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) : 0 < 1 - ρ^2 := by
  have h : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ.2⟩
  exact sigma_sq_pos' ρ h

/-- For ρ ∈ (0, 1), we have σ = √(1 - ρ²) > 0. -/
lemma sigma_pos_of_mem_Ioo' (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) : 0 < Real.sqrt (1 - ρ^2) :=
  Real.sqrt_pos.mpr (sigma_sq_pos_of_mem_Ioo' ρ hρ)

end

end Gaussian
