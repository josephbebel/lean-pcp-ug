import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Gaussian.OU.Kernel
open Finset

/-!
# Exponential bounds for the regularization estimates

Elementary bounds used in the domination arguments for the regularized functions: products
`∏ᵢ exp(c |yᵢ|)`, the sup norm bounded by `∑ᵢ |yᵢ|`, and `1 + ‖y‖ ≤ ∏ᵢ exp(|yᵢ|)`, together with
polynomial-in-norm bounds on balls in terms of such exponential products.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory
open scoped Topology

noncomputable section

namespace Regularization


/-! ## Exponential and norm bounds -/

/-- Product of exponentials is nonnegative. -/
lemma prod_exp_abs_nonneg {n : ℕ} (c : ℝ) (y : Fin n → ℝ) :
    0 ≤ ∏ i : Fin n, Real.exp (c * |y i|) :=
  Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)

/-- Product of exponentials merges: `(∏ exp(a|yᵢ|)) * (∏ exp(b|yᵢ|)) = ∏ exp((a+b)|yᵢ|)`. -/
lemma prod_exp_abs_mul {n : ℕ} (a b : ℝ) (y : Fin n → ℝ) :
    (∏ i : Fin n, Real.exp (a * |y i|)) * (∏ i : Fin n, Real.exp (b * |y i|)) =
      ∏ i : Fin n, Real.exp ((a + b) * |y i|) := by
  simp only [← Finset.prod_mul_distrib, ← Real.exp_add, add_mul]

/-- Norm bound for x in ball: `x ∈ ball x₀ 1 → ‖x‖ ≤ ‖x₀‖ + 1`. -/
lemma norm_le_add_one_of_mem_ball {E : Type*} [SeminormedAddCommGroup E]
    {x₀ x : E} (hx : x ∈ Metric.ball x₀ 1) : ‖x‖ ≤ ‖x₀‖ + 1 := by
  have h1 : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
    have := norm_add_le x₀ (x - x₀)
    simp only [add_sub_cancel] at this
    exact this
  have h2 : ‖x - x₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  linarith

/-- Pi norm is bounded by sum of absolute values. -/
lemma pi_norm_le_sum_abs {n : ℕ} (y : Fin n → ℝ) : ‖y‖ ≤ ∑ i : Fin n, |y i| := by
  have hr : 0 ≤ ∑ i : Fin n, |y i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  refine (pi_norm_le_iff_of_nonneg hr).mpr ?_
  intro i
  have h1 : |y i| ≤ ∑ j : Fin n, |y j| :=
    Finset.single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  simp only [Real.norm_eq_abs]
  exact h1

/-- `1 + ‖y‖ ≤ ∏ i, exp(|y i|)` for finite-dimensional vectors. -/
lemma one_add_norm_le_prod_exp_abs {n : ℕ} (y : Fin n → ℝ) :
    1 + ‖y‖ ≤ ∏ i : Fin n, Real.exp (1 * |y i|) := by
  have h1 : 1 + ‖y‖ ≤ Real.exp ‖y‖ := by linarith [add_one_le_exp ‖y‖]
  have h2 : Real.exp ‖y‖ ≤ Real.exp (∑ i : Fin n, |y i|) :=
    Real.exp_le_exp.mpr (pi_norm_le_sum_abs y)
  have h3 : Real.exp (∑ i : Fin n, |y i|) = ∏ i : Fin n, Real.exp (1 * |y i|) := by
    simp [Real.exp_sum]
  exact h1.trans (h2.trans_eq h3)

/-- `1 + ‖y‖ + ‖x‖ ≤ (1 + ‖x₀‖ + 1) * ∏ i, exp(|yᵢ|)` when `x ∈ ball x₀ 1`. -/
lemma norm_poly_le_prod_exp_bound {n : ℕ} {x₀ x y : Fin n → ℝ}
    (hx : x ∈ Metric.ball x₀ 1) :
    (1 + ‖y‖ + ‖x‖) ≤ (1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)) := by
  have hx0 : ‖x‖ ≤ ‖x₀‖ + 1 := norm_le_add_one_of_mem_ball hx
  have hy_exp : 1 + ‖y‖ ≤ ∏ i : Fin n, Real.exp (1 * |y i|) := one_add_norm_le_prod_exp_abs y
  have hsum : 1 + ‖y‖ + ‖x‖ ≤ (1 + ‖x₀‖ + 1) * (1 + ‖y‖) := by
    have hmul : 1 + ‖y‖ + ‖x‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
      nlinarith [norm_nonneg x, norm_nonneg y]
    have hx' : 1 + ‖x‖ ≤ 1 + ‖x₀‖ + 1 := by linarith
    exact hmul.trans (mul_le_mul_of_nonneg_right hx' (by positivity))
  exact hsum.trans (mul_le_mul_of_nonneg_left hy_exp (by nlinarith [norm_nonneg x₀]))

/-- `1 + ‖x‖ + ‖y‖ ≤ (1 + ‖x₀‖ + 1) * ∏ i, exp(|yᵢ|)` when `x ∈ ball x₀ 1` (the summands of
`norm_poly_le_prod_exp_bound` in the other order). -/
lemma norm_poly_le_prod_exp_bound' {n : ℕ} {x₀ x y : Fin n → ℝ}
    (hx : x ∈ Metric.ball x₀ 1) :
    (1 + ‖x‖ + ‖y‖) ≤ (1 + ‖x₀‖ + 1) * (∏ i : Fin n, Real.exp (1 * |y i|)) := by
  have h := norm_poly_le_prod_exp_bound (y := y) hx
  linarith

end Regularization

end

end Gaussian
