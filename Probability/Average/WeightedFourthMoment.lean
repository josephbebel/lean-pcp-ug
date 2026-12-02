import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Probability.Average.L2Triangle

/-!
# Weighted fourth moments for finite averages

Two applications of Cauchy–Schwarz give the fourth-power form of Hölder's
inequality for a nonnegative weight. The complex version applies the real
inequality to the pointwise norm.
-/

noncomputable section

open scoped BigOperators

namespace Probability

/-- Weighted Cauchy–Schwarz for a finite uniform average. -/
theorem avg_weighted_mul_sq_le {α : Type*} [Fintype α] [Nonempty α]
    (w f : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    avg (fun x => w x * f x) ^ 2 ≤ avg w * avg (fun x => w x * f x ^ 2) := by
  have hs (x : α) : (Real.sqrt (w x)) ^ 2 = w x := Real.sq_sqrt (hw x)
  have hmul : (fun x => Real.sqrt (w x) * (Real.sqrt (w x) * f x)) =
      (fun x => w x * f x) := by
    funext x
    rw [← mul_assoc, ← pow_two, hs]
  have hsq : (fun x => (Real.sqrt (w x) * f x) ^ 2) =
      (fun x => w x * f x ^ 2) := by
    funext x
    rw [mul_pow, hs]
  simpa only [hmul, hsq, funext hs] using
    avg_mul_sq_le_avg_sq_mul_avg_sq (fun x => Real.sqrt (w x))
      (fun x => Real.sqrt (w x) * f x)

/-- Fourth-power Hölder for a nonnegative weight. -/
theorem avg_weighted_mul_pow_four_le {α : Type*} [Fintype α] [Nonempty α]
    (w f : α → ℝ) (hw : ∀ x, 0 ≤ w x) :
    avg (fun x => w x * f x) ^ 4 ≤ avg w ^ 3 * avg (fun x => w x * f x ^ 4) := by
  let mass := avg w
  let first := avg (fun x => w x * f x)
  let second := avg (fun x => w x * f x ^ 2)
  let fourth := avg (fun x => w x * f x ^ 4)
  have h₂ : first ^ 2 ≤ mass * second := avg_weighted_mul_sq_le w f hw
  have h₄ : second ^ 2 ≤ mass * fourth := by
    have hp : (fun x => w x * (f x ^ 2) ^ 2) = (fun x => w x * f x ^ 4) := by
      funext x
      exact congrArg (w x * ·) (pow_mul (f x) 2 2).symm
    have h := avg_weighted_mul_sq_le w (fun x => f x ^ 2) hw
    rw [hp] at h
    exact h
  change first ^ 4 ≤ mass ^ 3 * fourth
  calc
    first ^ 4 = (first ^ 2) ^ 2 := by ring
    _ ≤ (mass * second) ^ 2 := pow_le_pow_left₀ (sq_nonneg first) h₂ 2
    _ = mass ^ 2 * second ^ 2 := mul_pow _ _ _
    _ ≤ mass ^ 2 * (mass * fourth) := mul_le_mul_of_nonneg_left h₄ (sq_nonneg mass)
    _ = mass ^ 3 * fourth := by ring

/-- A weight valued in `[0, 1]` bounds the correlation by the unweighted fourth moment. -/
theorem avg_weighted_mul_pow_four_le_unweighted {α : Type*} [Fintype α] [Nonempty α]
    (w f : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) :
    avg (fun x => w x * f x) ^ 4 ≤ avg w ^ 3 * avg (fun x => f x ^ 4) := by
  refine (avg_weighted_mul_pow_four_le w f hw).trans
    (mul_le_mul_of_nonneg_left (avg_le_avg ?_) (pow_nonneg (avg_nonneg hw) 3))
  intro x
  exact mul_le_of_le_one_left (by positivity) (hw₁ x)

/-- Fourth-power Hölder for the complex average with a nonnegative real weight. -/
theorem norm_weighted_complex_avg_pow_four_le {α : Type*} [Fintype α] [Nonempty α]
    (w : α → ℝ) (f : α → ℂ) (hw : ∀ x, 0 ≤ w x) :
    ‖(∑ x, (w x : ℂ) * f x) / (Fintype.card α : ℂ)‖ ^ 4 ≤
      avg w ^ 3 * avg (fun x => w x * ‖f x‖ ^ 4) := by
  have hnorm : ‖(∑ x, (w x : ℂ) * f x) / (Fintype.card α : ℂ)‖ ≤
      avg (fun x => w x * ‖f x‖) := by
    rw [norm_div, Complex.norm_natCast]
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      ‖∑ x, (w x : ℂ) * f x‖ ≤ ∑ x, ‖(w x : ℂ) * f x‖ := norm_sum_le _ _
      _ = ∑ x, w x * ‖f x‖ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw x)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 4).trans
    (avg_weighted_mul_pow_four_le w (fun x => ‖f x‖) hw)

/-- The complex correlation with a weight in `[0, 1]` is controlled by the
unweighted fourth moment. -/
theorem norm_weighted_complex_avg_pow_four_le_unweighted {α : Type*}
    [Fintype α] [Nonempty α] (w : α → ℝ) (f : α → ℂ)
    (hw : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) :
    ‖(∑ x, (w x : ℂ) * f x) / (Fintype.card α : ℂ)‖ ^ 4 ≤
      avg w ^ 3 * avg (fun x => ‖f x‖ ^ 4) := by
  refine (norm_weighted_complex_avg_pow_four_le w f hw).trans
    (mul_le_mul_of_nonneg_left (avg_le_avg ?_) (pow_nonneg (avg_nonneg hw) 3))
  intro x
  exact mul_le_of_le_one_left (by positivity) (hw₁ x)

end Probability
