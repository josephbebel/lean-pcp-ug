import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Probability.Average.L2

/-!
# Triangle inequalities for finite uniform L2 averages

This file proves Cauchy--Schwarz and Minkowski-style bounds directly for `Probability.avg`.
The squared formulations avoid introducing a separate normed-space structure on finite
functions.
-/

noncomputable section

open scoped BigOperators

namespace Probability

/-- Cauchy--Schwarz for the uniform average, in squared form. -/
theorem avg_mul_sq_le_avg_sq_mul_avg_sq {alpha : Type*}
    [Fintype alpha] [Nonempty alpha] (f g : alpha → ℝ) :
    avg (fun x ↦ f x * g x) ^ 2 ≤
      avg (fun x ↦ f x ^ 2) * avg (fun x ↦ g x ^ 2) := by
  classical
  have hcard : (0 : ℝ) < Fintype.card alpha := by positivity
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  unfold avg
  rw [div_pow]
  calc
    ( ∑ x, f x * g x) ^ 2 / (Fintype.card alpha : ℝ) ^ 2 ≤
        ((∑ x, f x ^ 2) * ∑ x, g x ^ 2) / (Fintype.card alpha : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hCS (sq_nonneg _)
    _ = ((∑ x, f x ^ 2) / (Fintype.card alpha : ℝ)) *
        ((∑ x, g x ^ 2) / (Fintype.card alpha : ℝ)) := by
      field_simp [ne_of_gt hcard]

/-- If two functions have second moments bounded by `a^2` and `b^2`, their average
product is at most `a * b`. -/
theorem avg_mul_le_mul_of_avg_sq_le {alpha : Type*}
    [Fintype alpha] [Nonempty alpha]
    (f g : alpha → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : avg (fun x ↦ f x ^ 2) ≤ a ^ 2)
    (hg : avg (fun x ↦ g x ^ 2) ≤ b ^ 2) :
    avg (fun x ↦ f x * g x) ≤ a * b := by
  let F2avg := avg (fun x ↦ f x ^ 2)
  let G2avg := avg (fun x ↦ g x ^ 2)
  let cross := avg (fun x ↦ f x * g x)
  have hFnonneg : 0 ≤ F2avg := Probability.avg_nonneg (fun x ↦ sq_nonneg (f x))
  have hGnonneg : 0 ≤ G2avg := Probability.avg_nonneg (fun x ↦ sq_nonneg (g x))
  have hCS : cross ^ 2 ≤ F2avg * G2avg := avg_mul_sq_le_avg_sq_mul_avg_sq f g
  have hproduct : F2avg * G2avg ≤ a ^ 2 * b ^ 2 := by
    calc
      F2avg * G2avg ≤ a ^ 2 * G2avg :=
        mul_le_mul_of_nonneg_right hf hGnonneg
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_left hg (sq_nonneg a)
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  by_cases hcross : cross ≤ 0
  · exact le_trans hcross hab
  · have hcrossPos : 0 < cross := lt_of_not_ge hcross
    nlinarith [sq_nonneg (a * b)]

/-- Two-term finite `L2` triangle inequality in squared-moment form. -/
theorem avg_sq_add_le_sq_add_bounds {alpha : Type*}
    [Fintype alpha] [Nonempty alpha]
    (f g : alpha → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : avg (fun x ↦ f x ^ 2) ≤ a ^ 2)
    (hg : avg (fun x ↦ g x ^ 2) ≤ b ^ 2) :
    avg (fun x ↦ (f x + g x) ^ 2) ≤ (a + b) ^ 2 := by
  have hcross := avg_mul_le_mul_of_avg_sq_le f g a b ha hb hf hg
  have hexpand : avg (fun x ↦ (f x + g x) ^ 2) =
      avg (fun x ↦ f x ^ 2) +
        2 * avg (fun x ↦ f x * g x) + avg (fun x ↦ g x ^ 2) := by
    calc
      avg (fun x ↦ (f x + g x) ^ 2) =
          avg (fun x ↦ f x ^ 2 + 2 * (f x * g x) + g x ^ 2) := by
        apply congrArg avg
        funext x
        ring
      _ = avg (fun x ↦ f x ^ 2) +
          avg (fun x ↦ 2 * (f x * g x)) + avg (fun x ↦ g x ^ 2) := by
        rw [avg_add, avg_add]
      _ = avg (fun x ↦ f x ^ 2) +
          2 * avg (fun x ↦ f x * g x) + avg (fun x ↦ g x ^ 2) := by
        rw [avg_mul_left]
  rw [hexpand]
  nlinarith

/-- Three-term finite `L2` triangle inequality in squared-moment form. -/
theorem avg_sq_add_add_le_sq_add_add_bounds {alpha : Type*}
    [Fintype alpha] [Nonempty alpha]
    (f g h : alpha → ℝ) (a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hf : avg (fun x ↦ f x ^ 2) ≤ a ^ 2)
    (hg : avg (fun x ↦ g x ^ 2) ≤ b ^ 2)
    (hh : avg (fun x ↦ h x ^ 2) ≤ c ^ 2) :
    avg (fun x ↦ (f x + g x + h x) ^ 2) ≤ (a + b + c) ^ 2 := by
  have hfg := avg_sq_add_le_sq_add_bounds f g a b ha hb hf hg
  exact avg_sq_add_le_sq_add_bounds
    (fun x ↦ f x + g x) h (a + b) c (add_nonneg ha hb) hc hfg hh

end Probability
