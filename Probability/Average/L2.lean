import Mathlib.Algebra.Order.Chebyshev
import Probability.Average.Lemmas

/-!
# Elementary finite `L¹`--`L²` comparison

On a nonempty finite type with the uniform average: `(E f)² ≤ E[f²]` and
`E|f| ≤ √(E[f²])`, both from Cauchy–Schwarz.
-/

noncomputable section

open scoped BigOperators

namespace Probability

/-- Jensen for squaring on a finite uniform probability space: `(E f)² ≤ E[f²]`. -/
theorem sq_avg_le_avg_sq_finite {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) :
    (avg f) ^ 2 ≤ avg (fun a => f a ^ 2) := by
  classical
  unfold avg
  have hcard : (0 : ℝ) < Fintype.card α := by positivity
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hCS
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos hcard 2) hcard).2
  have hscaled := mul_le_mul_of_nonneg_right hCS hcard.le
  nlinarith

/-- On a finite uniform probability space, `E|f| ≤ √(E[f²])` (Cauchy–Schwarz). -/
theorem avg_abs_le_sqrt_avg_sq_finite {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) :
    avg (fun a => |f a|) ≤ Real.sqrt (avg (fun a => f a ^ 2)) := by
  classical
  unfold avg
  have hcard : (0 : ℝ) < Fintype.card α := by positivity
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => |f a|) (fun _ => (1 : ℝ))
  simp only [one_pow, Finset.sum_const, Finset.card_univ, mul_one, sq_abs,
    nsmul_eq_mul] at hCS
  have hsumNonneg : 0 ≤ ∑ a : α, |f a| := by positivity
  have hsqNonneg : 0 ≤ ∑ a : α, f a ^ 2 := by positivity
  rw [Real.le_sqrt (div_nonneg hsumNonneg hcard.le) (div_nonneg hsqNonneg hcard.le)]
  rw [div_pow]
  apply (div_le_div_iff₀ (pow_pos hcard 2) hcard).2
  have hscaled := mul_le_mul_of_nonneg_right hCS hcard.le
  nlinarith

end Probability
