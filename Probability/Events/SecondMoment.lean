import Probability.Average.L2Triangle
import Probability.Events.Basic

/-!
# Lower tail-probability bounds from moments

The Paley–Zygmund inequality uses a first and second moment. When the
statistic has a known upper bound, splitting at the threshold also gives a
bound from the first moment alone.
-/

namespace Probability

noncomputable section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem avg_sq_pos_of_avg_pos (f : Ω → ℝ) (h : 0 < avg f) :
    0 < avg (fun x => f x ^ 2) := by
  have hCS := avg_mul_sq_le_avg_sq_mul_avg_sq f (fun _ => 1)
  have hsq : avg f ^ 2 ≤ avg (fun x => f x ^ 2) := by
    simpa only [mul_one, one_pow, avg_const] using hCS
  exact (sq_pos_of_pos h).trans_le hsq

/-- Paley–Zygmund on a nonempty finite uniform sample space. -/
theorem paleyZygmund (f : Ω → ℝ) (hmean : 0 < avg f) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    (1 - c) ^ 2 * avg f ^ 2 / avg (fun x => f x ^ 2) ≤
      eventProb (fun x => c * avg f ≤ f x) := by
  classical
  let I (x : Ω) := if c * avg f ≤ f x then (1 : ℝ) else 0
  have hsplit : avg f ≤ c * avg f + avg (fun x => f x * I x) := by
    rw [← avg_const_add]
    apply avg_le_avg
    intro x
    by_cases hx : c * avg f ≤ f x
    · simpa [I, hx] using le_add_of_nonneg_left (a := f x) (mul_nonneg hc₀ hmean.le)
    · simpa [I, hx] using le_of_not_ge hx
  have hlow : (1 - c) * avg f ≤ avg (fun x => f x * I x) := by
    rw [sub_mul, one_mul]
    exact sub_le_iff_le_add'.2 hsplit
  have hlow₀ : 0 ≤ (1 - c) * avg f := mul_nonneg (sub_nonneg.mpr hc₁) hmean.le
  have hCS := avg_mul_sq_le_avg_sq_mul_avg_sq f I
  have hI : (fun x => I x ^ 2) = I := by
    funext x
    by_cases hx : c * avg f ≤ f x <;> simp [I, hx]
  rw [hI] at hCS
  apply (div_le_iff₀ (avg_sq_pos_of_avg_pos f hmean)).2
  change _ ≤ avg I * _
  rw [mul_comm (avg I), ← mul_pow]
  exact (pow_le_pow_left₀ hlow₀ hlow 2).trans hCS

/-- Splitting a bounded statistic at a threshold bounds the mean by the
threshold plus the remaining range times the upper-tail probability. -/
theorem avg_sub_le_mul_eventProb_of_bounded (f : Ω → ℝ) {t M : ℝ}
    (hM : ∀ x, f x ≤ M) :
    avg f - t ≤ (M - t) * eventProb (fun x => t ≤ f x) := by
  classical
  apply sub_le_iff_le_add'.2
  let I (x : Ω) := if t ≤ f x then (1 : ℝ) else 0
  change avg f ≤ t + (M - t) * avg I
  rw [← avg_mul_left, ← avg_const_add]
  apply avg_le_avg
  intro x
  by_cases hx : t ≤ f x
  · have h : t + (M - t) * I x = M := by simp [I, hx]
    rw [h]
    exact hM x
  · simpa [I, hx] using le_of_not_ge hx

end

end Probability
