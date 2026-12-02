import Probability.Average.Lemmas

/-!
# `{0,1}`-valued averages

Elementary facts about the finite average `Probability.avg` of a function taking
only the values `0` and `1`: its average equals the average of its square, lies in `[0, 1]`, and
is at least its own square. They are used throughout the Fourier and zoom-level estimates of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open scoped BigOperators

/-- A `{0, 1}`-valued function `F` satisfies `E[F²] = E[F]`. -/
theorem avg_sq_eq_avg_of_forall_eq_zero_or_one
    {α : Type*} [Fintype α] (F : α → ℝ) (hF : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg (fun x : α => F x ^ 2) = Probability.avg F := by
  apply Probability.avg_eq_of_const
  intro x
  rcases hF x with hx | hx
  · rw [hx]
    ring
  · rw [hx]
    ring

/-- A `{0, 1}`-valued function has nonnegative average. -/
theorem avg_nonneg_of_forall_eq_zero_or_one
    {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ)
    (hF : ∀ x, F x = 0 ∨ F x = 1) :
    0 ≤ Probability.avg F := by
  apply Probability.avg_nonneg
  intro x
  rcases hF x with hx | hx <;> simp [hx]

/-- A `{0, 1}`-valued function has average at most one. -/
theorem avg_le_one_of_forall_eq_zero_or_one
    {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ)
    (hF : ∀ x, F x = 0 ∨ F x = 1) :
    Probability.avg F ≤ 1 := by
  calc
    Probability.avg F ≤ Probability.avg (fun _ : α => (1 : ℝ)) := by
      apply Probability.avg_le_avg
      intro x
      rcases hF x with hx | hx <;> simp [hx]
    _ = 1 := Probability.avg_const 1

/-- The square of the density of a `{0, 1}`-valued function is at most its density. -/
theorem avg_sq_le_avg_of_forall_eq_zero_or_one
    {α : Type*} [Fintype α] [Nonempty α] (F : α → ℝ)
    (hF : ∀ x, F x = 0 ∨ F x = 1) :
    (Probability.avg F) ^ 2 ≤ Probability.avg F := by
  have hnonneg := avg_nonneg_of_forall_eq_zero_or_one F hF
  have hle_one := avg_le_one_of_forall_eq_zero_or_one F hF
  nlinarith

end Grassmann.Pseudorandom
