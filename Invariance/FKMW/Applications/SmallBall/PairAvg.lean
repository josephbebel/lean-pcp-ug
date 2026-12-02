import Probability.Average.Lemmas
import Probability.Average.Basic

/-!
# Pair averages: second and fourth moments of differences

For independent uniform `S, T` on a finite type, `E (a S - a T)² = 2 Var a`, and
`E (a S - a T)⁴ = 2 E a⁴ + 6 (E a²)²` when `E a = 0`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Probability

open scoped BigOperators

section PairAvg

variable {α : Type*} [Fintype α] [Nonempty α]

/-- `E_{S,T} (a S - a T)² = 2 Var a`. -/
lemma avg_avg_sq_diff (a : α → ℝ) :
    avg (fun S => avg (fun T => (a S - a T) ^ 2)) = 2 * (avg (fun S => a S ^ 2) - (avg a) ^ 2) := by
  have h1 : ∀ S, avg (fun T => (a S - a T) ^ 2) =
      a S ^ 2 + (-2 * a S) * avg a + avg (fun T => a T ^ 2) := by
    intro S
    have : (fun T => (a S - a T) ^ 2) =
        fun T => (a S ^ 2 + (-2 * a S) * a T) + a T ^ 2 := by funext T; ring
    rw [this, avg_add, avg_add, avg_const, avg_mul_left]
  have h2 : (fun S => avg (fun T => (a S - a T) ^ 2)) =
      fun S => (a S ^ 2 + (-2 * avg a) * a S) + avg (fun T => a T ^ 2) := by
    funext S; rw [h1]; ring
  rw [h2, avg_add, avg_add, avg_const, avg_mul_left]
  ring

/-- `E_{S,T} (a S - a T)⁴ = 2 E a⁴ + 6 (E a²)²` for `E a = 0`. -/
lemma avg_avg_fourth_diff (a : α → ℝ) (h0 : avg a = 0) :
    avg (fun S => avg (fun T => (a S - a T) ^ 4)) =
      2 * avg (fun S => a S ^ 4) + 6 * (avg (fun S => a S ^ 2)) ^ 2 := by
  have h3 : avg (fun T => a T ^ 3) = avg (fun T => a T ^ 3) := rfl
  have h1 : ∀ S, avg (fun T => (a S - a T) ^ 4) =
      a S ^ 4 + 6 * avg (fun T => a T ^ 2) * a S ^ 2 +
        (-4 * avg (fun T => a T ^ 3)) * a S + avg (fun T => a T ^ 4) := by
    intro S
    have : (fun T => (a S - a T) ^ 4) = fun T =>
        (((a S ^ 4 + (-4 * a S ^ 3) * a T) + (6 * a S ^ 2) * a T ^ 2) +
          (-4 * a S) * a T ^ 3) + a T ^ 4 := by funext T; ring
    rw [this, avg_add, avg_add, avg_add, avg_add, avg_const, avg_mul_left, avg_mul_left,
      avg_mul_left, h0]
    ring
  have h2 : (fun S => avg (fun T => (a S - a T) ^ 4)) = fun S =>
      ((a S ^ 4 + (6 * avg (fun T => a T ^ 2)) * a S ^ 2) +
        (-4 * avg (fun T => a T ^ 3)) * a S) + avg (fun T => a T ^ 4) := by
    funext S; rw [h1]
  rw [h2, avg_add, avg_add, avg_add, avg_const, avg_mul_left, avg_mul_left, h0]
  ring

end PairAvg

end Applications

end

end Invariance.FKMW
