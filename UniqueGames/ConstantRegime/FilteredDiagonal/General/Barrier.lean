import UniqueGames.ConstantRegime.FilteredDiagonal.Obstruction

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Barrier

Quantitative obstruction corollaries for the general filtered-diagonal note.

This file packages the event-theoretic lower bounds from `FilteredDiagonalObstruction` into the
exact `1 - 2 ε` and `1 - 3 ε` forms that appear in the note's barrier discussion.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

section EventBarrier

variable {α : Type*} [Fintype α] [Nonempty α]

theorem avg_indicator_pair_containing_intersection_ge_one_sub_two_mul
    (A B Z : α → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred Z]
    (ε : ℝ)
    (hcontain : ∀ x, A x → B x → Z x)
    (hA : 1 - ε ≤ avg (fun x : α => if A x then (1 : ℝ) else 0))
    (hB : 1 - ε ≤ avg (fun x : α => if B x then (1 : ℝ) else 0)) :
    1 - 2 * ε ≤ avg (fun x : α => if Z x then (1 : ℝ) else 0) := by
  have hZ :=
    avg_indicator_pair_containing_intersection_ge_sum_sub_one
      (A := A) (B := B) (Z := Z) hcontain
  linarith

theorem avg_indicator_triple_containing_intersection_ge_one_sub_three_mul'
    (A B C Z : α → Prop)
    [DecidablePred A] [DecidablePred B] [DecidablePred C] [DecidablePred Z]
    (ε : ℝ)
    (hcontain : ∀ x, A x → B x → C x → Z x)
    (hA : 1 - ε ≤ avg (fun x : α => if A x then (1 : ℝ) else 0))
    (hB : 1 - ε ≤ avg (fun x : α => if B x then (1 : ℝ) else 0))
    (hC : 1 - ε ≤ avg (fun x : α => if C x then (1 : ℝ) else 0)) :
    1 - 3 * ε ≤ avg (fun x : α => if Z x then (1 : ℝ) else 0) := by
  exact avg_indicator_triple_containing_intersection_ge_one_sub_three_mul
    (A := A) (B := B) (C := C) (Z := Z) ε hcontain hA hB hC

end EventBarrier

end

end UniqueGames.ConstantRegime
