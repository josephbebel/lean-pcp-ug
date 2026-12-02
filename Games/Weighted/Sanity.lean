import Games.Weighted.LabelCoverBridge

/-!
# A numeric witness for the label-cover agreement theorem

`Games.winProb_toGame` equates the acceptance probability of `toGame G` at the strategy of an
assignment with the uniform `Games.LabelCover.value` of that assignment.  This file evaluates both
sides on a concrete instance, to check that they are not degenerate (constantly `0` or `1`).
`Gex` is a label cover with two edges of which the assignment `cex` satisfies exactly one; its
value is `1/2` by direct computation (`gex_value`), and so the translated game's acceptance
probability is also `1/2` (`gex_winProb`).
-/

namespace Games

open Games

noncomputable section

/-- Two edges `(0, 0)` and `(1, 0)`; only the first carries a satisfiable constraint. -/
def Gex : LabelCover (Fin 2) (Fin 1) (Fin 2) (Fin 1) where
  edges := Finset.univ
  constraint := fun e => if e.1 = 0 then {(0, 0)} else ∅
  edges_nonempty := Finset.univ_nonempty

/-- The all-`0` assignment, which satisfies the first edge and not the second. -/
def cex : LabelCover.Assignment Gex where
  labelA := fun _ => 0
  labelB := fun _ => 0

theorem gex_numSatisfied : Gex.numSatisfied cex = 1 := by decide

theorem gex_card : Gex.edges.card = 2 := by decide

/-- The uniform `LabelCover` value is `1/2` — neither `0` nor `1`. -/
theorem gex_value : Gex.value cex = 1 / 2 := by
  rw [LabelCover.value, gex_numSatisfied, gex_card]
  norm_num

/-- The weighted game's acceptance probability is the same `1/2`. -/
theorem gex_winProb : (toGame Gex).winProb (toStrategy cex) = 1 / 2 := by
  rw [winProb_toGame]
  exact gex_value

end

end Games
