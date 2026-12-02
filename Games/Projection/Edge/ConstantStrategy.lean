import Games.Projection.Edge.Basic
import Probability.FDist.MapBind

/-!
# The uniform-alphabet lower bound for projection games

Even for a fixed right strategy, some constant left reply wins at least
the reciprocal of the size of the left alphabet.
-/

namespace Games.EdgeProjectionGame

open scoped BigOperators

noncomputable section

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

theorem exists_constant_left_reply_ge_inv_card [Nonempty A]
    (G : EdgeProjectionGame X Y A B E) (b : Y → B) :
    ∃ a : A, 1 / (Fintype.card A : ℝ) ≤ G.winProb (fun _ => a, b) := by
  classical
  let law := G.q.map (fun e => G.proj e (b (G.right e)))
  have hsum : ∑ a : A, (law.p a : ℝ) = 1 := by exact_mod_cast law.mass_one
  have hcard : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hconst : ∑ _ : A, 1 / (Fintype.card A : ℝ) = 1 := by
    simp [nsmul_eq_mul, hcard]
  obtain ⟨a, -, ha⟩ := Finset.exists_le_of_sum_le
    (f := fun _ : A => 1 / (Fintype.card A : ℝ)) (g := fun a => (law.p a : ℝ))
    Finset.univ_nonempty (by rw [hconst, hsum])
  refine ⟨a, ha.trans_eq ?_⟩
  rw [show law.p a = G.q.probNNReal (fun e => G.proj e (b (G.right e)) = a)
    from Probability.FDist.map_apply _ _ _]
  change G.q.prob (fun e => G.proj e (b (G.right e)) = a) =
    G.q.prob (fun e => a = G.proj e (b (G.right e)))
  exact G.q.prob_congr (fun _ => eq_comm)

theorem inv_card_left_le_value [Nonempty A] [Nonempty B]
    (G : EdgeProjectionGame X Y A B E) : 1 / (Fintype.card A : ℝ) ≤ G.value := by
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨a, ha⟩ := G.exists_constant_left_reply_ge_inv_card (fun _ => b)
  exact ha.trans (G.strategyValue_le_value (fun _ => a, fun _ => b))

end

end Games.EdgeProjectionGame
