import Probability.FDist.IidBlock
import Games.Projection.Edge.Completeness

/-!
# Block repetition for edge-sampled games

Rao's argument that passes from large `n` to all `n` uses the fact that a strategy for the
`r`-fold repetition of `G^n` can be read as a strategy for `G^(r * n)` by flattening the block
and coordinate indices.  This file proves the resulting block lower bound
`value(G^n)^r ≤ value(G^(r·n))` for edge-sampled projection games and edge-sampled unique games.
-/

namespace Games

noncomputable section

namespace EdgeProjectionGame
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Flatten a deterministic strategy for `(G^n)^r` into a strategy for `G^(r * n)`. -/
def flattenBlockStrategy
    (r n : ℕ)
    (σ : Strategy (Fin r → Fin n → X) (Fin r → Fin n → Y)
      (Fin r → Fin n → A) (Fin r → Fin n → B)) :
    Strategy (Fin (r * n) → X) (Fin (r * n) → Y)
      (Fin (r * n) → A) (Fin (r * n) → B) :=
  (fun xs => finBlockEquiv r n A (σ.1 ((finBlockEquiv r n X).symm xs)),
    fun ys => finBlockEquiv r n B (σ.2 ((finBlockEquiv r n Y).symm ys)))

/-- Flattening preserves the coordinatewise repeated win event. -/
theorem rawRepeatWins_flattenBlockStrategy_iff
    (G : EdgeProjectionGame X Y A B E) (r n : ℕ)
    (σ : Strategy (Fin r → Fin n → X) (Fin r → Fin n → Y)
      (Fin r → Fin n → A) (Fin r → Fin n → B))
    (ess : Fin r → Fin n → E) :
    (G.parallelRepeat n).rawRepeatWins r σ ess ↔
      G.rawRepeatWins (r * n) (flattenBlockStrategy r n σ) (finBlockEquiv r n E ess) := by
  have hx :
      (finBlockEquiv r n X).symm (fun k : Fin (r * n) => G.left (ess k.divNat k.modNat)) =
        (fun i j => G.left (ess i j)) := by
    exact finBlockEquiv_symm_divNat_modNat (fun i j => G.left (ess i j))
  have hy :
      (finBlockEquiv r n Y).symm (fun k : Fin (r * n) => G.right (ess k.divNat k.modNat)) =
        (fun i j => G.right (ess i j)) := by
    exact finBlockEquiv_symm_divNat_modNat (fun i j => G.right (ess i j))
  rw [(G.parallelRepeat n).rawRepeatWins_iff, G.rawRepeatWins_iff]
  constructor
  · intro h k
    have hk := congrFun (h k.divNat) k.modNat
    simp [flattenBlockStrategy, hx, hy] at hk ⊢
    exact hk
  · intro h i
    funext j
    have hk := h (finProdFinEquiv (i, j))
    simp [flattenBlockStrategy, hx, hy] at hk ⊢
    exact hk

/-- The block-flattened strategy has the same win probability. -/
theorem parallelRepeat_block_winProb_eq_flatten
    (G : EdgeProjectionGame X Y A B E) (r n : ℕ)
    (σ : Strategy (Fin r → Fin n → X) (Fin r → Fin n → Y)
      (Fin r → Fin n → A) (Fin r → Fin n → B)) :
    ((G.parallelRepeat n).parallelRepeat r).winProb σ =
      (G.parallelRepeat (r * n)).winProb (flattenBlockStrategy r n σ) := by
  classical
  calc
    ((G.parallelRepeat n).parallelRepeat r).winProb σ
        = (FDist.iid (FDist.iid G.q n) r).prob
            (fun ess => (G.parallelRepeat n).rawRepeatWins r σ ess) := by
          rfl
    _ = ((FDist.iid (FDist.iid G.q n) r).map (finBlockEquiv r n E)).prob
            (fun es => G.rawRepeatWins (r * n) (flattenBlockStrategy r n σ) es) := by
          rw [FDist.prob_map_preimage]
          exact FDist.prob_congr _ (fun ess =>
            rawRepeatWins_flattenBlockStrategy_iff G r n σ ess)
    _ = (FDist.iid G.q (r * n)).prob
            (fun es => G.rawRepeatWins (r * n) (flattenBlockStrategy r n σ) es) := by
          rw [FDist.iid_iid_flatten]
    _ = (G.parallelRepeat (r * n)).winProb (flattenBlockStrategy r n σ) := by
          rfl

/-- The value of `(G^n)^r` is at most the value of the flattened repetition `G^(r * n)`. -/
theorem parallelRepeat_block_value_le_flatten
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (r n : ℕ) :
    ((G.parallelRepeat n).parallelRepeat r).value ≤ (G.parallelRepeat (r * n)).value := by
  classical
  apply ((G.parallelRepeat n).parallelRepeat r).value_le_of_forall_strategy
  intro σ
  rw [parallelRepeat_block_winProb_eq_flatten]
  exact (G.parallelRepeat (r * n)).strategyValue_le_value (flattenBlockStrategy r n σ)

/-- `value(G^n)^r ≤ value(G^(r·n))`: an optimal strategy for `G^n`, played independently on
each of `r` blocks of `n` coordinates, is a strategy for `G^(r·n)`. -/
theorem parallelRepeat_value_pow_le_parallelRepeat_mul_value
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B] (r n : ℕ) :
    (G.parallelRepeat n).value ^ r ≤ (G.parallelRepeat (r * n)).value := by
  exact le_trans ((G.parallelRepeat n).value_pow_le_parallelRepeat_value r)
    (G.parallelRepeat_block_value_le_flatten r n)

end EdgeProjectionGame

namespace EdgeUniqueGame

variable {X Y S E : Type*}
variable [Fintype X] [Fintype Y] [Fintype S] [Fintype E]

/-- The block lower bound `value(G^n)^r ≤ value(G^(r·n))` for edge-sampled unique games. -/
theorem parallelRepeat_value_pow_le_parallelRepeat_mul_value
    (G : EdgeUniqueGame X Y S E) [Nonempty S] (r n : ℕ) :
    (G.parallelRepeat n).value ^ r ≤ (G.parallelRepeat (r * n)).value := by
  simpa [EdgeUniqueGame.value] using
    EdgeProjectionGame.parallelRepeat_value_pow_le_parallelRepeat_mul_value
      (G := G.toEdgeProjectionGame) r n

end EdgeUniqueGame

end

end Games
