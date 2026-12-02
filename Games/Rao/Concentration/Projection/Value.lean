import Games.Rao.Concentration.Projection.Theorem7

/-!
# Rao's concentration bound for the best strategy in a projection game

This file extends the fixed-strategy concentration bound for projection games
(`ProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta`)
to the best deterministic repeated strategy.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The bound of
`rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta` for the best
deterministic strategy of a projection game, for `n ≥ raoDensityEndpointLargeNThreshold c ε δ`. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (n : ℕ)
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hN : raoDensityEndpointLargeNThreshold c ε δ ≤ (n : ℝ))
    (hval : G.value ≤ 1 - ε) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact G.rawWinsAtLeastValue_le_of_forall_strategy (n := n)
    (m := Nat.ceil ((1 - ε + δ) * (n : ℝ))) (by
      intro σ
      exact G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
        n σ hc hε1 hδ hN hval)

end

end

end Games.Rao
