import Games.Projection.ToEdge
import Games.Rao.Concentration.Theorem7Paper
import Games.Rao.Concentration.Projection.Defs

/-!
# Rao's concentration bound for projection games, for large `n`

This file transfers the concentration bound for edge-sampled projection games (Theorem 7 of Anup
Rao, *Parallel Repetition in Projection Games and a Concentration Bound*) to projection games, via
the canonical edge-sampled presentation `ProjectionGame.toEdge`, which has the same coordinate wins.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- A coordinate is won in `G.toEdge` iff it is won in `G`. -/
@[simp]
theorem _root_.Games.ProjectionGame.toEdge_rawCoordinateWins
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) (i : Fin n) :
    G.toEdge.rawCoordinateWins n σ q i ↔ G.rawCoordinateWins n σ q i := by
  rfl

/-- `G.toEdge` and `G` have the same set of won coordinates. -/
@[simp]
theorem _root_.Games.ProjectionGame.toEdge_rawWonSet
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (q : Fin n → X × Y) :
    G.toEdge.rawWonSet n σ q = G.rawWonSet n σ q := by
  rfl

/-- `G.toEdge` and `G` have the same probability of winning at least `m` coordinates. -/
@[simp]
theorem _root_.Games.ProjectionGame.toEdge_rawWinsAtLeastProb
    (G : ProjectionGame X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) :
    G.toEdge.rawWinsAtLeastProb n σ m = G.rawWinsAtLeastProb n σ m := by
  rfl

/-- Concentration for a fixed deterministic strategy in a projection game of value at most
`1 - ε`: if `1 ≤ c`, `ε ≤ 1`, `0 < δ` and `raoDensityEndpointLargeNThreshold c ε δ ≤ n`, then `σ`
wins at least `⌈(1 - ε + δ) n⌉` coordinates with probability at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ² / 320000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hN : raoDensityEndpointLargeNThreshold c ε δ ≤ (n : ℝ))
    (hval : G.value ≤ 1 - ε) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  rw [← G.toEdge_rawWinsAtLeastProb n σ]
  exact EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
    (G := G.toEdge) n σ hc hε1 hδ hN (by simpa using hval)

end

end

end Games.Rao
