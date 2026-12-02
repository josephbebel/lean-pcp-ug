import Games.Rao.Concentration.LargeEnough
import Games.Rao.Concentration.Randomized

/-!
# Natural-number threshold for Rao's concentration bound with shared randomness

This file states the shared-randomness concentration bound (Anup Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*) for all `n ≥ raoDensityEndpointLargeNIndex c ε δ`, the
same natural-number threshold as for deterministic strategies, for edge-sampled projection games
and for projection games.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Probability

variable {X Y A B E R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype R]

/-- The shared-randomness concentration bound for an edge-sampled projection game, for every
`n ≥ raoDensityEndpointLargeNIndex c ε δ`. -/
theorem _root_.Games.EdgeProjectionGame.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_index
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hn : raoDensityEndpointLargeNIndex c ε δ ≤ n)
    (hval : G.value ≤ 1 - ε) :
    (∑ r, (ρ.p r : ℝ) *
        G.rawWinsAtLeastProb n (sa r, sb r)
          (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact G.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
    ρ n sa sb hc hε1 hδ (raoDensityEndpointLargeNThreshold_le_nat_of_index_le hn) hval

/-- There is `N` such that for every `n ≥ N` and every strategy with finite shared randomness, the
shared-randomness concentration bound for an edge-sampled projection game holds. -/
theorem _root_.Games.EdgeProjectionGame.exists_largeN_randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (ρ : FDist R)
        (sa : R → (Fin n → X) → (Fin n → A))
        (sb : R → (Fin n → Y) → (Fin n → B)),
        (∑ r, (ρ.p r : ℝ) *
            G.rawWinsAtLeastProb n (sa r, sb r)
              (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
          2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
            ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoDensityEndpointLargeNIndex c ε δ, ?_⟩
  intro n hn ρ sa sb
  exact G.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_index
    ρ n sa sb hc hε1 hδ hn hval

end

section
open Probability

variable {X Y A B R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R]

/-- The shared-randomness concentration bound for a projection game, for every
`n ≥ raoDensityEndpointLargeNIndex c ε δ`. -/
theorem _root_.Games.ProjectionGame.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_index
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hn : raoDensityEndpointLargeNIndex c ε δ ≤ n)
    (hval : G.value ≤ 1 - ε) :
    (∑ r, (ρ.p r : ℝ) *
        G.rawWinsAtLeastProb n (sa r, sb r)
          (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact G.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
    ρ n sa sb hc hε1 hδ (raoDensityEndpointLargeNThreshold_le_nat_of_index_le hn) hval

/-- There is `N` such that for every `n ≥ N` and every strategy with finite shared randomness, the
shared-randomness concentration bound for a projection game holds. -/
theorem _root_.Games.ProjectionGame.exists_largeN_randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (ρ : FDist R)
        (sa : R → (Fin n → X) → (Fin n → A))
        (sb : R → (Fin n → Y) → (Fin n → B)),
        (∑ r, (ρ.p r : ℝ) *
            G.rawWinsAtLeastProb n (sa r, sb r)
              (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
          2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
            ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoDensityEndpointLargeNIndex c ε δ, ?_⟩
  intro n hn ρ sa sb
  exact G.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_index
    ρ n sa sb hc hε1 hδ hn hval

end

end

end Games.Rao
