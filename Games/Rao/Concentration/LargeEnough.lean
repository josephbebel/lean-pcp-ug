import Games.Rao.Concentration.Value
import Games.Rao.Edge.Paper.FixedEventProductLaw
import Games.Rao.Concentration.Projection.Value

/-!
# Explicit natural-number threshold for Rao's concentration bound

This file replaces the real-valued large-`n` hypothesis
`raoDensityEndpointLargeNThreshold c ε δ ≤ n` of the concentration bound (Anup Rao, *Parallel
Repetition in Projection Games and a Concentration Bound*) by the natural-number threshold
`raoDensityEndpointLargeNIndex c ε δ`, and states the resulting bounds for all large `n`, for
edge-sampled projection games (`EdgeProjectionGame`) and for projection games (`ProjectionGame`).
The parameter `c ≥ 1` enters only the threshold and the exponent; no hypothesis relates it to the
answer alphabets of the game.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- The natural number `⌈raoDensityEndpointLargeNThreshold c ε δ⌉`, beyond which the concentration
bound for edge-sampled projection games holds. -/
def raoDensityEndpointLargeNIndex (c ε δ : ℝ) : ℕ :=
  Nat.ceil (raoDensityEndpointLargeNThreshold c ε δ)

/-- `raoDensityEndpointLargeNThreshold c ε δ ≤ raoDensityEndpointLargeNIndex c ε δ`. -/
theorem raoDensityEndpointLargeNThreshold_le_index (c ε δ : ℝ) :
    raoDensityEndpointLargeNThreshold c ε δ ≤
      (raoDensityEndpointLargeNIndex c ε δ : ℝ) := by
  exact Nat.le_ceil _

/-- Every `n ≥ raoDensityEndpointLargeNIndex c ε δ` satisfies the real threshold hypothesis. -/
theorem raoDensityEndpointLargeNThreshold_le_nat_of_index_le
    {c ε δ : ℝ} {n : ℕ}
    (hn : raoDensityEndpointLargeNIndex c ε δ ≤ n) :
    raoDensityEndpointLargeNThreshold c ε δ ≤ (n : ℝ) := by
  exact le_trans (raoDensityEndpointLargeNThreshold_le_index c ε δ) (by exact_mod_cast hn)

section
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Concentration for an edge-sampled projection game of value at most `1 - ε`: if `1 ≤ c`,
`ε ≤ 1`, `0 < δ` and `n ≥ raoDensityEndpointLargeNIndex c ε δ`, the best probability of winning at
least `⌈(1 - ε + δ) n⌉` coordinates is at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ² / 320000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_index
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hn : raoDensityEndpointLargeNIndex c ε δ ≤ n)
    (hval : G.value ≤ 1 - ε) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
    n hc hε1 hδ (raoDensityEndpointLargeNThreshold_le_nat_of_index_le hn) hval

/-- There is `N` such that the bound of
`rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_index` holds for every `n ≥ N`. -/
theorem _root_.Games.EdgeProjectionGame.exists_largeN_rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
        2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
          ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoDensityEndpointLargeNIndex c ε δ, ?_⟩
  intro n hn
  exact G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_index
    n hc hε1 hδ hn hval

end

section
open Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The bound of
`EdgeProjectionGame.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_index` for a
projection game. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_index
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (n : ℕ)
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hn : raoDensityEndpointLargeNIndex c ε δ ≤ n)
    (hval : G.value ≤ 1 - ε) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
    n hc hε1 hδ (raoDensityEndpointLargeNThreshold_le_nat_of_index_le hn) hval

/-- There is `N` such that the projection-game concentration bound holds for every `n ≥ N`. -/
theorem _root_.Games.ProjectionGame.exists_largeN_rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
        2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
          ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoDensityEndpointLargeNIndex c ε δ, ?_⟩
  intro n hn
  exact G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_index
    n hc hε1 hδ hn hval

end

end

end Games.Rao
