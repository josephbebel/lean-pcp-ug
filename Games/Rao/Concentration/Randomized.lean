import Games.Rao.Concentration.Value
import Games.Rao.Concentration.Projection.Value

/-!
# Rao's concentration bound with shared randomness

This file extends the concentration bound (Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*) from deterministic repeated strategies to strategies that use finite shared
randomness, for edge-sampled projection games and for projection games. A mixture of deterministic
strategies wins at least `m` coordinates with probability at most `rawWinsAtLeastValue n m`, so the
bound for the best deterministic strategy applies.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Probability

variable {X Y A B E R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E] [Fintype R]

/-- For an edge-sampled projection game, the probability that a strategy with finite shared
randomness `ρ` wins at least `m` coordinates is at most `rawWinsAtLeastValue n m`. -/
theorem _root_.Games.EdgeProjectionGame.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (ρ : FDist R)
    (n m : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B)) :
    (∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastProb n (sa r, sb r) m) ≤
      G.rawWinsAtLeastValue n m := by
  classical
  calc
    (∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastProb n (sa r, sb r) m)
        ≤ ∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastValue n m := by
          refine Finset.sum_le_sum ?_
          intro r _hr
          exact mul_le_mul_of_nonneg_left
            (G.rawWinsAtLeastProb_le_rawWinsAtLeastValue n (sa r, sb r) m)
            (NNReal.coe_nonneg (ρ.p r))
    _ = (∑ r, (ρ.p r : ℝ)) * G.rawWinsAtLeastValue n m := by
          rw [Finset.sum_mul]
    _ = G.rawWinsAtLeastValue n m := by
          have hmass : (∑ r, (ρ.p r : ℝ)) = 1 := by
            exact_mod_cast ρ.mass_one
          simp [hmass]

/-- Concentration for a strategy with finite shared randomness in an edge-sampled projection game of
value at most `1 - ε`: if `1 ≤ c`, `ε ≤ 1`, `0 < δ` and
`raoDensityEndpointLargeNThreshold c ε δ ≤ n`, it wins at least `⌈(1 - ε + δ) n⌉` coordinates
with probability at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ² / 320000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.EdgeProjectionGame.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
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
    (hN : raoDensityEndpointLargeNThreshold c ε δ ≤ (n : ℝ))
    (hval : G.value ≤ 1 - ε) :
    (∑ r, (ρ.p r : ℝ) *
        G.rawWinsAtLeastProb n (sa r, sb r) (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact le_trans
    (G.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue ρ n
      (Nat.ceil ((1 - ε + δ) * (n : ℝ))) sa sb)
    (G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
      n hc hε1 hδ hN hval)

end

section
open Probability

variable {X Y A B R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype R]

/-- For a projection game, the probability that a strategy with finite shared randomness `ρ` wins
at least `m` coordinates is at most `rawWinsAtLeastValue n m`. -/
theorem _root_.Games.ProjectionGame.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : FDist R)
    (n m : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B)) :
    (∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastProb n (sa r, sb r) m) ≤
      G.rawWinsAtLeastValue n m := by
  classical
  calc
    (∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastProb n (sa r, sb r) m)
        ≤ ∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastValue n m := by
          refine Finset.sum_le_sum ?_
          intro r _hr
          exact mul_le_mul_of_nonneg_left
            (G.rawWinsAtLeastProb_le_rawWinsAtLeastValue n (sa r, sb r) m)
            (NNReal.coe_nonneg (ρ.p r))
    _ = (∑ r, (ρ.p r : ℝ)) * G.rawWinsAtLeastValue n m := by
          rw [Finset.sum_mul]
    _ = G.rawWinsAtLeastValue n m := by
          have hmass : (∑ r, (ρ.p r : ℝ)) = 1 := by
            exact_mod_cast ρ.mass_one
          simp [hmass]

/-- The shared-randomness concentration bound of the `EdgeProjectionGame` theorem of the same name,
for a projection game. -/
theorem _root_.Games.ProjectionGame.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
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
    (hN : raoDensityEndpointLargeNThreshold c ε δ ≤ (n : ℝ))
    (hval : G.value ≤ 1 - ε) :
    (∑ r, (ρ.p r : ℝ) *
        G.rawWinsAtLeastProb n (sa r, sb r) (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact le_trans
    (G.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue ρ n
      (Nat.ceil ((1 - ε + δ) * (n : ℝ))) sa sb)
    (G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
      n hc hε1 hδ hN hval)

end

end

end Games.Rao
