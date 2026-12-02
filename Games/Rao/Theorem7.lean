import Games.Rao.Concentration.LargeEnough
import Games.Rao.Concentration.RandomizedLargeEnough
import Games.Rao.Edge.Paper.FixedEventProductLaw
import Games.Rao.Concentration.DeltaGtEpsilon

/-!
# Large-`n` concentration bound for projection and edge-sampled games

This file proves Rao's concentration bound (Theorem 7 of the paper) for projection and
edge-sampled projection games beyond an explicit threshold `raoDensityEndpointLargeNIndex c ε δ`,
without an answer-size hypothesis: if `G` has value at most `1 - ε`, `δ > 0` and `c ≥ 1`, the
probability of winning at least `⌈(1 - ε + δ) n⌉` of the `n` coordinates is at most
`2 (1 - (δ/2)/(1 - ε + 3δ/4))^(α δ² n / (c - log₂(1 - ε + δ/4)))` with
`α = raoTheorem7Alpha`, both for deterministic strategies and for finite shared-randomness
mixtures.  The all-`n` Theorem 7, with the one-player answer-size hypothesis of the paper, is in
`Games.Rao.Concentration.General.Theorem7` and `Games.Rao.Concentration.Projection.ViaGeneral`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- The exponent constant `α = 1 / 320000` of the concentration bound in this file. -/
def raoTheorem7Alpha : ℝ := (320000 : ℝ)⁻¹

theorem raoTheorem7Alpha_pos : 0 < raoTheorem7Alpha := by
  norm_num [raoTheorem7Alpha]

theorem raoTheorem7Exponent_eq (c ε δ : ℝ) (n : ℕ) :
    raoTheorem7Alpha * δ ^ 2 * (n : ℝ) / (c - log2 (1 - ε + δ / 4)) =
      (δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4)) := by
  rw [raoTheorem7Alpha]
  ring

section

variable {X Y A B E R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Theorem 7 for edge-sampled projection games, for `n ≥ raoDensityEndpointLargeNIndex c ε δ`:
if `c ≥ 1`, `δ > 0` and `G` has value at most `1 - ε`, then the best probability of winning at
least `⌈(1 - ε + δ) n⌉` coordinates is at most
`2 (1 - (δ/2)/(1 - ε + 3δ/4))^(α δ² n / (c - log₂(1 - ε + δ/4)))`, `α = raoTheorem7Alpha`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastValue_theorem7_largeN_index
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hn : raoDensityEndpointLargeNIndex c ε δ ≤ n)
    (hval : G.value ≤ 1 - ε) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        (raoTheorem7Alpha * δ ^ 2 * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rw [raoTheorem7Exponent_eq]
  exact G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_index
    n hc hε1 hδ hn hval

/-- Under the hypotheses of `rawWinsAtLeastValue_theorem7_largeN_index`, there is `N` such that
the edge-sampled Theorem 7 bound holds for every `n ≥ N`. -/
theorem _root_.Games.EdgeProjectionGame.exists_largeN_rawWinsAtLeastValue_theorem7
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
        2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
          (raoTheorem7Alpha * δ ^ 2 * (n : ℝ) /
            (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoDensityEndpointLargeNIndex c ε δ, ?_⟩
  intro n hn
  exact G.rawWinsAtLeastValue_theorem7_largeN_index n hc hδ hn hval

variable [Fintype R]

/-- Theorem 7 for edge-sampled projection games and shared-randomness strategies, for
`n ≥ raoDensityEndpointLargeNIndex c ε δ`: the `ρ`-average over `r` of the probability that
`(sa r, sb r)` wins at least `⌈(1 - ε + δ) n⌉` coordinates satisfies the same bound as in
`rawWinsAtLeastValue_theorem7_largeN_index`. -/
theorem _root_.Games.EdgeProjectionGame.randomized_rawWinsAtLeastProb_theorem7_largeN_index
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hn : raoDensityEndpointLargeNIndex c ε δ ≤ n)
    (hval : G.value ≤ 1 - ε) :
    (∑ r, (ρ.p r : ℝ) *
        G.rawWinsAtLeastProb n (sa r, sb r)
          (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        (raoTheorem7Alpha * δ ^ 2 * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rw [raoTheorem7Exponent_eq]
  exact G.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_index
    ρ n sa sb hc hε1 hδ hn hval

/-- There is `N` such that for every `n ≥ N`, every finite shared-randomness mixture of
strategies satisfies the edge-sampled Theorem 7 bound. -/
theorem _root_.Games.EdgeProjectionGame.exists_largeN_randomized_rawWinsAtLeastProb_theorem7
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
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
            (raoTheorem7Alpha * δ ^ 2 * (n : ℝ) /
              (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoDensityEndpointLargeNIndex c ε δ, ?_⟩
  intro n hn ρ sa sb
  exact G.randomized_rawWinsAtLeastProb_theorem7_largeN_index ρ n sa sb hc hδ hn hval

end

section

variable {X Y A B R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Theorem 7 for projection games, for `n ≥ raoDensityEndpointLargeNIndex c ε δ`: if `c ≥ 1`,
`δ > 0` and `G` has value at most `1 - ε`, the best probability of winning at least
`⌈(1 - ε + δ) n⌉` coordinates is at most
`2 (1 - (δ/2)/(1 - ε + 3δ/4))^(α δ² n / (c - log₂(1 - ε + δ/4)))`, `α = raoTheorem7Alpha`. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastValue_theorem7_largeN_index
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (n : ℕ)
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hn : raoDensityEndpointLargeNIndex c ε δ ≤ n)
    (hval : G.value ≤ 1 - ε) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        (raoTheorem7Alpha * δ ^ 2 * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rw [raoTheorem7Exponent_eq]
  exact G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_index
    n hc hε1 hδ hn hval

/-- There is `N` such that the projection-game Theorem 7 bound holds for every `n ≥ N`. -/
theorem _root_.Games.ProjectionGame.exists_largeN_rawWinsAtLeastValue_theorem7
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hval : G.value ≤ 1 - ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
        2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
          (raoTheorem7Alpha * δ ^ 2 * (n : ℝ) /
            (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoDensityEndpointLargeNIndex c ε δ, ?_⟩
  intro n hn
  exact G.rawWinsAtLeastValue_theorem7_largeN_index n hc hδ hn hval

variable [Fintype R]

/-- Theorem 7 for projection games and shared-randomness strategies, for
`n ≥ raoDensityEndpointLargeNIndex c ε δ`. -/
theorem _root_.Games.ProjectionGame.randomized_rawWinsAtLeastProb_theorem7_largeN_index
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hδ : 0 < δ)
    (hn : raoDensityEndpointLargeNIndex c ε δ ≤ n)
    (hval : G.value ≤ 1 - ε) :
    (∑ r, (ρ.p r : ℝ) *
        G.rawWinsAtLeastProb n (sa r, sb r)
          (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        (raoTheorem7Alpha * δ ^ 2 * (n : ℝ) /
          (c - log2 (1 - ε + δ / 4))) := by
  have hε1 : ε ≤ 1 := by
    have hv0 := G.value_nonneg
    linarith
  rw [raoTheorem7Exponent_eq]
  exact G.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_index
    ρ n sa sb hc hε1 hδ hn hval

/-- There is `N` such that for every `n ≥ N`, every finite shared-randomness mixture of
strategies satisfies the projection-game Theorem 7 bound. -/
theorem _root_.Games.ProjectionGame.exists_largeN_randomized_rawWinsAtLeastProb_theorem7
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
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
            (raoTheorem7Alpha * δ ^ 2 * (n : ℝ) /
              (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoDensityEndpointLargeNIndex c ε δ, ?_⟩
  intro n hn ρ sa sb
  exact G.randomized_rawWinsAtLeastProb_theorem7_largeN_index ρ n sa sb hc hδ hn hval

end

/-- Theorem 7 for edge-sampled projection games with a universal constant: there is `α > 0` such
that for every game of value at most `1 - ε`, `c ≥ 1` and `δ > 0`, the probability of winning at
least `⌈(1 - ε + δ) n⌉` coordinates is at most
`2 (1 - (δ/2)/(1 - ε + 3δ/4))^(α δ² n / (c - log₂(1 - ε + δ/4)))` for all large `n`. -/
theorem raoTheorem7_edgeProjection :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B E : Type*}
        [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E],
        ∀ (G : EdgeProjectionGame X Y A B E) {c ε δ : ℝ},
          1 ≤ c → 0 < δ → G.value ≤ 1 - ε →
            ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
              G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
                2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
                  (α * δ ^ 2 * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoTheorem7Alpha, raoTheorem7Alpha_pos, ?_⟩
  intro X Y A B E _ _ _ _ _ _ _ _ _ _ _ _ G c ε δ hc hδ hval
  exact G.exists_largeN_rawWinsAtLeastValue_theorem7 hc hδ hval

/-- Theorem 7 for projection games with a universal constant: there is `α > 0` such that for
every projection game of value at most `1 - ε`, `c ≥ 1` and `δ > 0`, the probability of winning
at least `⌈(1 - ε + δ) n⌉` coordinates is at most
`2 (1 - (δ/2)/(1 - ε + 3δ/4))^(α δ² n / (c - log₂(1 - ε + δ/4)))` for all large `n`. -/
theorem raoTheorem7_projection :
    ∃ α : ℝ, 0 < α ∧
      ∀ {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty A] [Nonempty B]
        [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B],
        ∀ (G : ProjectionGame X Y A B) {c ε δ : ℝ},
          1 ≤ c → 0 < δ → G.value ≤ 1 - ε →
            ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
              G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
                2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
                  (α * δ ^ 2 * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  refine ⟨raoTheorem7Alpha, raoTheorem7Alpha_pos, ?_⟩
  intro X Y A B _ _ _ _ _ _ _ _ _ _ G c ε δ hc hδ hval
  exact G.exists_largeN_rawWinsAtLeastValue_theorem7 hc hδ hval

end

end Games.Rao
