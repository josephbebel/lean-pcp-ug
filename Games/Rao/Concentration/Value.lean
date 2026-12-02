import Games.Rao.Concentration.Theorem7Paper

/-!
# Rao's concentration bound for the best strategy in an edge-sampled projection game

This file defines `rawWinsAtLeastValue`, the best probability over deterministic repeated strategies
of winning at least `m` coordinates of an edge-sampled projection game, and extends the
fixed-strategy concentration bound (Anup Rao, *Parallel Repetition in Projection Games and a
Concentration Bound*) to it.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The best probability, over deterministic repeated strategies, of winning at least `m`
coordinates in the `n`-fold edge-sampled repetition. -/
def _root_.Games.EdgeProjectionGame.rawWinsAtLeastValue
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n m : ℕ) : ℝ := by
  classical
  exact
    ((Finset.univ : Finset (Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))).image
        (fun σ => G.rawWinsAtLeastProb n σ m)).max'
      (by
        rw [Finset.image_nonempty]
        exact Finset.univ_nonempty)

/-- `rawWinsAtLeastProb n σ m ≤ rawWinsAtLeastValue n m` for every deterministic strategy `σ`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_rawWinsAtLeastValue
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) :
    G.rawWinsAtLeastProb n σ m ≤ G.rawWinsAtLeastValue n m := by
  classical
  unfold rawWinsAtLeastValue
  exact Finset.le_max'
    ((Finset.univ : Finset (Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))).image
      (fun σ => G.rawWinsAtLeastProb n σ m))
    (G.rawWinsAtLeastProb n σ m)
    (Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)

/-- If every deterministic repeated strategy wins at least `m` coordinates with probability at most
`C`, then `rawWinsAtLeastValue n m ≤ C`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastValue_le_of_forall_strategy
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    {n m : ℕ} {C : ℝ}
    (h : ∀ σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B),
      G.rawWinsAtLeastProb n σ m ≤ C) :
    G.rawWinsAtLeastValue n m ≤ C := by
  classical
  unfold rawWinsAtLeastValue
  exact Finset.max'_le
    ((Finset.univ : Finset (Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))).image
      (fun σ => G.rawWinsAtLeastProb n σ m))
    _
    C
    (by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨σ, _hσ, rfl⟩
      exact h σ)

/-- Concentration for the best deterministic strategy of an edge-sampled projection game of value at
most `1 - ε`: if `1 ≤ c`, `ε ≤ 1`, `0 < δ` and `raoDensityEndpointLargeNThreshold c ε δ ≤ n`, the
best probability of winning at least `⌈(1 - ε + δ) n⌉` coordinates is at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ² / 320000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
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
