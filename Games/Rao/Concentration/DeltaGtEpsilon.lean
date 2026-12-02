import Games.Rao.Concentration.Randomized

/-!
# Rao's Theorem 7 when `δ > ε`

When `δ > ε`, the threshold `(1 - ε + δ) n` exceeds `n` for every positive `n`, so the event of
winning at least that many coordinates is empty; for `n = 0` the bound is at least `2`. This file
proves the bound of Theorem 7 (with exponent constant `1 / 320000`) in this case, with no
lower bound on `n`, for edge-sampled projection games (`EdgeProjectionGame`) and for projection
games (`ProjectionGame`): for a fixed strategy, for the maximum over strategies, and for
strategies with finite shared randomness.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Probability

variable {X Y A B E R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Theorem 7 when `ε < δ` (and `ε ≤ 1`, `δ > 0`): for every strategy `σ`,
`P[at least ⌈(1 - ε + δ) n⌉ wins] ≤ 2 q^r` with `q = 1 - (δ/2) / (1 - ε + 3δ/4)` and
`r = (δ²/320000) n / (c - log₂(1 - ε + δ/4))`. The event is empty for `n > 0`, and for `n = 0`
the right side is `2`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
    (G : EdgeProjectionGame X Y A B E)
    [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hεδ : ε < δ) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  by_cases hn0 : n = 0
  · subst n
    have hprob_le :
        G.rawWinsAtLeastProb 0 σ
            (Nat.ceil ((1 - ε + δ) * (((0 : ℕ) : ℝ)))) ≤ 1 :=
      G.rawWinsAtLeastProb_le_one 0 σ _
    calc
      G.rawWinsAtLeastProb 0 σ
          (Nat.ceil ((1 - ε + δ) * (((0 : ℕ) : ℝ)))) ≤ 1 := hprob_le
      _ ≤ 2 := by norm_num
      _ = 2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
          ((δ ^ 2 / 320000) * (((0 : ℕ) : ℝ)) /
            (c - log2 (1 - ε + δ / 4))) := by
            simp
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hfactor : 1 < 1 - ε + δ := by linarith
    have hceil_gt : n < Nat.ceil ((1 - ε + δ) * (n : ℝ)) :=
      nat_lt_ceil_mul_nat_of_one_lt hfactor hnpos
    rw [G.rawWinsAtLeastProb_eq_zero_of_nat_lt n σ hceil_gt]
    have hbase_nonneg : 0 ≤ 1 - (δ / 2) / (1 - ε + 3 * δ / 4) :=
      le_of_lt (raoConcentrationDecayBase_pos hε1 hδ)
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg hbase_nonneg _)

/-- The bound of
`rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon` for the maximum over
deterministic strategies of the probability of winning at least `⌈(1 - ε + δ) n⌉` coordinates. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq A]
    (n : ℕ)
    {c ε δ : ℝ}
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hεδ : ε < δ) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact G.rawWinsAtLeastValue_le_of_forall_strategy
    (n := n) (m := Nat.ceil ((1 - ε + δ) * (n : ℝ))) (by
      intro σ
      exact G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
        n σ hε1 hδ hεδ)

variable [Fintype R]

/-- The bound of
`rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon` for a strategy with
shared randomness `r ∼ ρ` over a finite set `R`. -/
theorem _root_.Games.EdgeProjectionGame.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq A]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {c ε δ : ℝ}
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hεδ : ε < δ) :
    (∑ r, (ρ.p r : ℝ) *
        G.rawWinsAtLeastProb n (sa r, sb r)
          (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact le_trans
    (G.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue ρ n
      (Nat.ceil ((1 - ε + δ) * (n : ℝ))) sa sb)
    (G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
      n hε1 hδ hεδ)

end

section
open Probability

variable {X Y A B R : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Theorem 7 when `ε < δ`, for a fixed strategy in a projection game: the probability of
winning at least `⌈(1 - ε + δ) n⌉` coordinates is at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ²/320000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
    (G : ProjectionGame X Y A B)
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hεδ : ε < δ) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  rw [← G.toEdge_rawWinsAtLeastProb n σ]
  exact EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
    (G := G.toEdge) n σ hε1 hδ hεδ

/-- Theorem 7 when `ε < δ`, for the maximum over deterministic strategies in a projection game. -/
theorem _root_.Games.ProjectionGame.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (n : ℕ)
    {c ε δ : ℝ}
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hεδ : ε < δ) :
    G.rawWinsAtLeastValue n (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact G.rawWinsAtLeastValue_le_of_forall_strategy
    (n := n) (m := Nat.ceil ((1 - ε + δ) * (n : ℝ))) (by
      intro σ
      exact G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
        n σ hε1 hδ hεδ)

variable [Fintype R]

/-- Theorem 7 when `ε < δ`, for a strategy with finite shared randomness in a projection game. -/
theorem _root_.Games.ProjectionGame.randomized_rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {c ε δ : ℝ}
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hεδ : ε < δ) :
    (∑ r, (ρ.p r : ℝ) *
        G.rawWinsAtLeastProb n (sa r, sb r)
          (Nat.ceil ((1 - ε + δ) * (n : ℝ)))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  exact le_trans
    (G.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue ρ n
      (Nat.ceil ((1 - ε + δ) * (n : ℝ))) sa sb)
    (G.rawWinsAtLeastValue_ceil_le_two_mul_one_sub_decay_of_delta_gt_epsilon
      n hε1 hδ hεδ)

end

end

end Games.Rao
