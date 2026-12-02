import Games.Rao.Concentration.Budget.Time

/-!
# Concentration from global bounds on the number of remaining coordinates

The concentration tail theorem for edge-sampled projection games (Anup Rao, *Parallel Repetition
in Projection Games and a Concentration Bound*) has hypotheses on every prefix `S` of size below
`k`, phrased in terms of the number `n - |S|` of coordinates outside `S`. Since `n - |S| ≥ n - k`,
single lower bounds in terms of `n - k` imply all of them. This file proves that implication and
the resulting tail bound.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- If `L ≤ n - k`, then `L ≤ n - |S|` for every `S` of size `r < k`. -/
theorem _root_.Games.EdgeProjectionGame.concentration_size_condition_of_global_budget {n k : ℕ} {L : ℝ}
    (hL : L ≤ ((n - k : ℕ) : ℝ)) :
    ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      L ≤ (outsideCard S : ℝ) := by
  intro r hr S hS
  have hSmem := Finset.mem_powersetCard.mp hS
  have hcard : S.card < k := by
    rw [hSmem.2]
    exact hr
  exact le_trans hL (sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S) hcard)

/-- If `x k ≤ β² (n - k)`, then `x k ≤ β² (n - |S|)` for every `S` of size `r < k`. -/
theorem _root_.Games.EdgeProjectionGame.concentration_log_budget_condition_of_global_budget {n k : ℕ} {x β : ℝ}
    (hbudget : x * (k : ℝ) ≤ β ^ 2 * ((n - k : ℕ) : ℝ)) :
    ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      x * (k : ℝ) ≤ β ^ 2 * (outsideCard S : ℝ) := by
  intro r hr S hS
  have hSmem := Finset.mem_powersetCard.mp hS
  have hcard : S.card < k := by
    rw [hSmem.2]
    exact hr
  have hout := sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S) hcard
  exact le_trans hbudget (mul_le_mul_of_nonneg_left hout (sq_nonneg β))

/-- Concentration tail for an edge-sampled projection game of value at most `1 - ε`: if `k ≤ n`,
`k ≤ (δ/4) n`, and the two bounds `log₂(1 / (5 β²)) / (2 β²) ≤ n - k` and
`-log₂(1 - ε + δ/4) k ≤ β² (n - k)` hold with `β = δ/400`, then `σ` wins at least
`⌈(1 - ε + δ) n⌉` coordinates with probability at most `2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_of_global_log_budget
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k : ℕ} {ε δ : ℝ}
    (hkn : k ≤ n)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hsizeGlobal :
      log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
        ((n - k : ℕ) : ℝ))
    (hbudgetGlobal :
      (-log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
        (δ / 400) ^ 2 * ((n - k : ℕ) : ℝ)) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k :=
  G.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_of_log_budget n σ
    hkn hbasePos hdenBase hkSmall hval hδ
    (concentration_size_condition_of_global_budget hsizeGlobal)
    (concentration_log_budget_condition_of_global_budget hbudgetGlobal)

end

end

end Games.Rao
