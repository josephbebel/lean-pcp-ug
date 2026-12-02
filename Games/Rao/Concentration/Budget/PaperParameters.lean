import Games.Rao.Concentration.Tail

/-!
# Paper-parameter form of Rao's concentration tail

This file specializes the concentration tail to the constants used on page 21 of Rao's paper:
`γ = δ / 100`, hence `β = γ / 4 = δ / 400`, and base
`1 - ε + 25γ = 1 - ε + δ / 4`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- The denominator bound in Rao's final concentration estimate: if `k ≤ m`,
`(1 - ε + δ) n ≤ m` and `k ≤ (δ/4) n`, then `(1 - ε + 3δ/4) n ≤ m + 1 - k`. -/
theorem rao_concentration_denominator_bound
    {n k m : ℕ} {ε δ : ℝ}
    (hkm : k ≤ m)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hk : (k : ℝ) ≤ (δ / 4) * (n : ℝ)) :
    (1 - ε + 3 * δ / 4) * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ) := by
  have hk_succ : k ≤ m + 1 := Nat.le_trans hkm (Nat.le_succ m)
  have hcast : ((m + 1 - k : ℕ) : ℝ) = (m : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub hk_succ]
    norm_num
  rw [hcast]
  nlinarith [hm, hk]

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Rao's concentration tail on page 21, with `γ = δ / 100` (so `β = δ / 400`): if the game has
value at most `1 - ε`, `k ≤ min n m`, `(1 - ε + δ) n ≤ m`, `k ≤ (δ/4) n`, and every set `S` of
fewer than `k` coordinates satisfies the size condition of the main lemma and
`2^{-(δ/400)² |outside S|} ≤ (1 - ε + δ/4)^k`, then
`P[at least m wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_mainLemma_edge_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {ε δ : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbase : 0 ≤ 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hsize :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
          (outsideCard S : ℝ))
    (hthreshold :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        pow2 (-((δ / 400) ^ 2) * (outsideCard S : ℝ)) ≤
          (1 - ε + δ / 4) ^ k) :
    G.rawWinsAtLeastProb n σ m ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k := by
  have hden :
      (1 - ε + 3 * δ / 4) * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ) :=
    rao_concentration_denominator_bound hkm hm hkSmall
  have hbase_eq : 1 - ε + 100 * (δ / 400) = 1 - ε + δ / 4 := by
    ring
  have htail :=
    G.rawWinsAtLeastProb_le_two_mul_ratio_pow_of_mainLemma_edge_arMinus
      (n := n) (σ := σ) (k := k) (m := m) (ε := ε) (β := δ / 400)
      (b := 1 - ε + 3 * δ / 4)
      hkn hkm (by simpa [hbase_eq] using hbase) hdenBase hden hval
      (by positivity) hsize
      (by
        intro r hr S hS hhigh
        exact le_trans (hthreshold r hr S hS) (le_of_lt (by simpa [hbase_eq] using hhigh)))
  simpa [hbase_eq] using htail

end

end

end Games.Rao
