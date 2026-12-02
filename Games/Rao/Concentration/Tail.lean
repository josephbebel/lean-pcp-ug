import Games.Rao.Concentration.MainLemma
import Games.Rao.Concentration.Simplify

/-!
# Rao's many-wins tail bound from the main lemma

This file combines Lemma 31 with the high-prefix step from the main lemma
(`rawUniformKSubsetWinProb_le_two_mul_pow_of_mainLemma_edge_arMinus`) and the binomial-ratio bound,
giving the many-wins tail bound for edge-sampled projection games used in Theorem 7 of Anup Rao,
*Parallel Repetition in Projection Games and a Concentration Bound*.
-/

namespace Games.Rao

noncomputable section

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Many-wins tail bound for an edge-sampled projection game of value at most `1 - ε`: if
`k ≤ min n m`, `0 < b`, `b n ≤ m + 1 - k`, `0 < β`, every set `S` of size below `k` satisfies
`log₂(1 / (5 β²)) / (2 β²) ≤ n - |S|`, and every such `S` won with probability above
`(1 - ε + 100 β)^k` is won with probability at least `2^(-β² (n - |S|))`, then `σ` wins at least `m`
coordinates with probability at most `2 ((1 - ε + 100 β) / b)^k`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_two_mul_ratio_pow_of_mainLemma_edge_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {ε β b : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbase : 0 ≤ 1 - ε + 100 * β)
    (hb : 0 < b)
    (hden : b * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hsize :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ (outsideCard S : ℝ))
    (hdense :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (1 - ε + 100 * β) ^ k < G.rawWinsOnProb n σ S →
          pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ G.rawWinsOnProb n σ S) :
    G.rawWinsAtLeastProb n σ m ≤ 2 * ((1 - ε + 100 * β) / b) ^ k := by
  have hsubset :
      G.rawUniformKSubsetWinProb n σ k ≤ 2 * (1 - ε + 100 * β) ^ k :=
    G.rawUniformKSubsetWinProb_le_two_mul_pow_of_mainLemma_edge_arMinus
      n σ hkn hbase hval hβ hsize hdense
  exact
    G.rawWinsAtLeastProb_le_two_mul_ratio_pow_of_rawUniformKSubsetWinProb_le
      n σ hkm hbase hb hden hsubset

end

end

end Games.Rao
