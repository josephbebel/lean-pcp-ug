import Games.Rao.Concentration.Budget.PaperParameters
import Games.Rao.ExponentBounds

/-!
# The density threshold below the Lemma 31 power

Rao chooses the prefix length so that the density threshold `2^{-β² |outside S|}` of the main
lemma is below the `k`th power appearing in Lemma 31. This file proves that step in exponent
form: if `x k ≤ β² |outside S|` and `2^{-x} ≤ a`, then `2^{-β² |outside S|} ≤ a^k`. It then
states the resulting concentration tail `P[at least m wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k`.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- If `x k ≤ y` and `2^{-x} ≤ a`, then `2^{-y} ≤ a^k`. -/
theorem pow2_neg_le_pow_of_budget {x y a : ℝ} {k : ℕ}
    (hbudget : x * (k : ℝ) ≤ y)
    (hbase : pow2 (-x) ≤ a) :
    pow2 (-y) ≤ a ^ k := by
  calc
    pow2 (-y) ≤ pow2 (-(x * (k : ℝ))) := by
      exact pow2_le_pow2 (by linarith)
    _ = pow2 ((-x) * (k : ℝ)) := by
          ring_nf
    _ = pow2 (-x) ^ k := by
          rw [pow2_mul_natCast]
    _ ≤ a ^ k := by
          exact pow_le_pow_left₀ (pow2_nonneg (-x)) hbase k

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- If `x k ≤ β² |outside S|` and `2^{-x} ≤ a`, then `2^{-β² |outside S|} ≤ a^k`
(`pow2_neg_le_pow_of_budget` with `y = β² |outside S|`). -/
theorem _root_.Games.EdgeProjectionGame.pow2_neg_beta_sq_outside_le_pow_of_budget {β x a : ℝ} {k n : ℕ}
    (S : Finset (Fin n))
    (hbudget : x * (k : ℝ) ≤ β ^ 2 * (outsideCard S : ℝ))
    (hbase : pow2 (-x) ≤ a) :
    pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤ a ^ k := by
  calc
    pow2 (-(β ^ 2) * (outsideCard S : ℝ))
        = pow2 (-(β ^ 2 * (outsideCard S : ℝ))) := by
          ring_nf
    _ ≤ a ^ k := pow2_neg_le_pow_of_budget hbudget hbase

/-- Rao's concentration tail with an exponent condition in place of the choice of `t` by
equation (4): if the game has value at most `1 - ε`, `k ≤ min n m`, `(1 - ε + δ) n ≤ m`,
`k ≤ (δ/4) n`, `2^{-x} ≤ 1 - ε + δ/4`, and every set `S` of fewer than `k` coordinates satisfies
the size bound of the main lemma and `x k ≤ (δ/400)² |outside S|`, then
`P[at least m wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_budget
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {ε δ x : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbase : 0 ≤ 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hbasePow : pow2 (-x) ≤ 1 - ε + δ / 4)
    (hsize :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
          (outsideCard S : ℝ))
    (hbudget :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        x * (k : ℝ) ≤ (δ / 400) ^ 2 * (outsideCard S : ℝ)) :
    G.rawWinsAtLeastProb n σ m ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k :=
  G.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_mainLemma_edge_arMinus
    n σ hkn hkm hbase hdenBase hm hkSmall hval hδ hsize
    (by
      intro r hr S hS
      exact pow2_neg_beta_sq_outside_le_pow_of_budget S (hbudget r hr S hS) hbasePow)

end

end

end Games.Rao
