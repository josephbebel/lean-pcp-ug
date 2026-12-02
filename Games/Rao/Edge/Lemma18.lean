import Games.Rao.Edge.CoordinateSelection
import Games.Rao.Edge.FinalInduction
import Games.Rao.Projection.Lemma18

/-!
# Lemma 18 of Rao for edge-sampled projection games

This file proves Lemma 18 of Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*, for edge-sampled projection games, as `Games.Rao.Projection.Lemma18` does for projection
games: if `G.value ≤ 1 - ε`, `β > 0`, `k ≤ n` and `n - k ≥ log₂(1/(5β²))/(2β²)`, every repeated
strategy wins some set of `k` coordinates with probability at most
`max(2^{-β²(n-k)}, (1 - ε + 100β)^k)`, hence `val(G^n)` is at most this maximum. The coordinate
selection uses the main lemma `mainLemma_edge_arMinus`, whose slack is `100β`, so
`1 - ε + 100β` replaces Rao's printed `1 - ε + 75β`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- If `|S| < k`, then `2^{-β²|[n] \ S|} ≤ 2^{-β²(n-k)}`. -/
theorem _root_.Games.EdgeProjectionGame.pow2_neg_beta_sq_outside_le_raoProjectionThreshold
    {β : ℝ} {n k : ℕ} (S : Finset (Fin n))
    (hcard : S.card < k) :
    pow2 (-(β ^ 2) * (outsideCard S : ℝ)) ≤
      pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)) := by
  have hout : ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) :=
    sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S) hcard
  have hmul : β ^ 2 * ((n - k : ℕ) : ℝ) ≤ β ^ 2 * (outsideCard S : ℝ) := by
    exact mul_le_mul_of_nonneg_left hout (sq_nonneg β)
  exact pow2_le_pow2 (by nlinarith)

/-- Lemma 18 for one repeated strategy: if `G.value ≤ 1 - ε`, `β > 0`, `1 - ε + 100β ≥ 0`,
`k ≤ n` and `n - k ≥ log₂(1/(5β²))/(2β²)`, then `σ` wins some set of exactly `k` coordinates with
probability at most `max(2^{-β²(n-k)}, (1 - ε + 100β)^k)`. -/
theorem _root_.Games.EdgeProjectionGame.exists_subset_with_small_win_prob_of_raoProjectionLemma18_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n k : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ))
    (hk : k ≤ n) :
    ∃ S : Finset (Fin n),
      S.card = k ∧
        G.rawWinsOnProb n σ S ≤
          max (pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ))) ((1 - ε + 100 * β) ^ k) := by
  classical
  let τ : ℝ := pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ))
  have hτ0 : 0 ≤ τ := by
    simp [τ, pow2_nonneg]
  have hselect : G.CoordinateSelectionHypothesisUpTo n σ τ (1 - ε + 100 * β) k :=
    G.coordinateSelectionHypothesisUpTo_of_mainLemma_arMinus n σ k hval hβ
      (by
        intro S hS
        exact le_trans hsize
          (sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S) hS))
      (by
        intro S hS
        exact pow2_neg_beta_sq_outside_le_raoProjectionThreshold (β := β) S hS)
  have hsubset :=
    G.exists_subset_with_small_win_prob_of_selection_upTo n σ k hτ0 hc0 hselect
      k le_rfl hk
  simpa [τ] using hsubset

/-- Lemma 18: under the hypotheses of
`exists_subset_with_small_win_prob_of_raoProjectionLemma18_arMinus`,
`val(G^n) ≤ max(2^{-β²(n-k)}, (1 - ε + 100β)^k)`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_max_of_raoProjectionLemma18_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n k : ℕ) {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ))
    (hk : k ≤ n) :
    (G.parallelRepeat n).value ≤
      max (pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ))) ((1 - ε + 100 * β) ^ k) := by
  classical
  exact G.parallelRepeat_value_le_of_forall_exists_subset_bound n (by
    intro σ
    rcases G.exists_subset_with_small_win_prob_of_raoProjectionLemma18_arMinus
        n k σ hval hβ hc0 hsize hk with
      ⟨S, _hcard, hprob⟩
    exact ⟨S, hprob⟩)

/-- Lemma 18 at the stopping time: if `G.value ≤ 1 - ε`, `β > 0`, `1 - ε + 100β ≥ 0`,
`K = ⌈raoProjectionTime β n ε⌉ ≤ n`, `n - K ≥ log₂(1/(5β²))/(2β²)` and `k ≤ K`, then
`val(G^n) ≤ max(2^{-β²(n-K)}, (1 - ε + 100β)^k)`. -/
theorem _root_.Games.EdgeProjectionGame.parallelRepeat_value_le_max_of_raoProjectionTime_arMinus
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n k : ℕ) {ε β : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hβ : 0 < β)
    (hc0 : 0 ≤ 1 - ε + 100 * β)
    (hk : k ≤ Nat.ceil (raoProjectionTime β (n : ℝ) ε))
    (hceiln : Nat.ceil (raoProjectionTime β (n : ℝ) ε) ≤ n)
    (hsize :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤
        ((n - Nat.ceil (raoProjectionTime β (n : ℝ) ε) : ℕ) : ℝ)) :
    (G.parallelRepeat n).value ≤
      max
        (pow2 (-(β ^ 2) *
          ((n - Nat.ceil (raoProjectionTime β (n : ℝ) ε) : ℕ) : ℝ)))
        ((1 - ε + 100 * β) ^ k) := by
  classical
  let K : ℕ := Nat.ceil (raoProjectionTime β (n : ℝ) ε)
  have hk_n : k ≤ n := le_trans hk hceiln
  have hsize_k :
      log2 ((5 * β ^ 2)⁻¹) / (2 * β ^ 2) ≤ ((n - k : ℕ) : ℝ) := by
    exact le_trans hsize (by exact_mod_cast Nat.sub_le_sub_left hk n)
  have hbound :=
    G.parallelRepeat_value_le_max_of_raoProjectionLemma18_arMinus n k
      hval hβ hc0 hsize_k hk_n
  have hthreshold :
      pow2 (-(β ^ 2) * ((n - k : ℕ) : ℝ)) ≤
        pow2 (-(β ^ 2) * ((n - K : ℕ) : ℝ)) := by
    exact ProjectionGame.pow2_neg_beta_sq_sub_le_of_le (β := β) (n := n) (k := k) (K := K) hk
  exact le_trans hbound (by
    dsimp [K] at hthreshold
    exact max_le_max hthreshold le_rfl)

end

end

end Games.Rao
