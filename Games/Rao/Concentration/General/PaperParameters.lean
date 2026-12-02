import Games.Rao.Concentration.General.Tail

/-!
# Lemma 31 and the concentration tail for general games, with base `1 - ε + 25γ`

This file states Rao's Lemma 31 and the resulting concentration tail for arbitrary finite games
with the base `1 - ε + 25γ`, assuming the next-coordinate estimate that Lemma 15 supplies: every
set `S` of fewer than `k` coordinates won with probability above `(1 - ε + 25γ)^k` has
`rawNextWinAvg ≤ 1 - ε + 25γ`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Rao's Lemma 31 for arbitrary games: if `k ≤ n`, `1 - ε + 25γ ≥ 0`, and every set `S` of
fewer than `k` coordinates with `P[win all of S] > (1 - ε + 25γ)^k` has
`rawNextWinAvg n σ S ≤ 1 - ε + 25γ`, then the win probability of a random `k`-subset is at most
`2 (1 - ε + 25γ)^k`. -/
theorem _root_.Games.Game.rawUniformKSubsetWinProb_le_two_mul_one_sub_eps_add_25gamma_of_high_step
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k : ℕ} {ε γ : ℝ}
    (hkn : k ≤ n)
    (hbase : 0 ≤ 1 - ε + 25 * γ)
    (hstep :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (1 - ε + 25 * γ) ^ k < G.rawWinsOnProb n σ S →
          G.rawNextWinAvg n σ S ≤ 1 - ε + 25 * γ) :
    G.rawUniformKSubsetWinProb n σ k ≤ 2 * (1 - ε + 25 * γ) ^ k :=
  G.rawUniformKSubsetWinProb_le_two_mul_pow_of_high_step n σ hkn hbase hstep

/-- Under the next-coordinate hypothesis of
`rawUniformKSubsetWinProb_le_two_mul_one_sub_eps_add_25gamma_of_high_step`, if `k ≤ min n m`,
`b > 0` and `b n ≤ m + 1 - k`, then `P[at least m wins] ≤ 2 ((1 - ε + 25γ) / b)^k`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_high_step
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {ε γ b : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbase : 0 ≤ 1 - ε + 25 * γ)
    (hb : 0 < b)
    (hden : b * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ))
    (hstep :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (1 - ε + 25 * γ) ^ k < G.rawWinsOnProb n σ S →
          G.rawNextWinAvg n σ S ≤ 1 - ε + 25 * γ) :
    G.rawWinsAtLeastProb n σ m ≤ 2 * ((1 - ε + 25 * γ) / b) ^ k :=
  G.rawWinsAtLeastProb_le_two_mul_ratio_pow_of_high_step
    n σ hkn hkm hbase hb hden hstep

end

end

end Games.Rao
