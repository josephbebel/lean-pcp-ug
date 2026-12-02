import Games.Rao.Concentration.Budget.Rate

/-!
# Theorem 7 of Rao for edge-sampled projection games, at the paper's rate

This file proves the concentration bound of Theorem 7 of Anup Rao, *Parallel Repetition in
Projection Games and a Concentration Bound*, for edge-sampled projection games with the exponent
`(δ²/20000) n / (c - log₂(1 - ε + δ/4))`, under explicit bounds on the number of coordinates
outside a prefix of length `⌈t⌉`, where `t` is Rao's time parameter from equation (4). The exponent
is at most `⌈t⌉` (`rao_theorem7_alpha_rate_le_ceil_concentration_time_of_delta_le_epsilon`), so the
bound follows from the tail bound at prefix length `⌈t⌉`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

section
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Theorem 7 of Rao with `α = 1/20000`, under explicit bounds on `n`: let
`t = raoConcentrationTime (δ/100) n c ε` and `k = ⌈t⌉`. If `0 ≤ c`, `0 < δ ≤ ε`, `0 ≤ t`,
`t + 1 ≤ (δ/4) n`, `k ≤ n`, the game has value at most `1 - ε`, and with `β = δ/400` both
`log₂(1 / (5 β²)) / (2 β²) ≤ n - k` and `-log₂(1 - ε + δ/4) k ≤ β² (n - k)` hold, then `σ` wins at
least `⌈(1 - ε + δ) n⌉` coordinates with probability at most
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^((δ² / 20000) n / (c - log₂(1 - ε + δ/4)))`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_theorem7_alpha_rate
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hc : 0 ≤ c)
    (hδε : δ ≤ ε)
    (ht0 : 0 ≤ raoConcentrationTime (δ / 100) (n : ℝ) c ε)
    (htSmall : raoConcentrationTime (δ / 100) (n : ℝ) c ε + 1 ≤ (δ / 4) * (n : ℝ))
    (hceiln : Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) ≤ n)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hsizeGlobal :
      log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
        ((n - Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℕ) : ℝ))
    (hbudgetGlobal :
      (-log2 (1 - ε + δ / 4)) *
          (Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℝ) ≤
        (δ / 400) ^ 2 *
          ((n - Nat.ceil (raoConcentrationTime (δ / 100) (n : ℝ) c ε) : ℕ) : ℝ)) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 20000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  let t : ℝ := raoConcentrationTime (δ / 100) (n : ℝ) c ε
  have hrceil :
      (δ ^ 2 / 20000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4)) ≤
        (Nat.ceil t : ℝ) := by
    dsimp [t]
    exact rao_theorem7_alpha_rate_le_ceil_concentration_time_of_delta_le_epsilon
      (n := n) (c := c) (ε := ε) (δ := δ) hc hδ hδε hbasePos
  exact G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_paper_decay_of_real_time_global_log_budget
    n σ hrceil ht0 htSmall hceiln hbasePos hdenBase hval hδ hsizeGlobal hbudgetGlobal

end

end

end Games.Rao
