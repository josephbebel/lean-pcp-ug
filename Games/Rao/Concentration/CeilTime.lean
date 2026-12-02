import Games.Rao.Concentration.GlobalBudget

/-!
# Rao's concentration tail with prefix length `⌈t⌉`

Rao first defines a real time `t`, then conditions on `⌈t⌉` coordinates. This file states the
concentration tail with `k = ⌈t⌉`, deriving `⌈t⌉ ≤ (δ/4) n` from `t ≥ 0` and `t + 1 ≤ (δ/4) n`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- If `t ≥ 0` and `t + 1 ≤ B`, then `⌈t⌉ ≤ B`. -/
theorem ceil_le_of_nonneg_add_one_le {t B : ℝ} (ht0 : 0 ≤ t) (htB : t + 1 ≤ B) :
    (Nat.ceil t : ℝ) ≤ B := by
  exact le_trans (le_of_lt (Nat.ceil_lt_add_one ht0)) htB

section
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- For real `t ≥ 0` with `t + 1 ≤ (δ/4) n` and `⌈t⌉ ≤ n`: if the game has value at most
`1 - ε` and `n - ⌈t⌉` satisfies the size condition and
`(-log₂(1 - ε + δ/4)) ⌈t⌉ ≤ (δ/400)² (n - ⌈t⌉)`, then
`P[at least ⌈(1 - ε + δ) n⌉ wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^⌈t⌉`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_of_real_time_global_log_budget
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {t ε δ : ℝ}
    (ht0 : 0 ≤ t)
    (htSmall : t + 1 ≤ (δ / 4) * (n : ℝ))
    (hceiln : Nat.ceil t ≤ n)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hsizeGlobal :
      log2 ((5 * (δ / 400) ^ 2)⁻¹) / (2 * (δ / 400) ^ 2) ≤
        ((n - Nat.ceil t : ℕ) : ℝ))
    (hbudgetGlobal :
      (-log2 (1 - ε + δ / 4)) * (Nat.ceil t : ℝ) ≤
        (δ / 400) ^ 2 * ((n - Nat.ceil t : ℕ) : ℝ)) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ Nat.ceil t := by
  have hkSmall : (Nat.ceil t : ℝ) ≤ (δ / 4) * (n : ℝ) :=
    ceil_le_of_nonneg_add_one_le ht0 htSmall
  exact G.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_of_global_log_budget n σ
    hceiln hbasePos hdenBase hkSmall hval hδ hsizeGlobal hbudgetGlobal

end

end

end Games.Rao
