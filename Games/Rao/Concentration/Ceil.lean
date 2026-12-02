import Games.Rao.Concentration.Budget.PaperExponent

/-!
# Ceiling-threshold form of Rao's concentration tail

Rao states the concentration event as winning at least `(1 - ε + δ)n` coordinates.  Since the
formal event is indexed by a natural number, this file specializes the tail bound to
`Nat.ceil ((1 - ε + δ) * n)`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- If `1 - ε + 3δ/4 ≥ 0` and `k ≤ (δ/4) n`, then `k ≤ ⌈(1 - ε + δ) n⌉`. -/
theorem rao_concentration_k_le_ceil_threshold
    {n k : ℕ} {ε δ : ℝ}
    (hdenNonneg : 0 ≤ 1 - ε + 3 * δ / 4)
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ)) :
    k ≤ Nat.ceil ((1 - ε + δ) * (n : ℝ)) := by
  have hn0 : 0 ≤ (n : ℝ) := by
    positivity
  have htarget : (δ / 4) * (n : ℝ) ≤ (1 - ε + δ) * (n : ℝ) := by
    nlinarith [mul_nonneg hdenNonneg hn0]
  have hk_le : (k : ℝ) ≤ (Nat.ceil ((1 - ε + δ) * (n : ℝ)) : ℝ) := by
    exact le_trans hkSmall (le_trans htarget (Nat.le_ceil _))
  exact_mod_cast hk_le

/-- The denominator bound `(1 - ε + 3δ/4) n ≤ m + 1 - k` for `m = ⌈(1 - ε + δ) n⌉`, when
`1 - ε + 3δ/4 ≥ 0` and `k ≤ (δ/4) n`. -/
theorem rao_concentration_denominator_bound_ceil
    {n k : ℕ} {ε δ : ℝ}
    (hdenNonneg : 0 ≤ 1 - ε + 3 * δ / 4)
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ)) :
    (1 - ε + 3 * δ / 4) * (n : ℝ) ≤
      ((Nat.ceil ((1 - ε + δ) * (n : ℝ)) + 1 - k : ℕ) : ℝ) := by
  have hkm : k ≤ Nat.ceil ((1 - ε + δ) * (n : ℝ)) :=
    rao_concentration_k_le_ceil_threshold hdenNonneg hkSmall
  exact rao_concentration_denominator_bound hkm (Nat.le_ceil _) hkSmall

section
open Probability Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The concentration tail of `rawWinsAtLeastProb_le_two_mul_paper_ratio_of_budget` for the event
of winning at least `⌈(1 - ε + δ) n⌉` coordinates:
`P[at least ⌈(1 - ε + δ) n⌉ wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_of_budget
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k : ℕ} {ε δ x : ℝ}
    (hkn : k ≤ n)
    (hbase : 0 ≤ 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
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
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k := by
  have hkm : k ≤ Nat.ceil ((1 - ε + δ) * (n : ℝ)) :=
    rao_concentration_k_le_ceil_threshold (le_of_lt hdenBase) hkSmall
  exact G.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_budget n σ
    hkn hkm hbase hdenBase (Nat.le_ceil _) hkSmall hval hδ hbasePow hsize hbudget

end

end

end Games.Rao
