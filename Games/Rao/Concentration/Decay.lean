import Games.Rao.Concentration.CeilTime

/-!
# Final decay form for Rao's concentration bound

The proof of Theorem 7 ends by replacing the sampled prefix length `⌈t⌉` by a smaller real
exponent `r`, then rewriting the ratio
`(1 - ε + δ / 4) / (1 - ε + 3δ / 4)` as
`1 - (δ / 2) / (1 - ε + 3δ / 4)`.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- The identity `(1 - ε + δ / 4) / (1 - ε + 3δ / 4) = 1 - (δ / 2) / (1 - ε + 3δ / 4)` used in the
last display of the proof of Rao's Theorem 7. -/
theorem rao_paper_ratio_eq_one_sub {ε δ : ℝ}
    (hden : 1 - ε + 3 * δ / 4 ≠ 0) :
    (1 - ε + δ / 4) / (1 - ε + 3 * δ / 4) =
      1 - (δ / 2) / (1 - ε + 3 * δ / 4) := by
  let d : ℝ := 1 - ε + 3 * δ / 4
  have hd : d ≠ 0 := by
    simpa [d] using hden
  have hnum : 1 - ε + δ / 4 = d - δ / 2 := by
    dsimp [d]
    ring
  rw [hnum]
  change (d - δ / 2) / d = 1 - (δ / 2) / d
  field_simp [hd]

/-- The ratio `(1 - ε + δ / 4) / (1 - ε + 3δ / 4)` in Rao's concentration tail is positive. -/
theorem rao_paper_ratio_pos {ε δ : ℝ}
    (hnum : 0 < 1 - ε + δ / 4)
    (hden : 0 < 1 - ε + 3 * δ / 4) :
    0 < (1 - ε + δ / 4) / (1 - ε + 3 * δ / 4) :=
  div_pos hnum hden

/-- The ratio `(1 - ε + δ / 4) / (1 - ε + 3δ / 4)` is below one when `δ > 0`. -/
theorem rao_paper_ratio_lt_one {ε δ : ℝ}
    (hden : 0 < 1 - ε + 3 * δ / 4)
    (hδ : 0 < δ) :
    (1 - ε + δ / 4) / (1 - ε + 3 * δ / 4) < 1 := by
  rw [div_lt_one hden]
  nlinarith

/-- For `q ∈ (0, 1]` and a real `r ≤ k`, `2 q^k ≤ 2 q^r`: lowering the exponent increases the
power. -/
theorem two_mul_pow_nat_le_two_mul_rpow_of_ratio {q r : ℝ} {k : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hrk : r ≤ (k : ℝ)) :
    2 * q ^ k ≤ 2 * q ^ r := by
  have hpow : q ^ (k : ℝ) ≤ q ^ r :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hrk
  have hnat : q ^ k = q ^ (k : ℝ) :=
    (Real.rpow_natCast q k).symm
  rw [hnat]
  exact mul_le_mul_of_nonneg_left hpow (by norm_num : 0 ≤ (2 : ℝ))

section
open Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- Rao's concentration tail with the exponent `⌈t⌉` replaced by any real `r ≤ ⌈t⌉`: under the
size and budget hypotheses, the probability that `σ` wins at least `⌈(1 - ε + δ) n⌉` of the `n`
coordinates is at most `2 ((1 - ε + δ / 4) / (1 - ε + 3δ / 4))^r`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_rpow_of_real_time_global_log_budget
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {t ε δ r : ℝ}
    (hrceil : r ≤ (Nat.ceil t : ℝ))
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
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ r := by
  have htail :=
    G.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_of_real_time_global_log_budget
      n σ ht0 htSmall hceiln hbasePos hdenBase hval hδ hsizeGlobal hbudgetGlobal
  have hratioPos :
      0 < (1 - ε + δ / 4) / (1 - ε + 3 * δ / 4) :=
    rao_paper_ratio_pos hbasePos hdenBase
  have hratioLeOne :
      (1 - ε + δ / 4) / (1 - ε + 3 * δ / 4) ≤ 1 :=
    le_of_lt (rao_paper_ratio_lt_one hdenBase hδ)
  exact le_trans htail
    (two_mul_pow_nat_le_two_mul_rpow_of_ratio hratioPos hratioLeOne hrceil)

/-- The final decay form of Rao's Theorem 7: the same tail bound as
`rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_rpow_of_real_time_global_log_budget`, with base
`1 - (δ / 2) / (1 - ε + 3δ / 4)`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_paper_decay_of_real_time_global_log_budget
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {t ε δ r : ℝ}
    (hrceil : r ≤ (Nat.ceil t : ℝ))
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
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^ r := by
  have hratio :=
    G.rawWinsAtLeastProb_ceil_le_two_mul_paper_ratio_rpow_of_real_time_global_log_budget
      n σ hrceil ht0 htSmall hceiln hbasePos hdenBase hval hδ hsizeGlobal hbudgetGlobal
  have hdenNe : 1 - ε + 3 * δ / 4 ≠ 0 := ne_of_gt hdenBase
  rwa [rao_paper_ratio_eq_one_sub hdenNe] at hratio

end

end

end Games.Rao
