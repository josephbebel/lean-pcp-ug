import Games.Rao.Concentration.General.LogBudget

/-!
# The concentration tail for general games in decay form

For an arbitrary finite two-prover game with value at most `1 - ε` and Alice's answer alphabet of
size at most `2^c`, this file rewrites the concentration tail
`2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k` in the paper's final form
`2 (1 - (δ/2) / (1 - ε + 3δ/4))^r`, for any real exponent `r ≤ k`. The bound is stated for a
fixed strategy, for the maximum over deterministic strategies, and for strategies with finite
shared randomness.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- `(1 - ε + δ/4) / (1 - ε + 3δ/4) = 1 - (δ/2) / (1 - ε + 3δ/4)`, the algebra in the last
display of Rao's concentration proof. -/
theorem general_rao_paper_ratio_eq_one_sub {ε δ : ℝ}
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

/-- `(1 - ε + δ/4) / (1 - ε + 3δ/4) > 0` when numerator and denominator are positive. -/
theorem general_rao_paper_ratio_pos {ε δ : ℝ}
    (hnum : 0 < 1 - ε + δ / 4)
    (hden : 0 < 1 - ε + 3 * δ / 4) :
    0 < (1 - ε + δ / 4) / (1 - ε + 3 * δ / 4) :=
  div_pos hnum hden

/-- `(1 - ε + δ/4) / (1 - ε + 3δ/4) < 1` when the denominator is positive and `δ > 0`. -/
theorem general_rao_paper_ratio_lt_one {ε δ : ℝ}
    (hden : 0 < 1 - ε + 3 * δ / 4)
    (hδ : 0 < δ) :
    (1 - ε + δ / 4) / (1 - ε + 3 * δ / 4) < 1 := by
  rw [div_lt_one hden]
  nlinarith

/-- For `0 < q ≤ 1` and real `r ≤ k`, `2 q^k ≤ 2 q^r`. -/
theorem general_two_mul_pow_nat_le_two_mul_rpow_of_ratio {q r : ℝ} {k : ℕ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hrk : r ≤ (k : ℝ)) :
    2 * q ^ k ≤ 2 * q ^ r := by
  have hpow : q ^ (k : ℝ) ≤ q ^ r :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hrk
  have hnat : q ^ k = q ^ (k : ℝ) :=
    (Real.rpow_natCast q k).symm
  rw [hnat]
  exact mul_le_mul_of_nonneg_left hpow (by norm_num : 0 ≤ (2 : ℝ))

section
open Games.Game Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- If the game has value at most `1 - ε`, Alice's answers have size at most `2^c`,
`k ≤ min n m`, `(1 - ε + δ) n ≤ m`, `k ≤ (δ/4) n`, and
`(c - log₂(1 - ε + δ/4)) k ≤ (δ/100)² (n - k)`, then for every real `r ≤ k`,
`P[at least m wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^r`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_two_mul_paper_ratio_rpow_of_global_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {ε δ c r : ℝ}
    (hrk : r ≤ (k : ℝ))
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hc : 0 ≤ c)
    (hglobal :
      (c - log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
        (δ / 100) ^ 2 * ((n - k : ℕ) : ℝ)) :
    G.rawWinsAtLeastProb n σ m ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ r := by
  have htail :=
    G.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_global_log_budget
      n σ hkn hkm hbasePos hdenBase hm hkSmall hval hδ hA hc hglobal
  have hratioPos :
      0 < (1 - ε + δ / 4) / (1 - ε + 3 * δ / 4) :=
    general_rao_paper_ratio_pos hbasePos hdenBase
  have hratioLeOne :
      (1 - ε + δ / 4) / (1 - ε + 3 * δ / 4) ≤ 1 :=
    le_of_lt (general_rao_paper_ratio_lt_one hdenBase hδ)
  exact le_trans htail
    (general_two_mul_pow_nat_le_two_mul_rpow_of_ratio hratioPos hratioLeOne hrk)

/-- Under the hypotheses of
`rawWinsAtLeastProb_le_two_mul_paper_ratio_rpow_of_global_log_budget`, the concentration tail in
the paper's final form: `P[at least m wins] ≤ 2 (1 - (δ/2) / (1 - ε + 3δ/4))^r`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_two_mul_one_sub_decay_of_global_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {ε δ c r : ℝ}
    (hrk : r ≤ (k : ℝ))
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hc : 0 ≤ c)
    (hglobal :
      (c - log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
        (δ / 100) ^ 2 * ((n - k : ℕ) : ℝ)) :
    G.rawWinsAtLeastProb n σ m ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^ r := by
  have hratio :=
    G.rawWinsAtLeastProb_le_two_mul_paper_ratio_rpow_of_global_log_budget
      n σ hrk hkn hkm hbasePos hdenBase hm hkSmall hval hδ hA hc hglobal
  have hdenNe : 1 - ε + 3 * δ / 4 ≠ 0 := ne_of_gt hdenBase
  rwa [general_rao_paper_ratio_eq_one_sub hdenNe] at hratio

/-- The bound of `rawWinsAtLeastProb_le_two_mul_one_sub_decay_of_global_log_budget` for the
maximum over deterministic strategies of the probability of winning at least `m` coordinates. -/
theorem _root_.Games.Game.rawWinsAtLeastValue_le_two_mul_one_sub_decay_of_global_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {k m : ℕ} {ε δ c r : ℝ}
    (hrk : r ≤ (k : ℝ))
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hc : 0 ≤ c)
    (hglobal :
      (c - log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
        (δ / 100) ^ 2 * ((n - k : ℕ) : ℝ)) :
    G.rawWinsAtLeastValue n m ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^ r := by
  exact G.rawWinsAtLeastValue_le_of_forall_strategy (by
    intro σ
    exact
      G.rawWinsAtLeastProb_le_two_mul_one_sub_decay_of_global_log_budget
        n σ hrk hkn hkm hbasePos hdenBase hm hkSmall hval hδ hA hc hglobal)

/-- The bound of `rawWinsAtLeastProb_le_two_mul_one_sub_decay_of_global_log_budget` for a
strategy with shared randomness `r ∼ ρ` over a finite set `R`. -/
theorem _root_.Games.Game.randomized_rawWinsAtLeastProb_le_two_mul_one_sub_decay_of_global_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {R : Type*} [Fintype R]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {k m : ℕ} {ε δ c r : ℝ}
    (hrk : r ≤ (k : ℝ))
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hc : 0 ≤ c)
    (hglobal :
      (c - log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
        (δ / 100) ^ 2 * ((n - k : ℕ) : ℝ)) :
    (∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastProb n (sa r, sb r) m) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^ r := by
  have hvalue :
      G.rawWinsAtLeastValue n m ≤
        2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^ r :=
    G.rawWinsAtLeastValue_le_two_mul_one_sub_decay_of_global_log_budget
      n hrk hkn hkm hbasePos hdenBase hm hkSmall hval hδ hA hc hglobal
  exact le_trans
    (G.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue ρ n sa sb m) hvalue

end

end

end Games.Rao
