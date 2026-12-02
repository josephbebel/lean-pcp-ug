import Games.Rao.Concentration.General.PaperExponent

/-!
# The concentration tail for general games with Rao's logarithmic exponent

For an arbitrary finite game with value at most `1 - ε` and Alice's answers of size at most
`2^c`, this file proves `P[at least m wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k` with the
exponent `x = -log₂(1 - ε + δ/4)` in the density condition. The condition is first required
for every set `S` of `r < k` coordinates, `c r + x k ≤ (δ/100)² |outside S|`, and then derived
from the single inequality `(c - log₂(1 - ε + δ/4)) k ≤ (δ/100)² (n - k)`. Each form is stated
for a fixed strategy, for the maximum over deterministic strategies, and for strategies with
finite shared randomness.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- `2^{-(-log₂ a)} = a` for `a > 0`. -/
theorem pow2_neg_neg_log2_of_pos {a : ℝ} (ha : 0 < a) :
    pow2 (-(-log2 a)) = a := by
  rw [neg_neg]
  unfold pow2 log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
  have hmul : Real.log 2 * (Real.log a / Real.log 2) = Real.log a := by
    field_simp [hlog2]
  rw [hmul, Real.exp_log ha]

section
open Games.Game

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- If the game has value at most `1 - ε`, Alice's answers have size at most `2^c`,
`k ≤ min n m`, `(1 - ε + δ) n ≤ m`, `k ≤ (δ/4) n`, and every set `S` of `r < k` coordinates
satisfies `c r + (-log₂(1 - ε + δ/4)) k ≤ (δ/100)² |outside S|`, then
`P[at least m wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {ε δ c : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hbudget :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        c * (r : ℝ) + (-log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
          (δ / 100) ^ 2 * (outsideCard S : ℝ)) :
    G.rawWinsAtLeastProb n σ m ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k := by
  exact
    G.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_paperFixedEvent_density
      n σ hkn hkm (le_of_lt hbasePos) hdenBase hm hkSmall hval hδ hA
      (by simpa using le_of_eq (pow2_neg_neg_log2_of_pos hbasePos))
      hbudget

/-- The bound of `rawWinsAtLeastProb_le_two_mul_paper_ratio_of_log_budget` for the maximum over
deterministic strategies. -/
theorem _root_.Games.Game.rawWinsAtLeastValue_le_two_mul_paper_ratio_of_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {k m : ℕ} {ε δ c : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hbudget :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        c * (r : ℝ) + (-log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
          (δ / 100) ^ 2 * (outsideCard S : ℝ)) :
    G.rawWinsAtLeastValue n m ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k := by
  exact G.rawWinsAtLeastValue_le_of_forall_strategy (by
    intro σ
    exact
      G.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_log_budget
        n σ hkn hkm hbasePos hdenBase hm hkSmall hval hδ hA hbudget)

/-- The bound of `rawWinsAtLeastProb_le_two_mul_paper_ratio_of_log_budget` for a strategy with
shared randomness `r ∼ ρ` over a finite set `R`. -/
theorem _root_.Games.Game.randomized_rawWinsAtLeastProb_le_two_mul_paper_ratio_of_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {R : Type*} [Fintype R]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {k m : ℕ} {ε δ c : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbasePos : 0 < 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hbudget :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        c * (r : ℝ) + (-log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
          (δ / 100) ^ 2 * (outsideCard S : ℝ)) :
    (∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastProb n (sa r, sb r) m) ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k := by
  have hvalue :
      G.rawWinsAtLeastValue n m ≤
        2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k :=
    G.rawWinsAtLeastValue_le_two_mul_paper_ratio_of_log_budget
      n hkn hkm hbasePos hdenBase hm hkSmall hval hδ hA hbudget
  exact le_trans
    (G.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue ρ n sa sb m) hvalue

/-- For `c ≥ 0`, the inequality `(c - log₂(1 - ε + δ/4)) k ≤ (δ/100)² (n - k)` implies
`c r + (-log₂(1 - ε + δ/4)) k ≤ (δ/100)² |outside S|` for every set `S` of `r < k`
coordinates. -/
theorem _root_.Games.Game.paper_prefix_budget_of_global_log_budget
    {n k : ℕ} {ε δ c : ℝ}
    (hc : 0 ≤ c)
    (hglobal :
      (c - log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
        (δ / 100) ^ 2 * ((n - k : ℕ) : ℝ)) :
    ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
      c * (r : ℝ) + (-log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
        (δ / 100) ^ 2 * (outsideCard S : ℝ) := by
  intro r hr S hS
  have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
  have hrle : (r : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast Nat.le_of_lt hr
  have hcr : c * (r : ℝ) ≤ c * (k : ℝ) :=
    mul_le_mul_of_nonneg_left hrle hc
  have hleft :
      c * (r : ℝ) + (-log2 (1 - ε + δ / 4)) * (k : ℝ) ≤
        (c - log2 (1 - ε + δ / 4)) * (k : ℝ) := by
    nlinarith
  have houtside :
      ((n - k : ℕ) : ℝ) ≤ (outsideCard S : ℝ) := by
    exact sub_le_outsideCard_cast_of_card_lt (n := n) (k := k) (S := S) (by
      rw [hScard]
      exact hr)
  have hright :
      (δ / 100) ^ 2 * ((n - k : ℕ) : ℝ) ≤
        (δ / 100) ^ 2 * (outsideCard S : ℝ) :=
    mul_le_mul_of_nonneg_left houtside (sq_nonneg (δ / 100))
  exact le_trans hleft (le_trans hglobal hright)

/-- The concentration tail of `rawWinsAtLeastProb_le_two_mul_paper_ratio_of_log_budget` under the
single condition `(c - log₂(1 - ε + δ/4)) k ≤ (δ/100)² (n - k)` with `c ≥ 0`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_global_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {ε δ c : ℝ}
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
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k :=
  G.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_log_budget n σ hkn hkm hbasePos hdenBase
    hm hkSmall hval hδ hA (paper_prefix_budget_of_global_log_budget hc hglobal)

/-- The bound of `rawWinsAtLeastProb_le_two_mul_paper_ratio_of_global_log_budget` for the maximum
over deterministic strategies. -/
theorem _root_.Games.Game.rawWinsAtLeastValue_le_two_mul_paper_ratio_of_global_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {k m : ℕ} {ε δ c : ℝ}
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
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k :=
  G.rawWinsAtLeastValue_le_two_mul_paper_ratio_of_log_budget n hkn hkm hbasePos hdenBase
    hm hkSmall hval hδ hA (paper_prefix_budget_of_global_log_budget hc hglobal)

/-- The bound of `rawWinsAtLeastProb_le_two_mul_paper_ratio_of_global_log_budget` for a strategy
with shared randomness `r ∼ ρ` over a finite set `R`. -/
theorem _root_.Games.Game.randomized_rawWinsAtLeastProb_le_two_mul_paper_ratio_of_global_log_budget
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {R : Type*} [Fintype R]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {k m : ℕ} {ε δ c : ℝ}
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
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k :=
  G.randomized_rawWinsAtLeastProb_le_two_mul_paper_ratio_of_log_budget ρ n sa sb
    hkn hkm hbasePos hdenBase hm hkSmall hval hδ hA
    (paper_prefix_budget_of_global_log_budget hc hglobal)

end

end

end Games.Rao
