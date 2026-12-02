import Games.Rao.Concentration.General.PaperParameters
import Games.Rao.General.Paper.BranchVariables

/-!
# The concentration tail for general games from Lemma 15

Rao's Lemma 15 (the main lemma for general games) says: if the game has value at most `1 - ε`,
one player's answers come from a set of size `2^c`, and `P[win all of S] ≥ 2^{-γ²(n-|S|)+|S|c}`,
then the average over `i ∉ S` of `P[win i | win S]` is at most `1 - ε + 25γ`. This file states
Lemma 15 as a bound on `rawNextWinAvg` and combines it with the induction of Lemma 31 and the
counting inequality to prove, with `γ = δ / 100`,
`P[at least m wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k`, under an exponent condition that
makes every set won with probability above `(1 - ε + δ/4)^k` satisfy the density hypothesis of
Lemma 15.
-/

namespace Games.Rao
open Probability

noncomputable section

open scoped BigOperators

/-- If `|S| = r`, `c r + x k ≤ γ² |outside S|` and `2^{-x} ≤ a`, then
`2^{-γ² |outside S| + c |S|} ≤ a^k`. -/
theorem general_pow2_paper_density_le_pow_of_budget
    {γ c x a : ℝ} {n k r : ℕ} (S : Finset (Fin n))
    (hcard : S.card = r)
    (hbudget : c * (r : ℝ) + x * (k : ℝ) ≤ γ ^ 2 * (Game.outsideCard S : ℝ))
    (hbase : pow2 (-x) ≤ a) :
    pow2 (-(γ ^ 2) * (Game.outsideCard S : ℝ) + c * (S.card : ℝ)) ≤ a ^ k := by
  calc
    pow2 (-(γ ^ 2) * (Game.outsideCard S : ℝ) + c * (S.card : ℝ))
        ≤ pow2 (-(x * (k : ℝ))) := by
          exact pow2_le_pow2 (by
            rw [hcard]
            linarith)
    _ = pow2 ((-x) * (k : ℝ)) := by
          ring_nf
    _ = pow2 (-x) ^ k := by
          rw [pow2_mul_natCast]
    _ ≤ a ^ k := by
          exact pow_le_pow_left₀ (pow2_nonneg (-x)) hbase k

/-- The denominator bound in Rao's final concentration estimate: if `k ≤ m`,
`(1 - ε + δ) n ≤ m` and `k ≤ (δ/4) n`, then `(1 - ε + 3δ/4) n ≤ m + 1 - k`. -/
theorem general_rao_concentration_denominator_bound
    {n k m : ℕ} {ε δ : ℝ}
    (hkm : k ≤ m)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hk : (k : ℝ) ≤ (δ / 4) * (n : ℝ)) :
    (1 - ε + 3 * δ / 4) * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ) := by
  have hk_succ : k ≤ m + 1 := Nat.le_trans hkm (Nat.le_succ m)
  have hcast : ((m + 1 - k : ℕ) : ℝ) = (m : ℝ) + 1 - (k : ℝ) := by
    rw [Nat.cast_sub hk_succ]
    norm_num
  rw [hcast]
  nlinarith [hm, hk]

section
open Games.Game

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Rao's Lemma 15 for arbitrary finite games: if the game has value at most `1 - ε`, Alice's
answers have size at most `2^c`, `γ > 0`, some coordinate lies outside `S`, and
`2^{-γ² |outside S| + c |S|} ≤ P[win all of S]`, then `rawNextWinAvg n σ S ≤ 1 - ε + 25γ`. -/
theorem _root_.Games.Game.rawNextWinAvg_le_one_sub_eps_add_25gamma_of_paperFixedEvent_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty)
    {ε γ c : ℝ}
    (hval : G.value ≤ 1 - ε)
    (hγ : 0 < γ)
    (hA : AnswerAlphabetBound A c)
    (hdense :
      pow2 (-(γ ^ 2) * (outsideCard S : ℝ) + c * (S.card : ℝ)) ≤
        G.rawWinsOnProb n σ S) :
    G.rawNextWinAvg n σ S ≤ 1 - ε + 25 * γ := by
  classical
  have hSpos : 0 < G.rawWinsOnProb n σ S :=
    lt_of_lt_of_le (pow2_pos _) hdense
  have hS : G.rawWinsOnProbNNReal n σ S ≠ 0 := by
    unfold rawWinsOnProb at hSpos
    exact_mod_cast ne_of_gt hSpos
  have hmain :=
    G.avgOutside_conditionedCoordinateWinProb_le_one_sub_eps_add_25gamma_of_paperFixedEvent_density
      n σ S hout hval hγ hA hS hdense
  unfold rawNextWinAvg rawConditionalCoordinateWinProbOrZero
  simp [hS]
  exact hmain

/-- Rao's concentration tail on page 21 for arbitrary games: if the game has value at most
`1 - ε`, Alice's answers have size at most `2^c`, `k ≤ min n m`, `(1 - ε + δ) n ≤ m`,
`k ≤ (δ/4) n`, `2^{-x} ≤ 1 - ε + δ/4`, and every set `S` of `r < k` coordinates satisfies
`c r + x k ≤ (δ/100)² |outside S|`, then
`P[at least m wins] ≤ 2 ((1 - ε + δ/4) / (1 - ε + 3δ/4))^k`. The proof applies Lemma 15 with
`γ = δ / 100` in the induction of Lemma 31. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_paperFixedEvent_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {ε δ c x : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbase : 0 ≤ 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hbasePow : pow2 (-x) ≤ 1 - ε + δ / 4)
    (hbudget :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        c * (r : ℝ) + x * (k : ℝ) ≤ (δ / 100) ^ 2 * (outsideCard S : ℝ)) :
    G.rawWinsAtLeastProb n σ m ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k := by
  classical
  have hden :
      (1 - ε + 3 * δ / 4) * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ) :=
    general_rao_concentration_denominator_bound hkm hm hkSmall
  have hγ : 0 < δ / 100 := by positivity
  have hbase_const : 1 - ε + 25 * (δ / 100) = 1 - ε + δ / 4 := by
    ring
  have hbase' : 0 ≤ 1 - ε + 25 * (δ / 100) := by
    rw [hbase_const]
    exact hbase
  have hstep :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (1 - ε + 25 * (δ / 100)) ^ k < G.rawWinsOnProb n σ S →
          G.rawNextWinAvg n σ S ≤ 1 - ε + 25 * (δ / 100) := by
    intro r hr S hS hhigh
    have hScard : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hrn : r < n := lt_of_lt_of_le hr hkn
    have hout : ((Finset.univ : Finset (Fin n)) \ S).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : S ⊆ (Finset.univ : Finset (Fin n)) :=
        (Finset.mem_powersetCard.mp hS).1
      rw [Finset.card_sdiff_of_subset hsub, hScard]
      simpa [Fintype.card_fin] using Nat.sub_pos_of_lt hrn
    have hdense :
        pow2 (-((δ / 100) ^ 2) * (outsideCard S : ℝ) + c * (S.card : ℝ)) ≤
          G.rawWinsOnProb n σ S := by
      calc
        pow2 (-((δ / 100) ^ 2) * (outsideCard S : ℝ) + c * (S.card : ℝ))
            ≤ (1 - ε + δ / 4) ^ k :=
              general_pow2_paper_density_le_pow_of_budget S hScard
                (hbudget r hr S hS) hbasePow
        _ = (1 - ε + 25 * (δ / 100)) ^ k := by
              rw [hbase_const]
        _ ≤ G.rawWinsOnProb n σ S := le_of_lt hhigh
    exact
      G.rawNextWinAvg_le_one_sub_eps_add_25gamma_of_paperFixedEvent_density
        n σ S hout hval hγ hA hdense
  have htail :=
    G.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_high_step
      (ε := ε) (γ := δ / 100) (b := 1 - ε + 3 * δ / 4)
      n σ hkn hkm hbase' hdenBase hden hstep
  simpa [hbase_const] using htail

/-- The bound of `rawWinsAtLeastProb_le_two_mul_paper_ratio_of_paperFixedEvent_density` for the
maximum over deterministic strategies. -/
theorem _root_.Games.Game.rawWinsAtLeastValue_le_two_mul_paper_ratio_of_paperFixedEvent_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (n : ℕ)
    {k m : ℕ} {ε δ c x : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbase : 0 ≤ 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hbasePow : pow2 (-x) ≤ 1 - ε + δ / 4)
    (hbudget :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        c * (r : ℝ) + x * (k : ℝ) ≤ (δ / 100) ^ 2 * (outsideCard S : ℝ)) :
    G.rawWinsAtLeastValue n m ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k := by
  exact G.rawWinsAtLeastValue_le_of_forall_strategy (by
    intro σ
    exact
      G.rawWinsAtLeastProb_le_two_mul_paper_ratio_of_paperFixedEvent_density
        n σ hkn hkm hbase hdenBase hm hkSmall hval hδ hA hbasePow hbudget)

/-- The bound of `rawWinsAtLeastProb_le_two_mul_paper_ratio_of_paperFixedEvent_density` for a
strategy with shared randomness over a finite set. -/
theorem _root_.Games.Game.randomized_rawWinsAtLeastProb_le_two_mul_paper_ratio_of_paperFixedEvent_density
    (G : Game X Y A B) [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {R : Type*} [Fintype R]
    (ρ : FDist R)
    (n : ℕ)
    (sa : R → (Fin n → X) → (Fin n → A))
    (sb : R → (Fin n → Y) → (Fin n → B))
    {k m : ℕ} {ε δ c x : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (hbase : 0 ≤ 1 - ε + δ / 4)
    (hdenBase : 0 < 1 - ε + 3 * δ / 4)
    (hm : (1 - ε + δ) * (n : ℝ) ≤ (m : ℝ))
    (hkSmall : (k : ℝ) ≤ (δ / 4) * (n : ℝ))
    (hval : G.value ≤ 1 - ε)
    (hδ : 0 < δ)
    (hA : AnswerAlphabetBound A c)
    (hbasePow : pow2 (-x) ≤ 1 - ε + δ / 4)
    (hbudget :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        c * (r : ℝ) + x * (k : ℝ) ≤ (δ / 100) ^ 2 * (outsideCard S : ℝ)) :
    (∑ r, (ρ.p r : ℝ) * G.rawWinsAtLeastProb n (sa r, sb r) m) ≤
      2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k := by
  have hvalue :
      G.rawWinsAtLeastValue n m ≤
        2 * ((1 - ε + δ / 4) / (1 - ε + 3 * δ / 4)) ^ k :=
    G.rawWinsAtLeastValue_le_two_mul_paper_ratio_of_paperFixedEvent_density
      n hkn hkm hbase hdenBase hm hkSmall hval hδ hA hbasePow hbudget
  exact le_trans
    (G.randomized_rawWinsAtLeastProb_le_rawWinsAtLeastValue ρ n sa sb m) hvalue

end

end

end Games.Rao
