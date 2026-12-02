import Games.Rao.Concentration.Budget.LargeN
import Games.Rao.Edge.Paper.FixedEventProductLaw

/-!
# Rao's Theorem 7 for all `δ > 0`

This file removes the auxiliary hypothesis `δ ≤ ε` from the large-`n` form of the concentration
bound of Rao's Theorem 7. If `δ ≤ ε`, the bound is
`rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold`. If `δ > ε`, then the
win threshold `⌈(1 - ε + δ) n⌉` exceeds `n` for positive `n`, so the event is empty.
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- The base `1 - ε + δ / 4` in Rao's concentration theorem is positive for `ε ≤ 1` and
`δ > 0`. -/
theorem raoConcentrationNumeratorBase_pos {ε δ : ℝ}
    (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    0 < 1 - ε + δ / 4 := by
  nlinarith

/-- The denominator base `1 - ε + 3δ / 4` in Rao's concentration theorem is positive for `ε ≤ 1`
and `δ > 0`. -/
theorem raoConcentrationDenominatorBase_pos {ε δ : ℝ}
    (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    0 < 1 - ε + 3 * δ / 4 := by
  nlinarith

/-- The decay base `1 - (δ / 2) / (1 - ε + 3δ / 4)` in Rao's concentration theorem is positive for
`ε ≤ 1` and `δ > 0`. -/
theorem raoConcentrationDecayBase_pos {ε δ : ℝ}
    (hε1 : ε ≤ 1) (hδ : 0 < δ) :
    0 < 1 - (δ / 2) / (1 - ε + 3 * δ / 4) := by
  have hden : 0 < 1 - ε + 3 * δ / 4 :=
    raoConcentrationDenominatorBase_pos hε1 hδ
  rw [sub_pos]
  rw [div_lt_iff₀ hden]
  nlinarith

/-- If `a > 1` and `n > 0`, then `ceil (a n)` is strictly larger than `n`. -/
theorem nat_lt_ceil_mul_nat_of_one_lt {a : ℝ} {n : ℕ}
    (ha : 1 < a) (hn : 0 < n) :
    n < Nat.ceil (a * (n : ℝ)) := by
  rw [Nat.lt_ceil]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  nlinarith

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The probability of winning at least `m` coordinates is at most one. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_one
    (G : EdgeProjectionGame X Y A B E) [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) :
    G.rawWinsAtLeastProb n σ m ≤ 1 := by
  classical
  unfold rawWinsAtLeastProb
  exact (FDist.iid G.q n).prob_le_one _

/-- It is impossible to win at least `m` coordinates when `m > n`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_eq_zero_of_nat_lt
    (G : EdgeProjectionGame X Y A B E) [DecidableEq A]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {m : ℕ} (hm : n < m) :
    G.rawWinsAtLeastProb n σ m = 0 := by
  classical
  unfold rawWinsAtLeastProb FDist.prob FDist.probNNReal
  simp only [NNReal.coe_sum]
  apply Finset.sum_eq_zero
  intro es _hes
  have hcard : (G.rawWonSet n σ es).card ≤ n := by
    simpa using Finset.card_le_univ (s := G.rawWonSet n σ es)
  have hnot : ¬m ≤ (G.rawWonSet n σ es).card := by
    omega
  simp [hnot]

/-- Rao's Theorem 7 (concentration), for every `δ > 0`: if `G` has value at most `1 - ε` with
`ε ≤ 1`, `1 ≤ c`, and `n` is at least `raoDensityEndpointLargeNThreshold c ε δ`, then any strategy
for the `n`-fold game wins at least `⌈(1 - ε + δ) n⌉` coordinates with probability at most
`2 (1 - (δ / 2) / (1 - ε + 3δ / 4))^(δ^2 / 320000 · n / (c - log₂(1 - ε + δ / 4)))`.
If `δ > ε`, the win threshold is above `n` for positive `n`, so the event is empty. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold_all_delta
    (G : EdgeProjectionGame X Y A B E) [Nonempty A] [Nonempty B]
    [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq E]
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {c ε δ : ℝ}
    (hc : 1 ≤ c)
    (hε1 : ε ≤ 1)
    (hδ : 0 < δ)
    (hN : raoDensityEndpointLargeNThreshold c ε δ ≤ (n : ℝ))
    (hval : G.value ≤ 1 - ε) :
    G.rawWinsAtLeastProb n σ (Nat.ceil ((1 - ε + δ) * (n : ℝ))) ≤
      2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
        ((δ ^ 2 / 320000) * (n : ℝ) / (c - log2 (1 - ε + δ / 4))) := by
  by_cases hδε : δ ≤ ε
  · exact G.rawWinsAtLeastProb_ceil_le_two_mul_one_sub_decay_of_largeN_threshold
      n σ hc hδ (le_trans hδε hε1) hδε hN
      (raoConcentrationNumeratorBase_pos hε1 hδ)
      (raoConcentrationDenominatorBase_pos hε1 hδ)
      hval
  · have hδgt : ε < δ := lt_of_not_ge hδε
    by_cases hn0 : n = 0
    · subst n
      have hprob_le :
          G.rawWinsAtLeastProb 0 σ
              (Nat.ceil ((1 - ε + δ) * (((0 : ℕ) : ℝ)))) ≤ 1 :=
        G.rawWinsAtLeastProb_le_one 0 σ _
      calc
        G.rawWinsAtLeastProb 0 σ
            (Nat.ceil ((1 - ε + δ) * (((0 : ℕ) : ℝ)))) ≤ 1 := hprob_le
        _ ≤ 2 := by norm_num
        _ = 2 * (1 - (δ / 2) / (1 - ε + 3 * δ / 4)) ^
            ((δ ^ 2 / 320000) * (((0 : ℕ) : ℝ)) /
              (c - log2 (1 - ε + δ / 4))) := by
              simp
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hfactor : 1 < 1 - ε + δ := by linarith
      have hceil_gt : n < Nat.ceil ((1 - ε + δ) * (n : ℝ)) :=
        nat_lt_ceil_mul_nat_of_one_lt hfactor hnpos
      rw [G.rawWinsAtLeastProb_eq_zero_of_nat_lt n σ hceil_gt]
      have hbase_nonneg : 0 ≤ 1 - (δ / 2) / (1 - ε + 3 * δ / 4) :=
        le_of_lt (raoConcentrationDecayBase_pos hε1 hδ)
      positivity

end

end

end Games.Rao
