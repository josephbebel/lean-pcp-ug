import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
import Games.Rao.Concentration.General.HighLow

/-!
# Many-wins tail bound for general games from a high-prefix estimate

This file combines the high/low form of Lemma 31 of Anup Rao, *Parallel Repetition in Projection
Games and a Concentration Bound*, with the counting step Rao takes from Schmidt–Siegel–Srinivasan:
the probability of winning at least `m` of `n` coordinates is at most `C(n, k) / C(m, k)` times the
probability of winning every coordinate of a uniformly random `k`-subset. Bounding the binomial
ratio by `(n / (m + 1 - k))^k` gives, for an arbitrary finite game, the tail bound
`P[wins ≥ m] ≤ 2 (a / b)^k` from the high-prefix next-coordinate estimate that Rao's Lemma 15
provides (`rawWinsAtLeastProb_le_two_mul_ratio_pow_of_high_step`).
-/

namespace Games.Rao

noncomputable section

open scoped BigOperators

/-- For `k ≤ m`, `C(n, k) / C(m, k) ≤ (n / (m + 1 - k))^k`. -/
theorem general_choose_ratio_le_pow_div_sub_add_one {n m k : ℕ} (hkm : k ≤ m) :
    (((n.choose k : ℕ) : ℝ) / ((m.choose k : ℕ) : ℝ)) ≤
      ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k := by
  have hnum :
      ((n.choose k : ℕ) : ℝ) ≤
        (n : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ) := by
    exact Nat.choose_le_pow_div (α := ℝ) k n
  have hden :
      (((m + 1 - k : ℕ) : ℝ) ^ k) / ((Nat.factorial k : ℕ) : ℝ) ≤
        ((m.choose k : ℕ) : ℝ) := by
    exact Nat.pow_le_choose (α := ℝ) k m
  have hchoose_pos : 0 < ((m.choose k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_pos hkm
  have hd_nat : 0 < m + 1 - k := by omega
  have hden_lower_pos :
      0 < (((m + 1 - k : ℕ) : ℝ) ^ k) / ((Nat.factorial k : ℕ) : ℝ) := by
    positivity
  calc
    (((n.choose k : ℕ) : ℝ) / ((m.choose k : ℕ) : ℝ))
        ≤ ((n : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)) /
            ((m.choose k : ℕ) : ℝ) := by
          exact div_le_div_of_nonneg_right hnum hchoose_pos.le
    _ ≤ ((n : ℝ) ^ k / ((Nat.factorial k : ℕ) : ℝ)) /
          ((((m + 1 - k : ℕ) : ℝ) ^ k) / ((Nat.factorial k : ℕ) : ℝ)) := by
          exact div_le_div_of_nonneg_left (by positivity) hden_lower_pos hden
    _ = ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k := by
          rw [div_div_div_cancel_right₀]
          rw [div_pow]
          exact_mod_cast ne_of_gt (Nat.factorial_pos k)

/-- If `b n ≤ m + 1 - k` (with `k ≤ m`, `0 ≤ a`, `0 < b`, `0 ≤ C`), then
`(n / (m + 1 - k))^k · C a^k ≤ C (a / b)^k`. -/
theorem general_pow_ratio_mul_const_pow_le_const_ratio_pow
    {n m k : ℕ} {a b C : ℝ}
    (hkm : k ≤ m)
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hC : 0 ≤ C)
    (hden : b * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ)) :
    ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k * (C * a ^ k) ≤
      C * (a / b) ^ k := by
  let d : ℝ := ((m + 1 - k : ℕ) : ℝ)
  have hd_nat : 0 < m + 1 - k := by omega
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast hd_nat
  have hn_le : (n : ℝ) ≤ d / b := by
    rw [le_div_iff₀ hb]
    dsimp [d] at hden ⊢
    nlinarith
  have hnd_le : (n : ℝ) / d ≤ (d / b) / d := by
    exact div_le_div_of_nonneg_right hn_le hd.le
  have hratio : (n : ℝ) / d ≤ 1 / b := by
    calc
      (n : ℝ) / d ≤ (d / b) / d := hnd_le
      _ = 1 / b := by
          field_simp [ne_of_gt hb, ne_of_gt hd]
  have hbase : (n : ℝ) / d * a ≤ a / b := by
    calc
      (n : ℝ) / d * a ≤ (1 / b) * a := by
        exact mul_le_mul_of_nonneg_right hratio ha0
      _ = a / b := by
          ring
  have hbase_nonneg : 0 ≤ (n : ℝ) / d * a := by
    positivity
  calc
    ((n : ℝ) / d) ^ k * (C * a ^ k)
        = C * (((n : ℝ) / d * a) ^ k) := by
          rw [mul_pow]
          ring
    _ ≤ C * (a / b) ^ k := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hbase_nonneg hbase k) hC

section

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- For `k ≤ m`, the probability of winning at least `m` coordinates is at most
`(n / (m + 1 - k))^k` times the probability of winning every coordinate of a uniformly random
`k`-subset. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_pow_ratio_mul_rawUniformKSubsetWinProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ}
    (hkm : k ≤ m) :
    G.rawWinsAtLeastProb n σ m ≤
      ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k *
        G.rawUniformKSubsetWinProb n σ k := by
  have hblame :=
    G.rawWinsAtLeastProb_le_choose_ratio_mul_rawUniformKSubsetWinProb n σ hkm
  have hratio := general_choose_ratio_le_pow_div_sub_add_one (n := n) (m := m) (k := k) hkm
  have hunif_nonneg := G.rawUniformKSubsetWinProb_nonneg n σ k
  exact le_trans hblame
    (mul_le_mul_of_nonneg_right hratio hunif_nonneg)

/-- If the random `k`-subset win probability is bounded by `p`, the many-wins event is bounded by
Rao's simplified binomial factor times `p`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_pow_ratio_mul_of_rawUniformKSubsetWinProb_le
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {p : ℝ}
    (hkm : k ≤ m)
    (hp : G.rawUniformKSubsetWinProb n σ k ≤ p) :
    G.rawWinsAtLeastProb n σ m ≤
      ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k * p := by
  have hmany :=
    G.rawWinsAtLeastProb_le_pow_ratio_mul_rawUniformKSubsetWinProb n σ hkm
  have hfactor_nonneg :
      0 ≤ ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k := by
    positivity
  exact le_trans hmany
    (mul_le_mul_of_nonneg_left hp hfactor_nonneg)

/-- If the random `k`-subset win probability is at most `C a^k` and `b n ≤ m + 1 - k`, then the
probability of winning at least `m` coordinates is at most `C (a / b)^k`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_const_ratio_pow_of_rawUniformKSubsetWinProb_le
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {a b C : ℝ}
    (hkm : k ≤ m)
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hC : 0 ≤ C)
    (hden : b * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ))
    (hsubset : G.rawUniformKSubsetWinProb n σ k ≤ C * a ^ k) :
    G.rawWinsAtLeastProb n σ m ≤ C * (a / b) ^ k := by
  have hmany :=
    G.rawWinsAtLeastProb_le_pow_ratio_mul_of_rawUniformKSubsetWinProb_le
      n σ hkm hsubset
  exact le_trans hmany
    (general_pow_ratio_mul_const_pow_le_const_ratio_pow hkm ha0 hb hC hden)

/-- The case `C = 2` of `rawWinsAtLeastProb_le_const_ratio_pow_of_rawUniformKSubsetWinProb_le`,
the form in which Lemma 31's bound `2 a^k` enters. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_two_mul_ratio_pow_of_rawUniformKSubsetWinProb_le
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {a b : ℝ}
    (hkm : k ≤ m)
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hden : b * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ))
    (hsubset : G.rawUniformKSubsetWinProb n σ k ≤ 2 * a ^ k) :
    G.rawWinsAtLeastProb n σ m ≤ 2 * (a / b) ^ k :=
  G.rawWinsAtLeastProb_le_const_ratio_pow_of_rawUniformKSubsetWinProb_le
    n σ hkm ha0 hb (by norm_num : 0 ≤ (2 : ℝ)) hden hsubset

/-- Many-wins tail bound: if every set `S` of fewer than `k` coordinates on which `σ` wins with
probability above `a^k` has average next-coordinate win probability at most `a` (the estimate Rao's
Lemma 15 provides), `k ≤ min n m`, `0 ≤ a`, `0 < b` and `b n ≤ m + 1 - k`, then `σ` wins at least
`m` coordinates with probability at most `2 (a / b)^k`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_two_mul_ratio_pow_of_high_step
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {a b : ℝ}
    (hkn : k ≤ n)
    (hkm : k ≤ m)
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hden : b * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ))
    (hstep :
      ∀ r < k, ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        a ^ k < G.rawWinsOnProb n σ S → G.rawNextWinAvg n σ S ≤ a) :
    G.rawWinsAtLeastProb n σ m ≤ 2 * (a / b) ^ k := by
  have hsubset :
      G.rawUniformKSubsetWinProb n σ k ≤ 2 * a ^ k :=
    G.rawUniformKSubsetWinProb_le_two_mul_pow_of_high_step n σ hkn ha0 hstep
  exact
    G.rawWinsAtLeastProb_le_two_mul_ratio_pow_of_rawUniformKSubsetWinProb_le
      n σ hkm ha0 hb hden hsubset

end

end

end Games.Rao
