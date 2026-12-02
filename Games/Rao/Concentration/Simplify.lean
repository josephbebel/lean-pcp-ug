import Games.Rao.Concentration.Binomial

/-!
# Algebraic simplification of Rao's concentration bound

This file proves the algebra applied after Lemma 31 and the binomial-ratio bound in the
concentration proof of Anup Rao, *Parallel Repetition in Projection Games and a Concentration
Bound*, for edge-sampled projection games: if a uniformly random `k`-subset is won with probability
at most `C a^k` and `b n ≤ m + 1 - k`, then at least `m` coordinates are won with probability at
most `C (a / b)^k`.
-/

namespace Games.Rao

noncomputable section

/-- If `b n ≤ m + 1 - k` (with `k ≤ m`, `0 ≤ a`, `0 < b`, `0 ≤ C`), then
`(n / (m + 1 - k))^k · C a^k ≤ C (a / b)^k`. -/
theorem pow_ratio_mul_const_pow_le_const_ratio_pow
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

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- If the random `k`-subset win probability is at most `C a^k` and `b n ≤ m + 1 - k`, then the
probability of winning at least `m` coordinates is at most `C (a / b)^k`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_const_ratio_pow_of_rawUniformKSubsetWinProb_le
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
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
    (pow_ratio_mul_const_pow_le_const_ratio_pow hkm ha0 hb hC hden)

/-- The case `C = 2` of `rawWinsAtLeastProb_le_const_ratio_pow_of_rawUniformKSubsetWinProb_le`,
the form in which Lemma 31's bound `2 a^k` enters. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_two_mul_ratio_pow_of_rawUniformKSubsetWinProb_le
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {a b : ℝ}
    (hkm : k ≤ m)
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hden : b * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ))
    (hsubset : G.rawUniformKSubsetWinProb n σ k ≤ 2 * a ^ k) :
    G.rawWinsAtLeastProb n σ m ≤ 2 * (a / b) ^ k := by
  exact
    G.rawWinsAtLeastProb_le_const_ratio_pow_of_rawUniformKSubsetWinProb_le
      n σ hkm ha0 hb (by norm_num : 0 ≤ (2 : ℝ)) hden hsubset

end

end

end Games.Rao
