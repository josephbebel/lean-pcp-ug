import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic
import Games.Rao.Concentration.Blame

/-!
# Binomial-ratio bounds for Rao's concentration theorem

After the counting step, Rao simplifies the binomial ratio by

`(n choose k) / (m choose k) ≤ (n / (m - k + 1))^k`.

This file proves that estimate over `ℝ` and combines it with the counting bound of
`Games.EdgeProjectionGame.rawWinsAtLeastProb_le_choose_ratio_mul_rawUniformKSubsetWinProb`: the
probability of winning at least `m` of `n` coordinates is at most `(n / (m + 1 - k))^k` times
the probability of winning a uniformly random `k`-subset of coordinates.
-/

namespace Games.Rao

noncomputable section

/-- For `k ≤ m`, `(n choose k) / (m choose k) ≤ (n / (m + 1 - k))^k`, from
`n choose k ≤ n^k / k!` and `(m + 1 - k)^k / k! ≤ m choose k`. -/
theorem choose_ratio_le_pow_div_sub_add_one {n m k : ℕ} (hkm : k ≤ m) :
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

section
open Games.EdgeProjectionGame

open scoped BigOperators

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

theorem _root_.Games.EdgeProjectionGame.rawUniformKSubsetWinProb_nonneg
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) :
    0 ≤ G.rawUniformKSubsetWinProb n σ k := by
  classical
  unfold rawUniformKSubsetWinProb
  exact avgOnFinset_nonneg _ _ (by
    intro S _hS
    exact G.rawWinsOnProb_nonneg n σ S)

/-- For `k ≤ m`, the probability of winning at least `m` coordinates is at most
`(n / (m + 1 - k))^k` times the win probability of a uniformly random `k`-subset of
coordinates. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_pow_ratio_mul_rawUniformKSubsetWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ}
    (hkm : k ≤ m) :
    G.rawWinsAtLeastProb n σ m ≤
      ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k *
        G.rawUniformKSubsetWinProb n σ k := by
  have hblame :=
    G.rawWinsAtLeastProb_le_choose_ratio_mul_rawUniformKSubsetWinProb n σ hkm
  have hratio := choose_ratio_le_pow_div_sub_add_one (n := n) (m := m) (k := k) hkm
  have hunif_nonneg := G.rawUniformKSubsetWinProb_nonneg n σ k
  exact le_trans hblame
    (mul_le_mul_of_nonneg_right hratio hunif_nonneg)

/-- If the win probability of a uniformly random `k`-subset of coordinates is at most `p` and
`k ≤ m`, the probability of winning at least `m` coordinates is at most
`(n / (m + 1 - k))^k · p`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_pow_ratio_mul_of_rawUniformKSubsetWinProb_le
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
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

end

end

end Games.Rao
