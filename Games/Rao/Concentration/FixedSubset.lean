import Games.Rao.Concentration.Simplify

/-!
# Concentration from bounds on fixed coordinate sets

This file proves the step of Rao's concentration argument after Lemma 31. If every set of `k`
coordinates is won with probability at most `C a^k`, the counting inequality and the
binomial-ratio estimate give `P[at least m wins] ≤ C (a / b)^k`, provided `m + 1 - k ≥ b n`.
-/

namespace Games.Rao

noncomputable section

section

open scoped BigOperators

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- If `k ≤ m`, `a ≥ 0`, `b > 0`, `C ≥ 0`, `b n ≤ m + 1 - k`, and every `k`-subset of coordinates
is won with probability at most `C a^k`, then `P[at least m wins] ≤ C (a / b)^k`. The proof
combines the counting inequality of Schmidt–Siegel–Srinivasan with Rao's binomial-ratio
estimate. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_const_ratio_pow_of_fixedSubsetWinProb_le
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {a b C : ℝ}
    (hkm : k ≤ m)
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hC : 0 ≤ C)
    (hden : b * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ))
    (hfixed :
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        G.rawWinsOnProb n σ S ≤ C * a ^ k) :
    G.rawWinsAtLeastProb n σ m ≤ C * (a / b) ^ k := by
  have hblame :=
    G.rawWinsAtLeastProb_le_choose_ratio_mul
      n σ hkm hfixed
  have hratio := choose_ratio_le_pow_div_sub_add_one (n := n) (m := m) (k := k) hkm
  have hsubset_nonneg : 0 ≤ C * a ^ k := by
    positivity
  have hafter_ratio :
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * (C * a ^ k) ≤
        ((n : ℝ) / ((m + 1 - k : ℕ) : ℝ)) ^ k * (C * a ^ k) := by
    exact mul_le_mul_of_nonneg_right hratio hsubset_nonneg
  exact le_trans hblame
    (le_trans hafter_ratio
      (pow_ratio_mul_const_pow_le_const_ratio_pow hkm ha0 hb hC hden))

/-- The case `C = 2` of
`rawWinsAtLeastProb_le_const_ratio_pow_of_fixedSubsetWinProb_le`, the form used after Rao's
Lemma 31. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_two_mul_ratio_pow_of_fixedSubsetWinProb_le
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {a b : ℝ}
    (hkm : k ≤ m)
    (ha0 : 0 ≤ a)
    (hb : 0 < b)
    (hden : b * (n : ℝ) ≤ ((m + 1 - k : ℕ) : ℝ))
    (hfixed :
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        G.rawWinsOnProb n σ S ≤ 2 * a ^ k) :
    G.rawWinsAtLeastProb n σ m ≤ 2 * (a / b) ^ k :=
  G.rawWinsAtLeastProb_le_const_ratio_pow_of_fixedSubsetWinProb_le
    n σ hkm ha0 hb (by norm_num : 0 ≤ (2 : ℝ)) hden hfixed

end

end

end Games.Rao
