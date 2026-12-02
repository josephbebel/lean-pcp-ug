import Games.Rao.Averages
import Games.Rao.Concentration.Counting

/-!
# The counting bound in random-subset form

This file restates the counting bound of `Games.Rao.Concentration.Counting` in the random-subset
form used in Rao's concentration argument, the step after Lemma 31 that follows
Schmidt–Siegel–Srinivasan. With `rawUniformKSubsetWinProb` the probability of winning every
coordinate of a uniformly random `k`-subset, the probability of winning at least `m` of the `n`
coordinates is at most `(n choose k) / (m choose k)` times `rawUniformKSubsetWinProb`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.EdgeProjectionGame

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]

/-- The probability that the repeated strategy `σ` wins every coordinate of `S`, averaged over
all `k`-subsets `S` of `Fin n`. -/
def _root_.Games.EdgeProjectionGame.rawUniformKSubsetWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) : ℝ :=
  avgOnFinset ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => G.rawWinsOnProb n σ S)

theorem _root_.Games.EdgeProjectionGame.sum_rawWinsOnProb_eq_choose_mul_rawUniformKSubsetWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        G.rawWinsOnProb n σ S =
      (Nat.choose n k : ℝ) * G.rawUniformKSubsetWinProb n σ k := by
  classical
  let T : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  by_cases hcard : T.card = 0
  · have hT_empty : T = ∅ := Finset.card_eq_zero.mp hcard
    have hchoose : Nat.choose n k = 0 := by
      simpa [T, Fintype.card_fin] using hcard
    simp [rawUniformKSubsetWinProb, avgOnFinset, T, hT_empty, hchoose]
  · have hT : T.Nonempty := Finset.card_ne_zero.mp hcard
    have hchoose_ne : (Nat.choose n k : ℝ) ≠ 0 := by
      have hcard' : Nat.choose n k ≠ 0 := by
        simpa [T, Fintype.card_fin] using hcard
      exact_mod_cast hcard'
    rw [rawUniformKSubsetWinProb, avgOnFinset_eq_div_of_nonempty hT]
    simp [T, Fintype.card_fin]
    field_simp [hchoose_ne]

/-- `P[at least m wins] · (m choose k) ≤ (n choose k) · rawUniformKSubsetWinProb n σ k`: each
outcome with at least `m` wins wins on at least `m choose k` of the `k`-subsets. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_mul_choose_le_choose_mul_rawUniformKSubsetWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} :
    G.rawWinsAtLeastProb n σ m * (Nat.choose m k : ℝ) ≤
      (Nat.choose n k : ℝ) * G.rawUniformKSubsetWinProb n σ k := by
  classical
  calc
    G.rawWinsAtLeastProb n σ m * (Nat.choose m k : ℝ) ≤
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          G.rawWinsOnProb n σ S :=
          G.rawWinsAtLeastProb_mul_choose_le_sum_rawWinsOnProb n σ (k := k) (m := m)
    _ = (Nat.choose n k : ℝ) * G.rawUniformKSubsetWinProb n σ k := by
          rw [G.sum_rawWinsOnProb_eq_choose_mul_rawUniformKSubsetWinProb n σ k]

/-- For `k ≤ m`, the probability of winning at least `m` coordinates is at most
`(n choose k) / (m choose k)` times the win probability of a uniformly random `k`-subset. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_choose_ratio_mul_rawUniformKSubsetWinProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ}
    (hkm : k ≤ m) :
    G.rawWinsAtLeastProb n σ m ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) *
        G.rawUniformKSubsetWinProb n σ k := by
  classical
  have hchoose_pos : 0 < (Nat.choose m k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkm
  have hmul :=
    G.rawWinsAtLeastProb_mul_choose_le_choose_mul_rawUniformKSubsetWinProb
      n σ (k := k) (m := m)
  calc
    G.rawWinsAtLeastProb n σ m =
        (G.rawWinsAtLeastProb n σ m * (Nat.choose m k : ℝ)) /
          (Nat.choose m k : ℝ) := by
          field_simp [ne_of_gt hchoose_pos]
    _ ≤ ((Nat.choose n k : ℝ) * G.rawUniformKSubsetWinProb n σ k) /
        (Nat.choose m k : ℝ) := by
          exact div_le_div_of_nonneg_right hmul hchoose_pos.le
    _ = ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) *
        G.rawUniformKSubsetWinProb n σ k := by
          ring

end

end

end Games.Rao
