import Mathlib.Data.Finset.Powerset
import Games.General.Basic
import Games.Rao.Averages

/-!
# The counting inequality for general games

This file proves the counting step of Rao's concentration argument for arbitrary finite
two-prover games (`Games.Game`), where no projection property is used. An outcome with at least
`m` won coordinates wins at least `m choose k` of the `k`-subsets of coordinates; averaging gives
`P[at least m wins] · (m choose k) ≤ (n choose k) · rawUniformKSubsetWinProb n σ k`, where
`rawUniformKSubsetWinProb` is the probability of winning a uniformly random `k`-subset.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.Game Probability

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- The number of `k`-subsets `S` of `Fin n` such that `σ` wins every coordinate of `S` on the
question vector `q`. -/
def _root_.Games.Game.rawWonSubsetCount
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) (q : Fin n → X × Y) : ℕ := by
  classical
  exact (Finset.univ.powersetCard k).filter (fun S => G.rawWinsOn n σ S q) |>.card

theorem _root_.Games.Game.rawWonSubsetCount_eq_choose
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) (q : Fin n → X × Y) :
    G.rawWonSubsetCount n σ k q = Nat.choose (G.rawWonSet n σ q).card k := by
  classical
  unfold rawWonSubsetCount
  have hfilter :
      (Finset.univ.powersetCard k).filter (fun S => G.rawWinsOn n σ S q) =
        (G.rawWonSet n σ q).powersetCard k := by
    ext S
    simp [G.rawWinsOn_iff_subset_rawWonSet n σ S q, and_comm]
  rw [hfilter, Finset.card_powersetCard]

theorem _root_.Games.Game.choose_le_rawWonSubsetCount_of_le_card
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {q : Fin n → X × Y}
    (hm : m ≤ (G.rawWonSet n σ q).card) :
    Nat.choose m k ≤ G.rawWonSubsetCount n σ k q := by
  rw [G.rawWonSubsetCount_eq_choose n σ k q]
  exact Nat.choose_le_choose k hm

/-- `P[at least m wins] · (m choose k) ≤ ∑_{|S| = k} P[σ wins every coordinate of S]`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_mul_choose_le_sum_rawWinsOnProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} :
    G.rawWinsAtLeastProb n σ m * (Nat.choose m k : ℝ) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        G.rawWinsOnProb n σ S := by
  classical
  let μ : FDist (Fin n → X × Y) := FDist.iid G.q n
  let T : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hpoint :
      ∀ q : Fin n → X × Y,
        (if m ≤ (G.rawWonSet n σ q).card then (Nat.choose m k : ℝ) else 0) ≤
          ∑ S ∈ T, if G.rawWinsOn n σ S q then (1 : ℝ) else 0 := by
    intro q
    by_cases hm : m ≤ (G.rawWonSet n σ q).card
    · have hcount := G.choose_le_rawWonSubsetCount_of_le_card n σ (k := k) (m := m) hm
      have hsum :
          (∑ S ∈ T, if G.rawWinsOn n σ S q then (1 : ℝ) else 0) =
            G.rawWonSubsetCount n σ k q := by
        unfold rawWonSubsetCount T
        rw [← Finset.sum_filter]
        simp
      simp [hm, hsum]
      exact_mod_cast hcount
    · simp [hm]
  have hsum_point :
      (∑ q : Fin n → X × Y,
          (μ.p q : ℝ) *
            (if m ≤ (G.rawWonSet n σ q).card then (Nat.choose m k : ℝ) else 0)) ≤
        ∑ q : Fin n → X × Y,
          (μ.p q : ℝ) *
            (∑ S ∈ T, if G.rawWinsOn n σ S q then (1 : ℝ) else 0) := by
    exact Finset.sum_le_sum (by
      intro q _hq
      exact mul_le_mul_of_nonneg_left (hpoint q) (NNReal.coe_nonneg (μ.p q)))
  have hleft :
      (∑ q : Fin n → X × Y,
          (μ.p q : ℝ) *
            (if m ≤ (G.rawWonSet n σ q).card then (Nat.choose m k : ℝ) else 0)) =
        G.rawWinsAtLeastProb n σ m * (Nat.choose m k : ℝ) := by
    unfold rawWinsAtLeastProb FDist.prob FDist.probNNReal μ
    simp only [NNReal.coe_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro q _hq
    by_cases hm : m ≤ (G.rawWonSet n σ q).card
    · simp [hm, mul_comm]
    · simp [hm]
  have hright :
      (∑ q : Fin n → X × Y,
          (μ.p q : ℝ) *
            (∑ S ∈ T, if G.rawWinsOn n σ S q then (1 : ℝ) else 0)) =
        ∑ S ∈ T, G.rawWinsOnProb n σ S := by
    calc
      (∑ q : Fin n → X × Y,
          (μ.p q : ℝ) *
            (∑ S ∈ T, if G.rawWinsOn n σ S q then (1 : ℝ) else 0))
          =
        ∑ S ∈ T, ∑ q : Fin n → X × Y,
          (μ.p q : ℝ) * if G.rawWinsOn n σ S q then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro S _hS
          rw [Finset.mul_sum]
      _ = ∑ S ∈ T, G.rawWinsOnProb n σ S := by
          refine Finset.sum_congr rfl ?_
          intro S _hS
          rw [G.rawWinsOnProb_eq_iid_prob n σ S]
          unfold FDist.prob FDist.probNNReal μ
          simp only [NNReal.coe_sum]
          refine Finset.sum_congr rfl ?_
          intro q _hq
          by_cases hwin : G.rawWinsOn n σ S q
          · simp [hwin]
          · simp [hwin]
  rw [← hleft, ← hright]
  exact hsum_point

/-- The counting inequality: if `k ≤ m` and every `k`-subset of coordinates is won with
probability at most `p`, then `P[at least m wins] ≤ (n choose k) / (m choose k) · p`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_le_choose_ratio_mul
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {p : ℝ}
    (hkm : k ≤ m)
    (hsub :
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        G.rawWinsOnProb n σ S ≤ p) :
    G.rawWinsAtLeastProb n σ m ≤
      ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * p := by
  classical
  have hchoose_pos : 0 < (Nat.choose m k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkm
  have hsum_le :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        G.rawWinsOnProb n σ S ≤
      (Nat.choose n k : ℝ) * p := by
    calc
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          G.rawWinsOnProb n σ S
          ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, p := by
            exact Finset.sum_le_sum (by
              intro S hS
              exact hsub S hS)
      _ = (Nat.choose n k : ℝ) * p := by
            simp
  have hmain :=
    G.rawWinsAtLeastProb_mul_choose_le_sum_rawWinsOnProb n σ (k := k) (m := m)
  have hmul :
      G.rawWinsAtLeastProb n σ m * (Nat.choose m k : ℝ) ≤
        (Nat.choose n k : ℝ) * p := le_trans hmain hsum_le
  calc
    G.rawWinsAtLeastProb n σ m =
        (G.rawWinsAtLeastProb n σ m * (Nat.choose m k : ℝ)) /
          (Nat.choose m k : ℝ) := by
          field_simp [ne_of_gt hchoose_pos]
    _ ≤ ((Nat.choose n k : ℝ) * p) / (Nat.choose m k : ℝ) := by
          exact div_le_div_of_nonneg_right hmul hchoose_pos.le
    _ = ((Nat.choose n k : ℝ) / (Nat.choose m k : ℝ)) * p := by
          ring

/-- The probability that `σ` wins every coordinate of `S`, averaged over all `k`-subsets `S` of
`Fin n`. -/
def _root_.Games.Game.rawUniformKSubsetWinProb
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) : ℝ :=
  avgOnFinset ((Finset.univ : Finset (Fin n)).powersetCard k)
    (fun S => G.rawWinsOnProb n σ S)

theorem _root_.Games.Game.rawUniformKSubsetWinProb_nonneg
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) :
    0 ≤ G.rawUniformKSubsetWinProb n σ k := by
  classical
  unfold rawUniformKSubsetWinProb
  exact avgOnFinset_nonneg _ _ (by
    intro S _hS
    exact G.rawWinsOnProb_nonneg n σ S)

theorem _root_.Games.Game.sum_rawWinsOnProb_eq_choose_mul_rawUniformKSubsetWinProb
    (G : Game X Y A B) (n : ℕ)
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

/-- `P[at least m wins] · (m choose k) ≤ (n choose k) · rawUniformKSubsetWinProb n σ k`. -/
theorem _root_.Games.Game.rawWinsAtLeastProb_mul_choose_le_choose_mul_rawUniformKSubsetWinProb
    (G : Game X Y A B) (n : ℕ)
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
theorem _root_.Games.Game.rawWinsAtLeastProb_le_choose_ratio_mul_rawUniformKSubsetWinProb
    (G : Game X Y A B) (n : ℕ)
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
