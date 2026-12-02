import Mathlib.Data.Finset.Powerset
import Games.Projection.Edge.Conditioned

/-!
# The counting inequality for Rao's concentration bound

This file proves the counting inequality of the concentration part of Rao's paper, used after
Lemma 31: an outcome with at least `m` won coordinates wins every `k`-subset of its won set, hence
at least `m choose k` of the `k`-subsets. Averaging,
`P[at least m wins] · (m choose k) ≤ ∑_{|S| = k} P[win all of S]`, and if each `k`-subset is won
with probability at most `p`, then `P[at least m wins] ≤ (n choose k) / (m choose k) · p`.
-/

namespace Games.Rao

open scoped BigOperators

noncomputable section

section
open Games.EdgeProjectionGame Probability

variable {X Y A B E : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq A]

/-- The set of coordinates won by a repeated edge-sampled strategy on a raw edge vector. -/
def _root_.Games.EdgeProjectionGame.rawWonSet
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (es : Fin n → E) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => G.rawCoordinateWins n σ es i

omit [DecidableEq A] in
@[simp]
theorem _root_.Games.EdgeProjectionGame.mem_rawWonSet
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (es : Fin n → E) (i : Fin n) :
    i ∈ G.rawWonSet n σ es ↔ G.rawCoordinateWins n σ es i := by
  simp [rawWonSet]

omit [DecidableEq A] in
theorem _root_.Games.EdgeProjectionGame.rawWinsOn_iff_subset_rawWonSet
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (es : Fin n → E) :
    G.rawWinsOn n σ S es ↔ S ⊆ G.rawWonSet n σ es := by
  constructor
  · intro h i hi
    exact (G.mem_rawWonSet n σ es i).mpr (h i hi)
  · intro h i hi
    exact (G.mem_rawWonSet n σ es i).mp (h hi)

/-- Probability that a fixed strategy wins at least `m` coordinates. -/
def _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) : ℝ := by
  classical
  exact (FDist.iid G.q n).prob fun es => m ≤ (G.rawWonSet n σ es).card

omit [DecidableEq A] in
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_nonneg
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (m : ℕ) :
    0 ≤ G.rawWinsAtLeastProb n σ m := by
  classical
  unfold rawWinsAtLeastProb
  exact (FDist.iid G.q n).prob_nonneg _

/-- The number of `k`-subsets `S` of `Fin n` such that `σ` wins every coordinate of `S` on the
edge vector `es`. -/
def _root_.Games.EdgeProjectionGame.rawWonSubsetCount
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) (es : Fin n → E) : ℕ := by
  classical
  exact (Finset.univ.powersetCard k).filter (fun S => G.rawWinsOn n σ S es) |>.card

omit [DecidableEq A] in
theorem _root_.Games.EdgeProjectionGame.rawWonSubsetCount_eq_choose
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (k : ℕ) (es : Fin n → E) :
    G.rawWonSubsetCount n σ k es = Nat.choose (G.rawWonSet n σ es).card k := by
  classical
  unfold rawWonSubsetCount
  have hfilter :
      (Finset.univ.powersetCard k).filter (fun S => G.rawWinsOn n σ S es) =
        (G.rawWonSet n σ es).powersetCard k := by
    ext S
    simp [G.rawWinsOn_iff_subset_rawWonSet n σ S es, and_comm]
  rw [hfilter, Finset.card_powersetCard]

omit [DecidableEq A] in
theorem _root_.Games.EdgeProjectionGame.choose_le_rawWonSubsetCount_of_le_card
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} {es : Fin n → E}
    (hm : m ≤ (G.rawWonSet n σ es).card) :
    Nat.choose m k ≤ G.rawWonSubsetCount n σ k es := by
  rw [G.rawWonSubsetCount_eq_choose n σ k es]
  exact Nat.choose_le_choose k hm

omit [DecidableEq A] in
/-- `P[at least m wins] · (m choose k) ≤ ∑_{|S| = k} P[σ wins every coordinate of S]`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_mul_choose_le_sum_rawWinsOnProb
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    {k m : ℕ} :
    G.rawWinsAtLeastProb n σ m * (Nat.choose m k : ℝ) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        G.rawWinsOnProb n σ S := by
  classical
  let μ : FDist (Fin n → E) := FDist.iid G.q n
  let T : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hpoint :
      ∀ es : Fin n → E,
        (if m ≤ (G.rawWonSet n σ es).card then (Nat.choose m k : ℝ) else 0) ≤
          ∑ S ∈ T, if G.rawWinsOn n σ S es then (1 : ℝ) else 0 := by
    intro es
    by_cases hm : m ≤ (G.rawWonSet n σ es).card
    · have hcount := G.choose_le_rawWonSubsetCount_of_le_card n σ (k := k) (m := m) hm
      have hsum :
          (∑ S ∈ T, if G.rawWinsOn n σ S es then (1 : ℝ) else 0) =
            G.rawWonSubsetCount n σ k es := by
        unfold rawWonSubsetCount T
        rw [← Finset.sum_filter]
        simp
      simp [hm, hsum]
      exact_mod_cast hcount
    · simp [hm]
  have hsum_point :
      (∑ es : Fin n → E,
          (μ.p es : ℝ) *
            (if m ≤ (G.rawWonSet n σ es).card then (Nat.choose m k : ℝ) else 0)) ≤
        ∑ es : Fin n → E,
          (μ.p es : ℝ) *
            (∑ S ∈ T, if G.rawWinsOn n σ S es then (1 : ℝ) else 0) := by
    exact Finset.sum_le_sum (by
      intro es _hes
      exact mul_le_mul_of_nonneg_left (hpoint es) (NNReal.coe_nonneg (μ.p es)))
  have hleft :
      (∑ es : Fin n → E,
          (μ.p es : ℝ) *
            (if m ≤ (G.rawWonSet n σ es).card then (Nat.choose m k : ℝ) else 0)) =
        G.rawWinsAtLeastProb n σ m * (Nat.choose m k : ℝ) := by
    unfold rawWinsAtLeastProb FDist.prob FDist.probNNReal μ
    simp only [NNReal.coe_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro es _hes
    by_cases hm : m ≤ (G.rawWonSet n σ es).card
    · simp [hm, mul_comm]
    · simp [hm]
  have hright :
      (∑ es : Fin n → E,
          (μ.p es : ℝ) *
            (∑ S ∈ T, if G.rawWinsOn n σ S es then (1 : ℝ) else 0)) =
        ∑ S ∈ T, G.rawWinsOnProb n σ S := by
    calc
      (∑ es : Fin n → E,
          (μ.p es : ℝ) *
            (∑ S ∈ T, if G.rawWinsOn n σ S es then (1 : ℝ) else 0))
          =
        ∑ S ∈ T, ∑ es : Fin n → E,
          (μ.p es : ℝ) * if G.rawWinsOn n σ S es then (1 : ℝ) else 0 := by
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
          intro es _hes
          by_cases hwin : G.rawWinsOn n σ S es
          · simp [hwin]
          · simp [hwin]
  rw [← hleft, ← hright]
  exact hsum_point

omit [DecidableEq A] in
/-- The counting inequality of Rao's concentration argument: if `k ≤ m` and every `k`-subset of
coordinates is won with probability at most `p`, then
`P[at least m wins] ≤ (n choose k) / (m choose k) · p`. -/
theorem _root_.Games.EdgeProjectionGame.rawWinsAtLeastProb_le_choose_ratio_mul
    (G : EdgeProjectionGame X Y A B E) (n : ℕ)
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

end

end

end Games.Rao
