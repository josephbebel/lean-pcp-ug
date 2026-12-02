import Invariance.Mossel.LongCode.OverlapLists
import UniqueGames.InfluenceList.Product.ModulusChoice

/-!
# Product overlap for q-ary long-code influence scores

Specializes the product-overlap inequalities of `Invariance.Mossel.LongCode.OverlapLists` to the
scores of q-ary long-code partitions (`UniqueGames.longCodeInfluenceScore`, the degree-`≤ L`
influence of coordinate `i` summed over all answer fibers). For a nonnegative, balanced partition
summing to one the total score is at most `L (1 - 1/q)`, and along a permutation edge the overlap is
at most `2 L (1 - 1/q) θ` plus `(L (1 - 1/q))²` times the compatible-pair indicator
(`longCodeInfluenceScoreOverlap_le_threshold_add_indicator`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open UniqueGames

noncomputable section

/-- The long-code influence score `i ↦ longCodeInfluenceScore L h i`, as a function `Fin R → ℝ`. -/
def longCodeMosselScore
    {q R : ℕ} [NeZero q] (L : ℕ)
    (h : LongCodeInfluencePartition q R) : Fin R → ℝ :=
  fun i => longCodeInfluenceScore (q := q) (R := R) L h i

/-- The long-code influence scores are nonnegative. -/
theorem longCodeMosselScore_nonneg
    {q R : ℕ} [NeZero q] (L : ℕ)
    (h : LongCodeInfluencePartition q R) (i : Fin R) :
    0 ≤ longCodeMosselScore (q := q) (R := R) L h i := by
  exact longCodeInfluenceScore_nonneg (q := q) (R := R) L h i

/--
For a nonnegative, balanced partition summing to one, the total score is at most
`longCodeInfluenceScoreBudget q L = L (1 - 1/q)`.
-/
theorem sum_longCodeMosselScore_le_budget
    {q R : ℕ} [NeZero q] (L : ℕ)
    {h : LongCodeInfluencePartition q R}
    (hnonneg : LongCodeInfluencePartitionNonneg h)
    (hsum : LongCodeInfluencePartitionSumsToOne h)
    (hbalanced : LongCodeInfluencePartitionBalanced h) :
    (∑ i : Fin R, longCodeMosselScore (q := q) (R := R) L h i)
      ≤ longCodeInfluenceScoreBudget q L := by
  simpa [longCodeMosselScore, longCodeInfluenceScoreBudget] using
    sum_longCodeInfluenceScore_le_of_partition
      (q := q) (R := R) L hnonneg hsum hbalanced

/-- The long-code score overlap along `π` is `productOverlap` of the two endpoint scores. -/
theorem longCodeInfluenceScoreOverlap_eq_productOverlap
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) :
    longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 =
      productOverlap
        (longCodeMosselScore (q := q) (R := R) L h0)
        (longCodeMosselScore (q := q) (R := R) L h1)
        (fun i => π i) := by
  rfl

/--
The compatible-large-pair predicate for the two endpoint scores is the compatibility of their
threshold lists.
-/
theorem longCodeMosselCompatiblePair_iff_scoreListsCompatible
    {q R : ℕ} [NeZero q] (L : ℕ) (θ : ℝ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) :
    HasCompatibleLargePair θ
        (longCodeMosselScore (q := q) (R := R) L h0)
        (longCodeMosselScore (q := q) (R := R) L h1)
        (fun i => π i)
      ↔
    longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1 := by
  constructor
  · intro h
    rcases h with ⟨i, hi0, hi1⟩
    refine ⟨i, ?_, ?_⟩
    · simpa [longCodeInfluenceScoreList, longCodeMosselScore] using hi0
    · simpa [longCodeInfluenceScoreList, longCodeMosselScore] using hi1
  · intro h
    rcases h with ⟨i, hi0, hi1⟩
    refine ⟨i, ?_, ?_⟩
    · simpa [longCodeInfluenceScoreList, longCodeMosselScore] using hi0
    · simpa [longCodeInfluenceScoreList, longCodeMosselScore] using hi1

/-- Pulling a score back along a permutation preserves its total mass. -/
theorem sum_longCodeMosselScore_perm
    {q R : ℕ} [NeZero q] (L : ℕ) (π : Equiv.Perm (Fin R))
    (h : LongCodeInfluencePartition q R) :
    (∑ i : Fin R, longCodeMosselScore (q := q) (R := R) L h (π i)) =
      ∑ i : Fin R, longCodeMosselScore (q := q) (R := R) L h i := by
  exact Fintype.sum_equiv π
    (fun i : Fin R => longCodeMosselScore (q := q) (R := R) L h (π i))
    (fun i : Fin R => longCodeMosselScore (q := q) (R := R) L h i)
    (fun _ => rfl)

/--
Threshold/list inequality for long codes: along a permutation `π`, for nonnegative, balanced
partitions summing to one and `0 ≤ θ`, the score overlap is at most
`2 B θ + B² · 𝟙[compatible pair]` with `B = L (1 - 1/q)`.

This is `productOverlap_le_threshold_add_indicator` with pullback multiplicity `D = 1`, since `π`
is a permutation.
-/
theorem longCodeInfluenceScoreOverlap_le_threshold_add_indicator
    {q R : ℕ} [NeZero q] (L : ℕ) {θ : ℝ}
    (π : Equiv.Perm (Fin R))
    {h0 h1 : LongCodeInfluencePartition q R}
    (hθ : 0 ≤ θ)
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h1non : LongCodeInfluencePartitionNonneg h1)
    (h0sum : LongCodeInfluencePartitionSumsToOne h0)
    (h1sum : LongCodeInfluencePartitionSumsToOne h1)
    (h0balanced : LongCodeInfluencePartitionBalanced h0)
    (h1balanced : LongCodeInfluencePartitionBalanced h1) :
    longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1
      ≤
    (1 + 1) * longCodeInfluenceScoreBudget q L * θ +
      (longCodeInfluenceScoreBudget q L) ^ (2 : ℕ) *
        compatibleLargePairIndicator θ
          (longCodeMosselScore (q := q) (R := R) L h0)
          (longCodeMosselScore (q := q) (R := R) L h1)
          (fun i => π i) := by
  classical
  let scoreF : Fin R → ℝ := longCodeMosselScore (q := q) (R := R) L h0
  let scoreG : Fin R → ℝ := longCodeMosselScore (q := q) (R := R) L h1
  have hF_nonneg : ∀ i : Fin R, 0 ≤ scoreF i := by
    intro i
    exact longCodeMosselScore_nonneg (q := q) (R := R) L h0 i
  have hG_nonneg : ∀ i : Fin R, 0 ≤ scoreG i := by
    intro i
    exact longCodeMosselScore_nonneg (q := q) (R := R) L h1 i
  have hF_total :
      (∑ i : Fin R, scoreF i) ≤ longCodeInfluenceScoreBudget q L := by
    simpa [scoreF] using
      sum_longCodeMosselScore_le_budget
        (q := q) (R := R) L h0non h0sum h0balanced
  have hG_total :
      (∑ i : Fin R, scoreG i) ≤ longCodeInfluenceScoreBudget q L := by
    simpa [scoreG] using
      sum_longCodeMosselScore_le_budget
        (q := q) (R := R) L h1non h1sum h1balanced
  have hpull :
      (∑ i : Fin R, scoreG (π i)) ≤
        (1 : ℝ) * ∑ i : Fin R, scoreG i := by
    have hperm :
        (∑ i : Fin R, scoreG (π i)) = ∑ i : Fin R, scoreG i := by
      simpa [scoreG] using
        sum_longCodeMosselScore_perm (q := q) (R := R) L π h1
    simp [hperm]
  have hbudget_nonneg : 0 ≤ longCodeInfluenceScoreBudget q L :=
    longCodeInfluenceScoreBudget_nonneg q L
  have hbound :=
    productOverlap_le_threshold_add_indicator
      (I := Fin R) (J := Fin R)
      (theta := θ) (D := 1) (d := longCodeInfluenceScoreBudget q L)
      (scoreF := scoreF) (scoreG := scoreG) (π := fun i => π i)
      hθ (by norm_num) hbudget_nonneg
      hF_nonneg hG_nonneg hF_total hG_total hpull
  simpa [scoreF, scoreG, longCodeMosselScore,
    longCodeInfluenceScoreOverlap_eq_productOverlap] using hbound

end

end Invariance.Mossel
