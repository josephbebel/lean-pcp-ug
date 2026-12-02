import UniqueGames.ConstantRegime.InfluenceList.SmoothingTruncation

/-!
# UniqueGames.ConstantRegime.InfluenceList.Smoothed.BlockOverlap

Smoothed coordinate-block product accounting for the long-code product route.

The two-endpoint Lindeberg step naturally controls coordinate-replacement error
by the `L²` masses of the smoothed low-degree coordinate blocks.  The decoded
lists, however, are built from the original low-degree influence scores.  This
file proves the finite comparison between those two quantities.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Smoothed low-degree fiber block mass is nonnegative. -/
theorem longCodeSmoothedLowDegreeFiberBlockMass_nonneg
    {q R : ℕ} [NeZero q] (γ : ℝ) (L : ℕ)
    (h : LongCodeRealFunc q R) (i : Fin R) :
    0 ≤ longCodeSmoothedLowDegreeFiberBlockMass (q := q) (R := R) γ L h i := by
  unfold longCodeSmoothedLowDegreeFiberBlockMass
  exact Probability.avg_nonneg fun _x => sq_nonneg _

/-- Smoothed low-degree endpoint block scores are nonnegative. -/
theorem longCodeSmoothedLowDegreeBlockScore_nonneg
    {q R : ℕ} [NeZero q] (γ : ℝ) (L : ℕ)
    (h : LongCodeInfluencePartition q R) (i : Fin R) :
    0 ≤ longCodeSmoothedLowDegreeBlockScore (q := q) (R := R) γ L h i := by
  unfold longCodeSmoothedLowDegreeBlockScore
  exact Finset.sum_nonneg fun a _ha =>
    longCodeSmoothedLowDegreeFiberBlockMass_nonneg
      (q := q) (R := R) γ L (h a) i

/--
Total smoothed block-score mass is bounded by the corresponding unsmoothed
low-degree influence-score mass.
-/
theorem sum_longCodeSmoothedLowDegreeBlockScore_le_score_sum
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (h : LongCodeInfluencePartition q R) :
    (∑ i : Fin R,
      longCodeSmoothedLowDegreeBlockScore (q := q) (R := R) γ L h i)
      ≤
    ∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h i := by
  exact Finset.sum_le_sum fun i _hi =>
    longCodeSmoothedLowDegreeBlockScore_le_score
      (q := q) (R := R) hγ0 hγ1 L h i

/--
Smoothed block-score mass satisfies the same balanced-partition budget as the
original low-degree influence score.
-/
theorem sum_longCodeSmoothedLowDegreeBlockScore_le_of_partition
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) {h : LongCodeInfluencePartition q R}
    (hnonneg : LongCodeInfluencePartitionNonneg h)
    (hsum : LongCodeInfluencePartitionSumsToOne h)
    (hbalanced : LongCodeInfluencePartitionBalanced h) :
    (∑ i : Fin R,
      longCodeSmoothedLowDegreeBlockScore (q := q) (R := R) γ L h i)
      ≤
    (L : ℝ) * (1 - 1 / q) := by
  exact le_trans
    (sum_longCodeSmoothedLowDegreeBlockScore_le_score_sum
      (q := q) (R := R) hγ0 hγ1 L h)
    (sum_longCodeInfluenceScore_le_of_partition
      (q := q) (R := R) L hnonneg hsum hbalanced)

/--
Product overlap of the two transported smoothed coordinate-block score profiles.
-/
def longCodeSmoothedLowDegreeBlockScoreOverlap
    {q R : ℕ} [NeZero q] (γ : ℝ) (L : ℕ)
    (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) : ℝ :=
  ∑ i : Fin R,
    longCodeSmoothedLowDegreeBlockScore (q := q) (R := R) γ L h0 i *
      longCodeSmoothedLowDegreeBlockScore (q := q) (R := R) γ L h1 (π i)

/-- Smoothed block-score overlap is nonnegative. -/
theorem longCodeSmoothedLowDegreeBlockScoreOverlap_nonneg
    {q R : ℕ} [NeZero q] (γ : ℝ) (L : ℕ)
    (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) :
    0 ≤ longCodeSmoothedLowDegreeBlockScoreOverlap
      (q := q) (R := R) γ L π h0 h1 := by
  unfold longCodeSmoothedLowDegreeBlockScoreOverlap
  exact Finset.sum_nonneg fun i _hi =>
    mul_nonneg
      (longCodeSmoothedLowDegreeBlockScore_nonneg
        (q := q) (R := R) γ L h0 i)
      (longCodeSmoothedLowDegreeBlockScore_nonneg
        (q := q) (R := R) γ L h1 (π i))

/--
The smoothed block-score overlap is bounded by the original low-degree
influence-score overlap.
-/
theorem longCodeSmoothedLowDegreeBlockScoreOverlap_le_scoreOverlap
    {q R : ℕ} [NeZero q] {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) :
    longCodeSmoothedLowDegreeBlockScoreOverlap
      (q := q) (R := R) γ L π h0 h1
      ≤
    longCodeInfluenceScoreOverlap (q := q) (R := R) L π h0 h1 := by
  unfold longCodeSmoothedLowDegreeBlockScoreOverlap
    longCodeInfluenceScoreOverlap
  refine Finset.sum_le_sum ?_
  intro i _hi
  have h0le :
      longCodeSmoothedLowDegreeBlockScore (q := q) (R := R) γ L h0 i
        ≤
      longCodeInfluenceScore (q := q) (R := R) L h0 i :=
    longCodeSmoothedLowDegreeBlockScore_le_score
      (q := q) (R := R) hγ0 hγ1 L h0 i
  have h1le :
      longCodeSmoothedLowDegreeBlockScore (q := q) (R := R) γ L h1 (π i)
        ≤
      longCodeInfluenceScore (q := q) (R := R) L h1 (π i) :=
    longCodeSmoothedLowDegreeBlockScore_le_score
      (q := q) (R := R) hγ0 hγ1 L h1 (π i)
  exact mul_le_mul h0le h1le
    (longCodeSmoothedLowDegreeBlockScore_nonneg
      (q := q) (R := R) γ L h1 (π i))
    (longCodeInfluenceScore_nonneg (q := q) (R := R) L h0 i)

/--
If the original score lists have no compatible pair, then the smoothed
coordinate-block product overlap is small with the same score budget.
-/
theorem longCodeSmoothedLowDegreeBlockScoreOverlap_le_two_mul_mass_mul_threshold_of_no_compatible
    {q R : ℕ} [NeZero q] {γ θ B0 B1 : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (hθ : 0 < θ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R)
    (hmass0 :
      (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h0 i) ≤ B0)
    (hmass1 :
      (∑ i : Fin R, longCodeInfluenceScore (q := q) (R := R) L h1 i) ≤ B1)
    (hno :
      ¬ longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1) :
    longCodeSmoothedLowDegreeBlockScoreOverlap
      (q := q) (R := R) γ L π h0 h1
      ≤ θ * B0 + θ * B1 := by
  exact le_trans
    (longCodeSmoothedLowDegreeBlockScoreOverlap_le_scoreOverlap
      (q := q) (R := R) hγ0 hγ1 L π h0 h1)
    (longCodeInfluenceScoreOverlap_le_two_mul_mass_mul_threshold_of_no_compatible
      (q := q) (R := R) L hθ π h0 h1 hmass0 hmass1 hno)

end

end UniqueGames.ConstantRegime
