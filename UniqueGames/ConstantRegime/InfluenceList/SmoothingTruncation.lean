import UniqueGames.InfluenceList.Local
import UniqueGames.LongCodeMOO.Smoothed.Mean
import UniqueGames.LongCodeMOO.Smoothed.CoordinateBlock

/-!
# UniqueGames.ConstantRegime.InfluenceList.SmoothingTruncation

Finite preprocessing lemmas for the long-code influence-list route.

This file records the deterministic part of the paper proof that happens before
the analytic Lindeberg replacement: applying the smoothed low-degree
truncation fiberwise preserves balanced means, and the coordinate-block masses
of the smoothed truncations are bounded by the original low-degree influences.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Apply the smoothed degree-`L` truncation to every answer fiber. -/
def longCodeSmoothedLowDegreePartition
    {q R : ℕ} [NeZero q] (γ : ℝ) (L : ℕ)
    (h : LongCodeInfluencePartition q R) : LongCodeInfluencePartition q R :=
  fun a => longCodeSmoothedLowDegreePart (q := q) (R := R) γ L (h a)

/-- Fiberwise mean preservation for smoothed low-degree partitions. -/
theorem longCodeMean_smoothedLowDegreePartition_eq
    {q R : ℕ} [NeZero q] (γ : ℝ) (L : ℕ)
    (h : LongCodeInfluencePartition q R) (a : LongCodeValue q) :
    longCodeMean
        (longCodeSmoothedLowDegreePartition (q := q) (R := R) γ L h a)
      =
    longCodeMean (h a) := by
  exact longCodeMean_smoothedLowDegreePart_eq_mean_deterministic
    (q := q) (R := R) γ L (h a)

/-- Smoothed low-degree truncation preserves balanced answer-fiber means. -/
theorem longCodeSmoothedLowDegreePartition_balanced
    {q R : ℕ} [NeZero q] {γ : ℝ} {L : ℕ}
    {h : LongCodeInfluencePartition q R}
    (hbalanced : LongCodeInfluencePartitionBalanced h) :
    LongCodeInfluencePartitionBalanced
      (longCodeSmoothedLowDegreePartition (q := q) (R := R) γ L h) := by
  intro a
  rw [longCodeMean_smoothedLowDegreePartition_eq]
  exact hbalanced a

/-- Squared `i`-block mass of the smoothed low-degree truncation of one fiber. -/
def longCodeSmoothedLowDegreeFiberBlockMass
    {q R : ℕ} [NeZero q] (γ : ℝ) (L : ℕ)
    (h : LongCodeRealFunc q R) (i : Fin R) : ℝ :=
  Probability.avg fun x : LongCodePoint q R =>
    (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ L i h x) ^ 2

/--
The smoothed low-degree coordinate-block mass is bounded by the original
degree-`L` influence.
-/
theorem longCodeSmoothedLowDegreeFiberBlockMass_le_influence
    {q R : ℕ} [NeZero q] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeSmoothedLowDegreeFiberBlockMass (q := q) (R := R) γ L h i
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) L h i := by
  exact avg_sq_longCodeSmoothedLowDegreeCoordBlock_le_influence
    (q := q) (R := R) hγ0 hγ1 L i h

/-- Endpoint score obtained from smoothed low-degree coordinate-block masses. -/
def longCodeSmoothedLowDegreeBlockScore
    {q R : ℕ} [NeZero q] (γ : ℝ) (L : ℕ)
    (h : LongCodeInfluencePartition q R) (i : Fin R) : ℝ :=
  ∑ a : LongCodeValue q,
    longCodeSmoothedLowDegreeFiberBlockMass (q := q) (R := R) γ L (h a) i

/--
The smoothed coordinate-block score is pointwise bounded by the original
low-degree influence score.
-/
theorem longCodeSmoothedLowDegreeBlockScore_le_score
    {q R : ℕ} [NeZero q] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (h : LongCodeInfluencePartition q R) (i : Fin R) :
    longCodeSmoothedLowDegreeBlockScore (q := q) (R := R) γ L h i
      ≤
    longCodeInfluenceScore (q := q) (R := R) L h i := by
  unfold longCodeSmoothedLowDegreeBlockScore longCodeInfluenceScore
  exact Finset.sum_le_sum fun a _ha =>
    longCodeSmoothedLowDegreeFiberBlockMass_le_influence
      (q := q) (R := R) hγ0 hγ1 L (h a) i

/--
No-common coordinate-block condition after smoothing/truncation.

This is the deterministic hypothesis passed to the generalized two-function
invariance step: for each transported coordinate and answer fiber, at least one
smoothed endpoint has small coordinate-block `L²` mass.
-/
def LongCodeSmoothedLowDegreeNoCommonInfluence
    {q R : ℕ} [NeZero q] (γ : ℝ) (L : ℕ) (θ : ℝ)
    (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R) : Prop :=
  ∀ i : Fin R, ∀ a : LongCodeValue q,
    min
      (longCodeSmoothedLowDegreeFiberBlockMass (q := q) (R := R) γ L (h0 a) i)
      (longCodeSmoothedLowDegreeFiberBlockMass (q := q) (R := R) γ L (h1 a) (π i))
        ≤ θ

/--
The original no-common low-degree influence condition passes to smoothed
low-degree coordinate-block masses.
-/
theorem longCodeSmoothedLowDegreeNoCommonInfluence_of_noCommonInfluence
    {q R : ℕ} [NeZero q] {γ θ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R)
    (hno : LongCodeNoCommonInfluence (q := q) (R := R) L θ π h0 h1) :
    LongCodeSmoothedLowDegreeNoCommonInfluence
      (q := q) (R := R) γ L θ π h0 h1 := by
  intro i a
  calc
    min
        (longCodeSmoothedLowDegreeFiberBlockMass (q := q) (R := R) γ L (h0 a) i)
        (longCodeSmoothedLowDegreeFiberBlockMass (q := q) (R := R) γ L (h1 a) (π i))
        ≤
      min
        (longCodeLowDegreeInfluence (q := q) (R := R) L (h0 a) i)
        (longCodeLowDegreeInfluence (q := q) (R := R) L (h1 a) (π i)) := by
          exact min_le_min
            (longCodeSmoothedLowDegreeFiberBlockMass_le_influence
              (q := q) (R := R) hγ0 hγ1 L (h0 a) i)
            (longCodeSmoothedLowDegreeFiberBlockMass_le_influence
              (q := q) (R := R) hγ0 hγ1 L (h1 a) (π i))
    _ ≤ θ := hno i a

/--
Absence of a compatible score-list pair implies the smoothed/truncated
no-common coordinate-block condition.
-/
theorem longCodeSmoothedLowDegreeNoCommonInfluence_of_not_compatible
    {q R : ℕ} [NeZero q] {γ θ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (L : ℕ) (π : Equiv.Perm (Fin R))
    (h0 h1 : LongCodeInfluencePartition q R)
    (hno :
      ¬ longCodeScoreListsCompatible (q := q) (R := R) L θ π h0 h1) :
    LongCodeSmoothedLowDegreeNoCommonInfluence
      (q := q) (R := R) γ L θ π h0 h1 := by
  exact longCodeSmoothedLowDegreeNoCommonInfluence_of_noCommonInfluence
    (q := q) (R := R) hγ0 hγ1 L π h0 h1
    (noCommonInfluence_of_not_compatible
      (q := q) (R := R) L π h0 h1 hno)

end

end UniqueGames.ConstantRegime
