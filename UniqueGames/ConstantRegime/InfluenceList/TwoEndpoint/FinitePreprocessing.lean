import UniqueGames.InfluenceList.Local
import UniqueGames.LongCodeMOO.Smoothed.CrossFourier

/-!
# UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.FinitePreprocessing

Finite smoothing/truncation preprocessing for the long-code two-endpoint route.

The analytic invariance theorem should see only the smoothed low-degree objects.
This file proves the deterministic reduction from the original partition cross
acceptance to the sum of those smoothed low-degree complex correlations, with a
fiberwise high-degree tail allowance.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Smoothed low-degree complex cross score for one pair of answer fibers. -/
def longCodeSmoothedLowDegreeFiberComplexCross
    {q R : ℕ} [NeZero q] (rhoPrime lam : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) : ℂ :=
  longCodeComplexInner (q := q) (R := R)
    (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d f)
    (longCodeNoiseC (q := q) (R := R) rhoPrime
      (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d g))

/-- Sum of smoothed low-degree complex cross scores over matching answer fibers. -/
def longCodeSmoothedLowDegreePartitionComplexCross
    {q R : ℕ} [NeZero q] (rhoPrime lam : ℝ) (d : ℕ)
    (h0 h1 : LongCodeInfluencePartition q R) : ℂ :=
  ∑ a : LongCodeValue q,
    longCodeSmoothedLowDegreeFiberComplexCross (q := q) (R := R)
      rhoPrime lam d (h0 a) (h1 a)

/--
Partition-level finite preprocessing: the original cross acceptance at `rho`
is bounded by the real part of the smoothed low-degree complex cross score at
`rhoPrime`, plus one tail allowance per answer fiber.
-/
theorem longCodePartitionCrossAcceptance_le_re_smoothedLowDegreePartitionComplexCross_add_tail
    {q R : ℕ} [NeZero q] {rho rhoPrime lam ε : ℝ}
    (hrho : rho = rhoPrime * lam ^ 2)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    {d : ℕ} (htail : rho ^ (d + 1) ≤ ε)
    {h0 h1 : LongCodeInfluencePartition q R}
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h0sum : LongCodeInfluencePartitionSumsToOne h0)
    (h1non : LongCodeInfluencePartitionNonneg h1)
    (h1sum : LongCodeInfluencePartitionSumsToOne h1) :
    longCodePartitionCrossAcceptance (q := q) (R := R) rho h0 h1
      ≤
    (longCodeSmoothedLowDegreePartitionComplexCross (q := q) (R := R)
      rhoPrime lam d h0 h1).re + (q : ℝ) * ε := by
  unfold longCodePartitionCrossAcceptance
    longCodeSmoothedLowDegreePartitionComplexCross
    longCodeSmoothedLowDegreeFiberComplexCross
  calc
    ∑ a : LongCodeValue q,
        longCodeInner (q := q) (R := R) (h0 a)
          (longCodeNoise (q := q) (R := R) rho (h1 a))
        ≤
      ∑ a : LongCodeValue q,
        ((longCodeComplexInner (q := q) (R := R)
            (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d (h0 a))
            (longCodeNoiseC (q := q) (R := R) rhoPrime
              (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d (h1 a)))).re
            + ε) := by
        refine Finset.sum_le_sum ?_
        intro a _ha
        exact longCodeInner_le_re_complexInner_smoothedLowDegreeByScaleC_noiseC_add_eps
          (q := q) (R := R) hrho hrho0 hrho1 htail
          (f := h0 a) (g := h1 a)
          (fun x => h0non a x)
          (fun x => LongCodeInfluencePartition_le_one h0non h0sum a x)
          (fun x => h1non a x)
          (fun x => LongCodeInfluencePartition_le_one h1non h1sum a x)
    _ =
      (∑ a : LongCodeValue q,
        (longCodeComplexInner (q := q) (R := R)
          (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d (h0 a))
          (longCodeNoiseC (q := q) (R := R) rhoPrime
            (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d (h1 a)))).re)
        + (q : ℝ) * ε := by
          rw [Finset.sum_add_distrib]
          simp [LongCodeValue, ZMod.card, nsmul_eq_mul]
    _ =
      (∑ a : LongCodeValue q,
        longCodeComplexInner (q := q) (R := R)
          (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d (h0 a))
          (longCodeNoiseC (q := q) (R := R) rhoPrime
            (longCodeSmoothedLowDegreeByScaleC (q := q) (R := R) lam d (h1 a)))).re
        + (q : ℝ) * ε := by
          simp

/--
Transported-edge version of the finite preprocessing reduction.  The right
endpoint is first transported by the edge permutation, matching the local
verifier cross-acceptance surface.
-/
theorem longCodeTransportedPartitionCrossAcceptance_le_re_smoothedLowDegreePartitionComplexCross_add_tail
    {q R : ℕ} [NeZero q] {rho rhoPrime lam ε : ℝ}
    (hrho : rho = rhoPrime * lam ^ 2)
    (hrho0 : 0 ≤ rho) (hrho1 : rho ≤ 1)
    {d : ℕ} (htail : rho ^ (d + 1) ≤ ε)
    (π : Equiv.Perm (Fin R))
    {h0 h1 : LongCodeInfluencePartition q R}
    (h0non : LongCodeInfluencePartitionNonneg h0)
    (h0sum : LongCodeInfluencePartitionSumsToOne h0)
    (h1non : LongCodeInfluencePartitionNonneg h1)
    (h1sum : LongCodeInfluencePartitionSumsToOne h1) :
    longCodeTransportedPartitionCrossAcceptance
        (q := q) (R := R) π rho h0 h1
      ≤
    (longCodeSmoothedLowDegreePartitionComplexCross (q := q) (R := R)
      rhoPrime lam d h0 (longCodeTransportPartition (q := q) (R := R) π h1)).re
      + (q : ℝ) * ε := by
  unfold longCodeTransportedPartitionCrossAcceptance
  exact longCodePartitionCrossAcceptance_le_re_smoothedLowDegreePartitionComplexCross_add_tail
    (q := q) (R := R) hrho hrho0 hrho1 htail
    h0non h0sum
    (longCodeTransportPartition_nonneg (q := q) (R := R) π h1non)
    (longCodeTransportPartition_sumsToOne (q := q) (R := R) π h1sum)

end

end UniqueGames.ConstantRegime
