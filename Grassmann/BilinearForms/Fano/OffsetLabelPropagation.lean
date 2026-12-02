import Grassmann.BilinearForms.Fano.GoodPairAssembly

/-!
# Propagation of constant-like Fano labels

This file is part of the Fano-plane localization for three row coordinates.  It assigns a sign
label `conditionalOffsetLabel` to a cross at a row direction by rounding the mean of the
conditional profile.  On the constant-like (offset) branch this mean has magnitude at least `1/2`,
so Jensen's inequality shows that two offset branches with close profiles give the same label at
their common Fano point.  Averaged over the Fano incidences, the disagreement of these labels, and
hence the decoding error of the Fano medoid decoder, is bounded by the overlap disagreement plus
twice the rate of incidences outside the offset branch.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

/-- Squared distance between the means of two finite real profiles is at most
their squared `L²` distance. -/
theorem sq_sub_avg_le_realL2DistanceSq {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → ℝ) :
    (Probability.avg f - Probability.avg g) ^ 2 ≤ realL2DistanceSq f g := by
  rw [← Probability.avg_sub]
  unfold realL2DistanceSq
  exact Probability.sq_avg_le_avg_sq_finite (fun a ↦ f a - g a)

/-- Two real numbers of magnitude at least `1/2` whose squared difference is
less than one have the same rounded sign. -/
theorem roundSign_eq_of_half_le_abs_of_sq_sub_lt_one
    (a b : ℝ) (ha : (1 : ℝ) / 2 ≤ |a|) (hb : (1 : ℝ) / 2 ≤ |b|)
    (hclose : (a - b) ^ 2 < 1) :
    roundSign a = roundSign b := by
  by_cases haNonneg : 0 ≤ a
  · have haHalf : (1 : ℝ) / 2 ≤ a := by
      simpa [abs_of_nonneg haNonneg] using ha
    by_cases hbNonneg : 0 ≤ b
    · simp [roundSign, haNonneg, hbNonneg]
    · have hbNeg : b < 0 := lt_of_not_ge hbNonneg
      have hbHalf : b ≤ -(1 : ℝ) / 2 := by
        rw [abs_of_neg hbNeg] at hb
        linarith
      have hdiff : 1 ≤ a - b := by
        linarith
      have hproduct := mul_nonneg (sub_nonneg.mpr hdiff) (by linarith : 0 ≤ a - b + 1)
      nlinarith
  · have haNeg : a < 0 := lt_of_not_ge haNonneg
    have haHalf : a ≤ -(1 : ℝ) / 2 := by
      rw [abs_of_neg haNeg] at ha
      linarith
    by_cases hbNonneg : 0 ≤ b
    · have hbHalf : (1 : ℝ) / 2 ≤ b := by
        simpa [abs_of_nonneg hbNonneg] using hb
      have hdiff : 1 ≤ b - a := by
        linarith
      have hproduct := mul_nonneg (sub_nonneg.mpr hdiff) (by linarith : 0 ≤ b - a + 1)
      nlinarith
    · simp [roundSign, haNonneg, hbNonneg]

namespace Cross

/-- The mean, over column vectors `z`, of the conditional row average of a cross along a nonzero
row direction `x`. -/
def conditionalProfileMean {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) : ℝ :=
  Probability.avg (fun z : Fin q → F2 ↦
    conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z)

/-- The sign label of a cross at row direction `x`: the rounded sign of
`conditionalProfileMean`. -/
def conditionalOffsetLabel {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) : Sign :=
  roundSign (G.conditionalProfileMean x)

/-- The mean of an affine-Walsh profile in a nonzero direction is its constant
coefficient. -/
theorem conditionalProfileMean_eq_of_affineWalsh {p q : ℕ}
    (G : Cross p q) (x : NonzeroVector p) (v : NonzeroVector q)
    (a beta : ℝ)
    (hprofile : ∀ z : Fin q → F2,
      conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z =
        a + beta * f2Sign (dotProduct v.1 z)) :
    G.conditionalProfileMean x = a := by
  unfold conditionalProfileMean
  calc
    Probability.avg (fun z : Fin q → F2 ↦
        conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z) =
        Probability.avg (fun z : Fin q → F2 ↦
          a + beta * f2Sign (dotProduct v.1 z)) := by
      apply congrArg Probability.avg
      funext z
      rw [hprofile z]
    _ = a := by
      rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
      rw [avg_f2Sign_dotProduct_eq_zero v.1 v.2]
      ring

/-- On the constant-like branch `conditionalOffsetBranch G x eta`, the conditional profile mean
has magnitude at least `1/2`. -/
theorem half_le_abs_conditionalProfileMean_of_offsetBranch
    {p q : ℕ} (G : Cross p q) (x : NonzeroVector p) (eta : ℝ)
    (hbranch : conditionalOffsetBranch G x eta) :
    (1 : ℝ) / 2 ≤ |G.conditionalProfileMean x| := by
  rcases hbranch with ⟨a, hprofile, ha⟩ |
    ⟨v, a, beta, _hdirection, hprofile, ha, _hbeta⟩
  · have hmean : G.conditionalProfileMean x = a := by
      unfold conditionalProfileMean
      calc
        Probability.avg (fun z : Fin q → F2 ↦
            conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)) z) =
            Probability.avg (fun _ : Fin q → F2 ↦ a) := by
          apply congrArg Probability.avg
          funext z
          rw [hprofile z]
        _ = a := Probability.avg_const a
    rw [hmean]
    exact ha
  · rw [conditionalProfileMean_eq_of_affineWalsh G x v a beta hprofile]
    exact ha

/-- Two crosses on the constant-like branch at `x` whose conditional profiles have squared `L²`
distance less than one have the same label `conditionalOffsetLabel`. -/
theorem conditionalOffsetLabel_eq_of_offsetBranches_of_distance_lt_one
    {p q : ℕ} (G H : Cross p q) (x : NonzeroVector p) (eta : ℝ)
    (hG : conditionalOffsetBranch G x eta)
    (hH : conditionalOffsetBranch H x eta)
    (hclose : realL2DistanceSq
        (conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)))
        (conditionalRowAverage x.1 (fun T ↦ ((H T : Sign) : ℝ))) < 1) :
    G.conditionalOffsetLabel x = H.conditionalOffsetLabel x := by
  have hmeanDistance := sq_sub_avg_le_realL2DistanceSq
    (conditionalRowAverage x.1 (fun T ↦ ((G T : Sign) : ℝ)))
    (conditionalRowAverage x.1 (fun T ↦ ((H T : Sign) : ℝ)))
  have hmeanClose :
      (G.conditionalProfileMean x - H.conditionalProfileMean x) ^ 2 < 1 := by
    unfold conditionalProfileMean
    exact lt_of_le_of_lt hmeanDistance hclose
  exact roundSign_eq_of_half_le_abs_of_sq_sub_lt_one
    (G.conditionalProfileMean x) (H.conditionalProfileMean x)
    (half_le_abs_conditionalProfileMean_of_offsetBranch G x eta hG)
    (half_le_abs_conditionalProfileMean_of_offsetBranch H x eta hH)
    hmeanClose

/-- If `8 · overlap disagreement + (8/3) · conditional residual < 2/9`, there are a Fano point `x`
and two distinct planes through `x` that are either both on the offset branch at scale `1/4` with
equal offset labels, or both on the column branch at scale `1/4` with a common column direction
`v`. -/
theorem exists_distinct_pair_with_equal_offsetLabels_or_commonColumn
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (hbudget :
      8 * fanoLocalCrossAverageOverlapDisagreement localCross +
          (8 : ℝ) / 3 * fanoAverageConditionalResidual localCross <
        (2 : ℝ) / 9) :
    (∃ x : NonzeroVector 3, ∃ n m : FanoPlanesThroughPoint x,
      n ≠ m ∧
        conditionalOffsetBranch (localCross n.1) x (1 / 4) ∧
        conditionalOffsetBranch (localCross m.1) x (1 / 4) ∧
        (localCross n.1).conditionalOffsetLabel x =
          (localCross m.1).conditionalOffsetLabel x) ∨
      ∃ x : NonzeroVector 3, ∃ n m : FanoPlanesThroughPoint x,
        ∃ v : NonzeroVector q,
          n ≠ m ∧
            conditionalColumnBranch (localCross n.1) x (1 / 4) v ∧
            conditionalColumnBranch (localCross m.1) x (1 / 4) v := by
  obtain ⟨x, n, m, hnm, hnGood, hmGood, hclose⟩ :=
    exists_close_distinct_quarterResidual_goodLocalCrossPair localCross hbudget
  have hnData : (localCross n.1).rowDirection? ≠ some x ∧
      (localCross n.1).conditionalResidual x < (1 : ℝ) / 4 := by
    simpa [fanoGoodPlanesAtPoint] using hnGood
  have hmData : (localCross m.1).rowDirection? ≠ some x ∧
      (localCross m.1).conditionalResidual x < (1 : ℝ) / 4 := by
    simpa [fanoGoodPlanesAtPoint] using hmGood
  have hbranches := matching_actualCross_branches_of_distance_lt
    (localCross n.1) (localCross m.1) x (1 / 4)
    (by norm_num) (by norm_num) hnData.1 hmData.1 hnData.2 hmData.2 (by
      change realL2DistanceSq
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) <
        2 * ((1 : ℝ) / 2 - (1 : ℝ) / 4) ^ 2
      norm_num
      exact hclose)
  rcases hbranches with ⟨hnOffset, hmOffset⟩ | ⟨v, hnColumn, hmColumn⟩
  · left
    refine ⟨x, n, m, hnm, hnOffset, hmOffset, ?_⟩
    apply conditionalOffsetLabel_eq_of_offsetBranches_of_distance_lt_one
      (localCross n.1) (localCross m.1) x (1 / 4) hnOffset hmOffset
    exact lt_trans hclose (by norm_num)
  · right
    exact ⟨x, n, m, v, hnm, hnColumn, hmColumn⟩

/-- The offset label of the local cross on plane `n` at one of its Fano points.  It is defined
for every incidence; `conditionalOffsetBranch` records where it has the gap used for
propagation. -/
def fanoPlaneOffsetLabel {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (n : NonzeroVector 3) (_x : FanoPlanePoint n) : Sign :=
  (localCross n).conditionalOffsetLabel _x.1

/-- The fraction of Fano incidences `(x, n)` (averaged over points `x` and planes `n` through
`x`) at which the local cross on `n` is not on the constant-like branch at scale `eta`. -/
def fanoOffsetBranchFailureRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ) : ℝ := by
  classical
  exact Probability.avg (fun x : NonzeroVector 3 ↦
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      if conditionalOffsetBranch (localCross n.1) x eta then 0 else 1))

/-- At a Fano point `x`, the indicator that two planes through `x` have different offset labels
is at most the squared distance of their conditional overlap profiles plus the indicators that
either incidence lies outside the offset branch. -/
theorem offsetLabel_disagreement_le_profileDistance_add_branchFailures
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) (eta : ℝ) :
    (if (localCross n.1).conditionalOffsetLabel x =
        (localCross m.1).conditionalOffsetLabel x then 0 else 1) ≤
      realL2DistanceSq
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) +
        (if conditionalOffsetBranch (localCross n.1) x eta then 0 else 1) +
        (if conditionalOffsetBranch (localCross m.1) x eta then 0 else 1) := by
  classical
  have hdistanceNonneg : 0 ≤ realL2DistanceSq
      (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
      (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) := by
    unfold realL2DistanceSq
    apply Probability.avg_nonneg
    intro z
    positivity
  by_cases hnBranch : conditionalOffsetBranch (localCross n.1) x eta
  · by_cases hmBranch : conditionalOffsetBranch (localCross m.1) x eta
    · by_cases hlabel : (localCross n.1).conditionalOffsetLabel x =
          (localCross m.1).conditionalOffsetLabel x
      · simp [hnBranch, hmBranch, hlabel, hdistanceNonneg]
      · have hnotClose : ¬realL2DistanceSq
            (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
            (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) < 1 := by
          intro hclose
          apply hlabel
          exact conditionalOffsetLabel_eq_of_offsetBranches_of_distance_lt_one
            (localCross n.1) (localCross m.1) x eta hnBranch hmBranch hclose
        have hone := le_of_not_gt hnotClose
        simp [hnBranch, hmBranch, hlabel]
        exact hone
    · by_cases hlabel : (localCross n.1).conditionalOffsetLabel x =
          (localCross m.1).conditionalOffsetLabel x
      · simp [hnBranch, hmBranch, hlabel]
        linarith
      · simp [hnBranch, hmBranch, hlabel]
        linarith
  · by_cases hmBranch : conditionalOffsetBranch (localCross m.1) x eta
    · by_cases hlabel : (localCross n.1).conditionalOffsetLabel x =
          (localCross m.1).conditionalOffsetLabel x
      · simp [hnBranch, hmBranch, hlabel]
        linarith
      · simp [hnBranch, hmBranch, hlabel]
        linarith
    · by_cases hlabel : (localCross n.1).conditionalOffsetLabel x =
          (localCross m.1).conditionalOffsetLabel x
      · simp [hnBranch, hmBranch, hlabel]
        linarith
      · simp [hnBranch, hmBranch, hlabel]
        linarith

/-- Average pairwise disagreement of the plane offset labels `fanoPlaneOffsetLabel` is at
most the conditional-profile disagreement plus twice the non-offset incidence
rate. -/
theorem fanoOffsetLabelPairwiseDisagreement_le {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ) :
    fanoAveragePairwiseDisagreement (fanoPlaneOffsetLabel localCross) ≤
      fanoLocalCrossAverageOverlapDisagreement localCross +
        2 * fanoOffsetBranchFailureRate localCross eta := by
  classical
  unfold fanoAveragePairwiseDisagreement fanoPointPairwiseDisagreement
    fanoPlaneDisagreementRow fanoLocalLabelAtPoint fanoPlaneOffsetLabel
    fanoLocalCrossAverageOverlapDisagreement fanoAverageConditionalOverlapDisagreement
    fanoOffsetBranchFailureRate fanoPointConditionalOverlapDisagreement
    fanoConditionalOverlapDisagreementRow
  calc
    Probability.avg (fun x : NonzeroVector 3 ↦
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            if (localCross n.1).conditionalOffsetLabel x =
                (localCross m.1).conditionalOffsetLabel x then 0 else 1))) ≤
        Probability.avg (fun x : NonzeroVector 3 ↦
          Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            Probability.avg (fun m : FanoPlanesThroughPoint x ↦
              realL2DistanceSq
                  (fanoConditionalOverlapProfile
                    (fun plane T ↦ localCross plane T) x n)
                  (fanoConditionalOverlapProfile
                    (fun plane T ↦ localCross plane T) x m) +
                (if conditionalOffsetBranch (localCross n.1) x eta then 0 else 1) +
                (if conditionalOffsetBranch (localCross m.1) x eta then 0 else 1)))) := by
      apply Probability.avg_le_avg
      intro x
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro m
      exact offsetLabel_disagreement_le_profileDistance_add_branchFailures
        localCross x n m eta
    _ = _ := by
      simp_rw [Probability.avg_add, Probability.avg_const]
      ring

/-- The Fano medoid decoder applied to the offset labels has plane-point decoding error at most
the average overlap disagreement plus twice the offset-branch failure rate. -/
theorem fanoOffsetLabelDecodingError_le {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ) :
    fanoPlanePointDecodingError (fanoPlaneOffsetLabel localCross) ≤
      fanoLocalCrossAverageOverlapDisagreement localCross +
        2 * fanoOffsetBranchFailureRate localCross eta := by
  exact le_trans
    (fanoPlanePointDecodingError_le_pairwise (fanoPlaneOffsetLabel localCross))
    (fanoOffsetLabelPairwiseDisagreement_le localCross eta)

end Cross

end
end Grassmann.BilinearForms
