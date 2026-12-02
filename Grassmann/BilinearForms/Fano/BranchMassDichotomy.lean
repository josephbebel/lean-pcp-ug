import Grassmann.BilinearForms.Fano.ColumnLabelPropagation

/-!
# Global mass dichotomy between Fano profile branches

At an incidence that is not row-aligned and whose conditional residual is below the threshold
`eta ≤ 1 / 2`, the conditional profile of the local cross is in the constant-like offset branch
(`conditionalOffsetBranch`) or in a column branch (`conditionalColumnActive`). Averaging this
pointwise classification shows that one of the two branches has incidence rate at least half the
good-incidence rate; at `eta = 1 / 4` this rate is at least `1 / 3` minus twice the average
conditional residual
(`one_third_sub_two_mul_residual_le_quarter_offset_or_columnBranchRate`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- The average over planes `n` and points `x` of `n` of the indicator that the local cross of `n`
is in the constant-like offset branch at `x`. -/
def fanoOffsetBranchIncidenceRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ) : ℝ := by
  classical
  exact Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if conditionalOffsetBranch (localCross n) x.1 eta then 1 else 0))

/-- The average over planes `n` and points `x` of `n` of the indicator that the local cross of `n`
is in a column branch at `x`. -/
def fanoColumnBranchIncidenceRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ) : ℝ := by
  classical
  exact Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if conditionalColumnActive (localCross n) x.1 eta then 1 else 0))

/-- For `eta ≤ 1 / 2`, the rate of non-row-aligned incidences with conditional residual below
`eta` is at most the sum of the offset-branch and column-branch rates. -/
theorem fanoGoodIncidenceRate_le_branchRates {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ)
    (hetaHalf : eta ≤ (1 : ℝ) / 2) :
    fanoGoodNonRowAlignedIncidenceRate localCross eta ≤
      fanoOffsetBranchIncidenceRate localCross eta +
        fanoColumnBranchIncidenceRate localCross eta := by
  unfold fanoGoodNonRowAlignedIncidenceRate fanoOffsetBranchIncidenceRate
    fanoColumnBranchIncidenceRate
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          if (localCross n).rowDirection? ≠ some x.1 ∧
              (localCross n).conditionalResidual x.1 < eta then 1 else 0)) ≤
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            (if conditionalOffsetBranch (localCross n) x.1 eta then 1 else 0) +
              (if conditionalColumnActive (localCross n) x.1 eta then 1 else 0))) := by
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro x
      by_cases hgood : (localCross n).rowDirection? ≠ some x.1 ∧
          (localCross n).conditionalResidual x.1 < eta
      · rcases conditionalOffsetBranch_or_exists_conditionalColumnBranch
          (localCross n) x.1 eta hetaHalf hgood.1 hgood.2 with
          hoffset | ⟨v, hcolumn⟩
        · by_cases hactive : conditionalColumnActive (localCross n) x.1 eta
          · simp [hgood, hoffset, hactive]
          · simp [hgood, hoffset, hactive]
        · have hactive : conditionalColumnActive (localCross n) x.1 eta :=
            ⟨v, hcolumn⟩
          by_cases hoffset : conditionalOffsetBranch (localCross n) x.1 eta
          · simp [hgood, hactive, hoffset]
          · simp [hgood, hactive, hoffset]
      · by_cases hoffset : conditionalOffsetBranch (localCross n) x.1 eta
        · by_cases hactive : conditionalColumnActive (localCross n) x.1 eta
          · simp [hgood, hoffset, hactive]
          · simp [hgood, hoffset, hactive]
        · by_cases hactive : conditionalColumnActive (localCross n) x.1 eta
          · simp [hgood, hoffset, hactive]
          · simp [hgood, hoffset, hactive]
    _ = Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            if conditionalOffsetBranch (localCross n) x.1 eta then 1 else 0)) +
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun x : FanoPlanePoint n ↦
            if conditionalColumnActive (localCross n) x.1 eta then 1 else 0)) := by
      simp only [Probability.avg_add]

/-- For `eta ≤ 1 / 2`, the offset-branch rate or the column-branch rate is at least half the
good-incidence rate. -/
theorem half_goodIncidenceRate_le_offset_or_columnBranchRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ)
    (hetaHalf : eta ≤ (1 : ℝ) / 2) :
    fanoGoodNonRowAlignedIncidenceRate localCross eta / 2 ≤
        fanoOffsetBranchIncidenceRate localCross eta ∨
      fanoGoodNonRowAlignedIncidenceRate localCross eta / 2 ≤
        fanoColumnBranchIncidenceRate localCross eta := by
  have htotal := fanoGoodIncidenceRate_le_branchRates
    localCross eta hetaHalf
  by_contra hsmall
  rw [not_or] at hsmall
  have hoffset := lt_of_not_ge hsmall.1
  have hcolumn := lt_of_not_ge hsmall.2
  linarith

/-- For `0 < eta ≤ 1 / 2`, the offset-branch rate or the column-branch rate is at least
`1 / 3 - r / (2 * eta)`, where `r` is the average conditional residual. This combines
`half_goodIncidenceRate_le_offset_or_columnBranchRate` with the lower bound `2 / 3 - r / eta`
on the good-incidence rate. -/
theorem one_third_sub_residual_cost_le_offset_or_columnBranchRate
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (eta : ℝ) (heta : 0 < eta) (hetaHalf : eta ≤ (1 : ℝ) / 2) :
    (1 : ℝ) / 3 - fanoAverageConditionalResidual localCross / (2 * eta) ≤
        fanoOffsetBranchIncidenceRate localCross eta ∨
      (1 : ℝ) / 3 - fanoAverageConditionalResidual localCross / (2 * eta) ≤
        fanoColumnBranchIncidenceRate localCross eta := by
  have hgood := two_thirds_sub_residual_le_fanoGoodNonRowAlignedIncidenceRate
    localCross eta heta
  have hhalf := mul_le_mul_of_nonneg_right hgood
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hetaNe : eta ≠ 0 := ne_of_gt heta
  have hleft :
      ((2 : ℝ) / 3 - fanoAverageConditionalResidual localCross / eta) *
          (1 / 2) =
        (1 : ℝ) / 3 -
          fanoAverageConditionalResidual localCross / (2 * eta) := by
    field_simp [hetaNe]
  have hright :
      fanoGoodNonRowAlignedIncidenceRate localCross eta * (1 / 2) =
        fanoGoodNonRowAlignedIncidenceRate localCross eta / 2 := by
    ring
  rw [hleft, hright] at hhalf
  rcases half_goodIncidenceRate_le_offset_or_columnBranchRate
      localCross eta hetaHalf with hoffset | hcolumn
  · left
    exact le_trans hhalf hoffset
  · right
    exact le_trans hhalf hcolumn

/-- At threshold `1 / 4`, the offset-branch rate or the column-branch rate is at least `1 / 3`
minus twice the average conditional residual. -/
theorem one_third_sub_two_mul_residual_le_quarter_offset_or_columnBranchRate
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q) :
    (1 : ℝ) / 3 - 2 * fanoAverageConditionalResidual localCross ≤
        fanoOffsetBranchIncidenceRate localCross (1 / 4) ∨
      (1 : ℝ) / 3 - 2 * fanoAverageConditionalResidual localCross ≤
        fanoColumnBranchIncidenceRate localCross (1 / 4) := by
  have h := one_third_sub_residual_cost_le_offset_or_columnBranchRate
    localCross (1 / 4) (by norm_num) (by norm_num)
  have hcost :
      fanoAverageConditionalResidual localCross / (2 * ((1 : ℝ) / 4)) =
        2 * fanoAverageConditionalResidual localCross := by
    ring
  rw [hcost] at h
  exact h

end Cross

end
end Grassmann.BilinearForms
