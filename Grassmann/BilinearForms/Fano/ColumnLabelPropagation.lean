import Grassmann.BilinearForms.Fano.OffsetLabelPropagation

/-!
# Propagation of column directions on Fano overlaps

Label each incidence (plane `n`, point `x ∈ n`) of the Fano plane by the column direction
`(localCross n).columnDirection?` of the local cross. At a point `x`, the conditional profile of
`localCross n` is its average over the fibre `xᵀ T = z`, as a function of `z`. Where two incident
planes are both in the column branch (profile `a + β χ_v(z)` with `|β| ≥ 1/2`, `|a| ≤ η`), different
direction labels force squared profile distance at least `1/2`. Hence the direction labels decode
to one label per point (`fanoDecodedPointLabel`) with error at most twice the average overlap
disagreement plus twice the rate of incidences outside the column branch
(`Cross.fanoColumnLabelDecodingError_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section



attribute [local instance] Classical.propDecidable

namespace Cross

/-- The cross `G` is in the column branch `conditionalColumnBranch G x eta v` at the point `x` for
some nonzero column direction `v`. -/
def conditionalColumnActive {p q : ℕ} (G : Cross p q)
    (x : NonzeroVector p) (eta : ℝ) : Prop :=
  ∃ v : NonzeroVector q, conditionalColumnBranch G x eta v

/-- The label of an incidence `(n, x)`: the column direction of `localCross n`, independent of `x`.
It is meaningful where `conditionalColumnActive` holds. -/
def fanoPlaneColumnDirectionLabel {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q)
    (n : NonzeroVector 3) (_x : FanoPlanePoint n) : Option (NonzeroVector q) :=
  (localCross n).columnDirection?

/-- The fraction of incidences (a point `x`, then a plane through `x`) at which the local cross is
not `conditionalColumnActive`. -/
def fanoColumnBranchFailureRate {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ) : ℝ := by
  classical
  exact Probability.avg (fun x : NonzeroVector 3 ↦
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      if conditionalColumnActive (localCross n.1) x eta then 0 else 1))

/-- If two planes through `x` are both column-active at `x` and their local crosses have different
column directions, their conditional profiles at `x` have squared `L²` distance at least `1/2`. -/
theorem half_le_profileDistance_of_columnActive_of_directionLabel_ne
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) (eta : ℝ)
    (hnActive : conditionalColumnActive (localCross n.1) x eta)
    (hmActive : conditionalColumnActive (localCross m.1) x eta)
    (hlabel : (localCross n.1).columnDirection? ≠
      (localCross m.1).columnDirection?) :
    (1 : ℝ) / 2 ≤ realL2DistanceSq
      (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
      (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) := by
  rcases hnActive with ⟨v, a, beta, hdirectionN, hprofileN, hbeta, _ha⟩
  rcases hmActive with ⟨w, c, delta, hdirectionM, hprofileM, hdelta, _hc⟩
  by_contra hsmall
  have hclose : realL2DistanceSq
      (fun z : Fin q → F2 ↦ a + beta * f2Sign (dotProduct v.1 z))
      (fun z : Fin q → F2 ↦ c + delta * f2Sign (dotProduct w.1 z)) <
        2 * ((1 : ℝ) / 2) ^ 2 := by
    rw [show (fun z : Fin q → F2 ↦
        a + beta * f2Sign (dotProduct v.1 z)) =
        fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n by
      funext z
      unfold fanoConditionalOverlapProfile
      exact (hprofileN z).symm]
    rw [show (fun z : Fin q → F2 ↦
        c + delta * f2Sign (dotProduct w.1 z)) =
        fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m by
      funext z
      unfold fanoConditionalOverlapProfile
      exact (hprofileM z).symm]
    norm_num
    exact lt_of_not_ge hsmall
  have hvw := affineWalsh_direction_eq_of_gap
    v w a beta c delta ((1 : ℝ) / 2) (by norm_num) hbeta hdelta hclose
  subst w
  apply hlabel
  exact hdirectionN.trans hdirectionM.symm

/-- For two planes through `x`, the indicator that their column directions differ is at most twice
the squared distance of their conditional profiles plus the indicators that either is not
column-active at `x`. -/
theorem columnLabel_disagreement_le_two_profileDistance_add_branchFailures
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) (eta : ℝ) :
    (if (localCross n.1).columnDirection? = (localCross m.1).columnDirection?
      then 0 else 1) ≤
      2 * realL2DistanceSq
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
          (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) +
        (if conditionalColumnActive (localCross n.1) x eta then 0 else 1) +
        (if conditionalColumnActive (localCross m.1) x eta then 0 else 1) := by
  classical
  have hdistanceNonneg : 0 ≤ realL2DistanceSq
      (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x n)
      (fanoConditionalOverlapProfile (fun plane T ↦ localCross plane T) x m) := by
    unfold realL2DistanceSq
    apply Probability.avg_nonneg
    intro z
    positivity
  by_cases hnActive : conditionalColumnActive (localCross n.1) x eta
  · by_cases hmActive : conditionalColumnActive (localCross m.1) x eta
    · by_cases hlabel : (localCross n.1).columnDirection? =
          (localCross m.1).columnDirection?
      · simp [hnActive, hmActive, hlabel, hdistanceNonneg]
      · have hhalf := half_le_profileDistance_of_columnActive_of_directionLabel_ne
          localCross x n m eta hnActive hmActive hlabel
        simp [hnActive, hmActive, hlabel]
        linarith
    · by_cases hlabel : (localCross n.1).columnDirection? =
          (localCross m.1).columnDirection?
      · simp [hnActive, hmActive, hlabel]
        linarith
      · simp [hnActive, hmActive, hlabel]
        linarith
  · by_cases hmActive : conditionalColumnActive (localCross m.1) x eta
    · by_cases hlabel : (localCross n.1).columnDirection? =
          (localCross m.1).columnDirection?
      · simp [hnActive, hmActive, hlabel]
        linarith
      · simp [hnActive, hmActive, hlabel]
        linarith
    · by_cases hlabel : (localCross n.1).columnDirection? =
          (localCross m.1).columnDirection?
      · simp [hnActive, hmActive, hlabel]
        linarith
      · simp [hnActive, hmActive, hlabel]
        linarith

/-- The average pairwise disagreement of the column-direction labels is at most twice the average
overlap disagreement `fanoLocalCrossAverageOverlapDisagreement` plus twice the column-branch failure
rate. -/
theorem fanoColumnLabelPairwiseDisagreement_le {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ) :
    fanoAveragePairwiseDisagreement (fanoPlaneColumnDirectionLabel localCross) ≤
      2 * fanoLocalCrossAverageOverlapDisagreement localCross +
        2 * fanoColumnBranchFailureRate localCross eta := by
  classical
  unfold fanoAveragePairwiseDisagreement fanoPointPairwiseDisagreement
    fanoPlaneDisagreementRow fanoLocalLabelAtPoint fanoPlaneColumnDirectionLabel
    fanoLocalCrossAverageOverlapDisagreement fanoAverageConditionalOverlapDisagreement
    fanoColumnBranchFailureRate fanoPointConditionalOverlapDisagreement
    fanoConditionalOverlapDisagreementRow
  calc
    Probability.avg (fun x : NonzeroVector 3 ↦
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            if (localCross n.1).columnDirection? =
                (localCross m.1).columnDirection? then 0 else 1))) ≤
        Probability.avg (fun x : NonzeroVector 3 ↦
          Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            Probability.avg (fun m : FanoPlanesThroughPoint x ↦
              2 * realL2DistanceSq
                  (fanoConditionalOverlapProfile
                    (fun plane T ↦ localCross plane T) x n)
                  (fanoConditionalOverlapProfile
                    (fun plane T ↦ localCross plane T) x m) +
                (if conditionalColumnActive (localCross n.1) x eta then 0 else 1) +
                (if conditionalColumnActive (localCross m.1) x eta then 0 else 1)))) := by
      apply Probability.avg_le_avg
      intro x
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro m
      exact columnLabel_disagreement_le_two_profileDistance_add_branchFailures
        localCross x n m eta
    _ = _ := by
      simp_rw [Probability.avg_add, Probability.avg_const, Probability.avg_mul_left]
      ring

/-- The decoding error of the column-direction labels is at most twice the average overlap
disagreement plus twice the column-branch failure rate. -/
theorem fanoColumnLabelDecodingError_le {q : ℕ}
    (localCross : NonzeroVector 3 → Cross 3 q) (eta : ℝ) :
    fanoPlanePointDecodingError (fanoPlaneColumnDirectionLabel localCross) ≤
      2 * fanoLocalCrossAverageOverlapDisagreement localCross +
        2 * fanoColumnBranchFailureRate localCross eta := by
  exact le_trans
    (fanoPlanePointDecodingError_le_pairwise
      (fanoPlaneColumnDirectionLabel localCross))
    (fanoColumnLabelPairwiseDisagreement_le localCross eta)

end Cross

end
end Grassmann.BilinearForms
