import Grassmann.BilinearForms.Fano.Affine.ParitySeparation

/-!
# Quantitative agreement of the jointly selected affine Fano crosses

The joint selection of `Grassmann.BilinearForms.Fano.Affine.JointSelection` fixes one
`Cross 2 q` on every Fano plane while keeping its affine-slice error small. This file shows that
the overlap sketches of these crosses have small pairwise disagreement, and by Markov's
inequality bounds the density of pairs of planes through a common point whose overlap sketches
are at distance at least `1/2`, the separation scale of distinct nonconstant parity directions.
A pair with an inactive, nonconstant column-direction conflict is such a far pair, so the
conflict rate plus four times the slice error is at most `3600 · (42 · highRankTail g)^{1/4}`
(`exists_fanoAffineLocalCrosses_jointDirectionConflictRate_add_sliceError_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The overlap sketches of the jointly selected plane crosses, indexed by plane and point. -/
def fanoAffineJointSelectedOverlapFamily {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) : FanoRowSketch q :=
  fanoAffineJointSelectedPlaneOverlapSketch g localCross n x

/-- Pairwise disagreement of the jointly selected overlap sketches is at most
twice their average distance from the jointly selected point sketches. -/
theorem fanoAffineJointSelectedOverlapPairwiseDisagreement_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAveragePairwiseSketchDisagreement
        (fanoAffineJointSelectedOverlapFamily g localCross) ≤
      2 * fanoAffineJointSelectedOverlapError g localCross := by
  unfold fanoAveragePairwiseSketchDisagreement
  calc
    Probability.avg (fun x : NonzeroVector 3 ↦
        fanoPointPairwiseSketchDisagreement
          (fanoAffineJointSelectedOverlapFamily g localCross) x) ≤
        Probability.avg (fun x : NonzeroVector 3 ↦
          2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            hammingDistance
              (fanoLocalLabelAtPoint
                (fanoAffineJointSelectedOverlapFamily g localCross) x n)
              (fanoAffineJointPointSketch g localCross x))) := by
      apply Probability.avg_le_avg
      intro x
      exact fanoPoint_pairwiseSketchDisagreement_le_anchor
        (fanoAffineJointSelectedOverlapFamily g localCross) x
        (fanoAffineJointPointSketch g localCross x)
    _ = 2 * Probability.avg (fun x : NonzeroVector 3 ↦
          Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            hammingDistance
              (fanoLocalLabelAtPoint
                (fanoAffineJointSelectedOverlapFamily g localCross) x n)
              (fanoAffineJointPointSketch g localCross x))) := by
      rw [Probability.avg_mul_left]
    _ = 2 * fanoAffineJointSelectedOverlapError g localCross := by
      unfold fanoAffineJointSelectedOverlapError
        fanoAffineJointSelectedOverlapFamily fanoLocalLabelAtPoint
      rw [avg_avg_fanoIncidence_comm]

/-- Density, over Fano points `x` and ordered pairs of planes through `x`, of the pairs whose
selected overlap sketches are at Hamming distance at least `1/2`. -/
def fanoAffineJointFarOverlapPairRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun x : NonzeroVector 3 ↦
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      Probability.avg (fun m : FanoPlanesThroughPoint x ↦
        if (1 : ℝ) / 2 ≤ hammingDistance
            (fanoLocalLabelAtPoint
              (fanoAffineJointSelectedOverlapFamily g localCross) x n)
            (fanoLocalLabelAtPoint
              (fanoAffineJointSelectedOverlapFamily g localCross) x m)
        then 1 else 0)))

/-- Markov's inequality at threshold `1/2`: the far-pair density is at most twice the average
pairwise Hamming disagreement. -/
theorem fanoAffineJointFarOverlapPairRate_le_pairwise {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointFarOverlapPairRate g localCross ≤
      2 * fanoAveragePairwiseSketchDisagreement
        (fanoAffineJointSelectedOverlapFamily g localCross) := by
  unfold fanoAffineJointFarOverlapPairRate
    fanoAveragePairwiseSketchDisagreement
    fanoPointPairwiseSketchDisagreement fanoSketchDisagreementRow
  calc
    Probability.avg (fun x : NonzeroVector 3 ↦
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            if (1 : ℝ) / 2 ≤ hammingDistance
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x n)
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x m)
            then 1 else 0))) ≤
        Probability.avg (fun x : NonzeroVector 3 ↦
          Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            2 * Probability.avg (fun m : FanoPlanesThroughPoint x ↦
              hammingDistance
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x n)
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x m)))) := by
      apply Probability.avg_le_avg
      intro x
      apply Probability.avg_le_avg
      intro n
      calc
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            if (1 : ℝ) / 2 ≤ hammingDistance
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x n)
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x m)
            then 1 else 0) ≤
            Probability.avg (fun m : FanoPlanesThroughPoint x ↦
              hammingDistance
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x n)
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x m)) /
                ((1 : ℝ) / 2) := by
          exact Probability.avg_indicator_ge_le_div_avg _
            (fun m ↦ hammingDistance_nonneg
              (fanoLocalLabelAtPoint
                (fanoAffineJointSelectedOverlapFamily g localCross) x n)
              (fanoLocalLabelAtPoint
                (fanoAffineJointSelectedOverlapFamily g localCross) x m))
            ((1 : ℝ) / 2) (by norm_num)
        _ = 2 * Probability.avg (fun m : FanoPlanesThroughPoint x ↦
              hammingDistance
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x n)
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x m)) := by
          ring
    _ = 2 * Probability.avg (fun x : NonzeroVector 3 ↦
          Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            Probability.avg (fun m : FanoPlanesThroughPoint x ↦
              hammingDistance
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x n)
                (fanoLocalLabelAtPoint
                  (fanoAffineJointSelectedOverlapFamily g localCross) x m)))) := by
      simp_rw [Probability.avg_mul_left]

/-- The far-pair density is at most four times the joint selected overlap error (triangle
inequality, then Markov). -/
theorem fanoAffineJointFarOverlapPairRate_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointFarOverlapPairRate g localCross ≤
      4 * fanoAffineJointSelectedOverlapError g localCross := by
  calc
    fanoAffineJointFarOverlapPairRate g localCross ≤
        2 * fanoAveragePairwiseSketchDisagreement
          (fanoAffineJointSelectedOverlapFamily g localCross) :=
      fanoAffineJointFarOverlapPairRate_le_pairwise g localCross
    _ ≤ 2 * (2 * fanoAffineJointSelectedOverlapError g localCross) := by
      exact mul_le_mul_of_nonneg_left
        (fanoAffineJointSelectedOverlapPairwiseDisagreement_le g localCross)
        (by norm_num)
    _ = 4 * fanoAffineJointSelectedOverlapError g localCross := by
      ring

/-- The affine-slice error of the jointly selected crosses is nonnegative. -/
theorem fanoAffineJointSelectedSliceError_nonneg {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    0 ≤ fanoAffineJointSelectedSliceError g localCross := by
  unfold fanoAffineJointSelectedSliceError
  apply Probability.avg_nonneg
  intro n
  unfold fanoAffineSliceErrorAtAmbient
  exact hammingDistance_nonneg _ _

/-- The far-pair density plus four times the slice error is at most four times the joint overlap
error plus slice error. -/
theorem fanoAffineJointFarOverlapPairRate_add_sliceError_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointFarOverlapPairRate g localCross +
        4 * fanoAffineJointSelectedSliceError g localCross ≤
      4 * (fanoAffineJointSelectedOverlapError g localCross +
        fanoAffineJointSelectedSliceError g localCross) := by
  have hfar := fanoAffineJointFarOverlapPairRate_le g localCross
  linarith

/-- There is a family of affine-local crosses for which the far-pair density plus four times the
slice error of the jointly selected crosses is at most `3600 · (42 · highRankTail g)^{1/4}`. -/
theorem exists_fanoAffineLocalCrosses_jointFarOverlapPairRate_add_sliceError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointFarOverlapPairRate g localCross +
          4 * fanoAffineJointSelectedSliceError g localCross ≤
        3600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hjoint⟩ :=
    exists_fanoAffineLocalCrosses_jointOverlap_add_sliceError_le g
  refine ⟨localCross, ?_⟩
  calc
    fanoAffineJointFarOverlapPairRate g localCross +
        4 * fanoAffineJointSelectedSliceError g localCross ≤
        4 * (fanoAffineJointSelectedOverlapError g localCross +
          fanoAffineJointSelectedSliceError g localCross) :=
      fanoAffineJointFarOverlapPairRate_add_sliceError_le g localCross
    _ ≤ 4 * (900 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ))))) := by
      exact mul_le_mul_of_nonneg_left hjoint (by norm_num)
    _ = 3600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
      ring

/-- There is a family of affine-local crosses whose far-pair density is at most
`3600 · (42 · highRankTail g)^{1/4}`. -/
theorem exists_fanoAffineLocalCrosses_jointFarOverlapPairRate_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointFarOverlapPairRate g localCross ≤
        3600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hcombined⟩ :=
    exists_fanoAffineLocalCrosses_jointFarOverlapPairRate_add_sliceError_le g
  refine ⟨localCross, ?_⟩
  have hslice := fanoAffineJointSelectedSliceError_nonneg g localCross
  linarith

/-- An inactive direction conflict at the Fano point `x` between planes `n, m` through `x`: the
point is inactive for both jointly selected crosses, both overlap sketches are nonconstant, and
the two crosses have different column directions. -/
def FanoAffineJointInactiveDirectionConflict {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) : Prop :=
  ¬(fanoAffineJointSelectedPlaneCross g localCross n.1).AffineRowLineActive
      (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩) ∧
    ¬(fanoAffineJointSelectedPlaneCross g localCross m.1).AffineRowLineActive
      (fanoPlanePointCoordinate m.1 ⟨x, m.2⟩) ∧
    ¬IsConstantRowSketch
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x n) ∧
    ¬IsConstantRowSketch
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x m) ∧
    (fanoAffineJointSelectedPlaneCross g localCross n.1).columnDirection? ≠
      (fanoAffineJointSelectedPlaneCross g localCross m.1).columnDirection?

/-- An inactive direction conflict is a far pair: its overlap sketches are at Hamming distance at
least `1/2`. -/
theorem FanoAffineJointInactiveDirectionConflict.distance_ge_half {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hconflict :
      FanoAffineJointInactiveDirectionConflict g localCross x n m) :
    (1 : ℝ) / 2 ≤ hammingDistance
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x n)
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x m) := by
  rcases hconflict with
    ⟨hnInactive, hmInactive, hnNonconstant, hmNonconstant, hdirection⟩
  by_contra hfar
  have hclose : hammingDistance
      (fanoAffineJointSelectedPlaneOverlapSketch
        g localCross n.1 ⟨x, n.2⟩)
      (fanoAffineJointSelectedPlaneOverlapSketch
        g localCross m.1 ⟨x, m.2⟩) < (1 : ℝ) / 2 := by
    exact lt_of_not_ge hfar
  obtain ⟨v, hnDirection, hmDirection⟩ :=
    fanoAffineJointStoredColumnDirections_eq_of_inactive_close
      g localCross x n m hnInactive hmInactive hnNonconstant hmNonconstant hclose
  exact hdirection (hnDirection.trans hmDirection.symm)

/-- Density, over Fano points and ordered pairs of planes through them, of inactive direction
conflicts. -/
def fanoAffineJointInactiveDirectionConflictRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ := by
  classical
  exact Probability.avg (fun x : NonzeroVector 3 ↦
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      Probability.avg (fun m : FanoPlanesThroughPoint x ↦
        if FanoAffineJointInactiveDirectionConflict g localCross x n m
        then 1 else 0)))

/-- The inactive direction-conflict rate is at most the far-pair density. -/
theorem fanoAffineJointInactiveDirectionConflictRate_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointInactiveDirectionConflictRate g localCross ≤
      fanoAffineJointFarOverlapPairRate g localCross := by
  classical
  unfold fanoAffineJointInactiveDirectionConflictRate
    fanoAffineJointFarOverlapPairRate
  apply Probability.avg_le_avg
  intro x
  apply Probability.avg_le_avg
  intro n
  apply Probability.avg_le_avg
  intro m
  by_cases hconflict :
      FanoAffineJointInactiveDirectionConflict g localCross x n m
  · rw [ite_eq_left hconflict]
    rw [ite_eq_left (hconflict.distance_ge_half g localCross x n m)]
  · rw [ite_eq_right hconflict]
    split <;> norm_num

/-- There is a family of affine-local crosses for which the inactive direction-conflict rate plus
four times the slice error of the jointly selected crosses is at most
`3600 · (42 · highRankTail g)^{1/4}`. -/
theorem
    exists_fanoAffineLocalCrosses_jointDirectionConflictRate_add_sliceError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointInactiveDirectionConflictRate g localCross +
          4 * fanoAffineJointSelectedSliceError g localCross ≤
        3600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hjoint⟩ :=
    exists_fanoAffineLocalCrosses_jointFarOverlapPairRate_add_sliceError_le g
  refine ⟨localCross, ?_⟩
  calc
    fanoAffineJointInactiveDirectionConflictRate g localCross +
        4 * fanoAffineJointSelectedSliceError g localCross ≤
        fanoAffineJointFarOverlapPairRate g localCross +
          4 * fanoAffineJointSelectedSliceError g localCross := by
      linarith [fanoAffineJointInactiveDirectionConflictRate_le g localCross]
    _ ≤ 3600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := hjoint

end
end Grassmann.BilinearForms
