import Grassmann.BilinearForms.Fano.AffineColumn.Components

/-!
# Quantitative boundaries of affine Fano column components

At a common inactive nonconstant overlap, two selected planes in distinct close-overlap column
components (`FanoAffineJointColumnConnected`) have overlap sketches at Hamming distance at least
`1 / 2`; otherwise the overlap itself would join the components. Every stored-direction
conflict is such a boundary pair, so the direction-conflict rate is at most the boundary rate,
which in turn is at most the far-overlap-pair rate.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- A common inactive nonconstant overlap whose two plane normals lie in
distinct affine column components. -/
def FanoAffineJointColumnBoundary {q : ℕ}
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
    ¬FanoAffineJointColumnConnected g localCross n.1 m.1

/-- The overlap sketches of a boundary pair are at Hamming distance at least `1 / 2`: otherwise
that common overlap would be a close adjacency edge joining the two components. -/
theorem FanoAffineJointColumnBoundary.distance_ge_half {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hboundary : FanoAffineJointColumnBoundary g localCross x n m) :
    (1 : ℝ) / 2 ≤ hammingDistance
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x n)
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x m) := by
  rcases hboundary with
    ⟨hnInactive, hmInactive, hnNonconstant, hmNonconstant, hnotConnected⟩
  by_contra hfar
  apply hnotConnected
  apply Relation.ReflTransGen.single
  exact ⟨x, n.2, m.2, hnInactive, hmInactive, hnNonconstant,
    hmNonconstant, lt_of_not_ge hfar⟩

/-- Every stored-direction conflict is a column-component boundary pair: stored column
directions are constant along connected paths, so the two planes lie in distinct components. -/
theorem FanoAffineJointInactiveDirectionConflict.to_columnBoundary {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hconflict :
      FanoAffineJointInactiveDirectionConflict g localCross x n m) :
    FanoAffineJointColumnBoundary g localCross x n m := by
  rcases hconflict with
    ⟨hnInactive, hmInactive, hnNonconstant, hmNonconstant, hdirection⟩
  refine ⟨hnInactive, hmInactive, hnNonconstant, hmNonconstant, ?_⟩
  intro hconnected
  exact hdirection
    (columnDirection?_eq_of_FanoAffineJointColumnConnected
      g localCross hconnected)

/-- Density of ordered common-point pairs crossing distinct affine column
components through an inactive nonconstant overlap. -/
def fanoAffineJointColumnBoundaryRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun x : NonzeroVector 3 ↦
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      Probability.avg (fun m : FanoPlanesThroughPoint x ↦
        if FanoAffineJointColumnBoundary g localCross x n m then 1 else 0)))

/-- The stored-direction conflict rate is bounded by the component-boundary
rate. -/
theorem fanoAffineJointInactiveDirectionConflictRate_le_columnBoundaryRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointInactiveDirectionConflictRate g localCross ≤
      fanoAffineJointColumnBoundaryRate g localCross := by
  unfold fanoAffineJointInactiveDirectionConflictRate
    fanoAffineJointColumnBoundaryRate
  apply Probability.avg_le_avg
  intro x
  apply Probability.avg_le_avg
  intro n
  apply Probability.avg_le_avg
  intro m
  by_cases hconflict :
      FanoAffineJointInactiveDirectionConflict g localCross x n m
  · rw [ite_eq_left hconflict]
    rw [ite_eq_left (hconflict.to_columnBoundary g localCross x n m)]
  · rw [ite_eq_right hconflict]
    split <;> norm_num

/-- The column-component boundary rate is at most the far-overlap-pair rate. -/
theorem fanoAffineJointColumnBoundaryRate_le_farOverlapPairRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointColumnBoundaryRate g localCross ≤
      fanoAffineJointFarOverlapPairRate g localCross := by
  unfold fanoAffineJointColumnBoundaryRate
    fanoAffineJointFarOverlapPairRate
  apply Probability.avg_le_avg
  intro x
  apply Probability.avg_le_avg
  intro n
  apply Probability.avg_le_avg
  intro m
  by_cases hboundary : FanoAffineJointColumnBoundary g localCross x n m
  · rw [ite_eq_left hboundary]
    rw [ite_eq_left (hboundary.distance_ge_half g localCross x n m)]
  · rw [ite_eq_right hboundary]
    split <;> norm_num

/-- There are local crosses whose column-component boundary rate plus four times the selected
affine-slice error is at most `3600 * √√(42 * highRankTail g)`. -/
theorem exists_fanoAffineLocalCrosses_jointColumnBoundaryRate_add_sliceError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointColumnBoundaryRate g localCross +
          4 * fanoAffineJointSelectedSliceError g localCross ≤
        3600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, herror⟩ :=
    exists_fanoAffineLocalCrosses_jointFarOverlapPairRate_add_sliceError_le g
  refine ⟨localCross, ?_⟩
  calc
    fanoAffineJointColumnBoundaryRate g localCross +
        4 * fanoAffineJointSelectedSliceError g localCross ≤
        fanoAffineJointFarOverlapPairRate g localCross +
          4 * fanoAffineJointSelectedSliceError g localCross := by
      linarith [fanoAffineJointColumnBoundaryRate_le_farOverlapPairRate
        g localCross]
    _ ≤ 3600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := herror

/-- There are local crosses satisfying both the boundary bound of
`exists_fanoAffineLocalCrosses_jointColumnBoundaryRate_add_sliceError_le` and the row/column
plane dichotomy of `one_sixth_le_constantInactiveRate_or_half_le_columnPlaneRate`. -/
theorem exists_fanoAffineLocalCrosses_jointBoundary_and_planeTypeDichotomy
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointColumnBoundaryRate g localCross +
          4 * fanoAffineJointSelectedSliceError g localCross ≤
        3600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) ∧
      ((1 : ℝ) / 6 ≤ fanoAffineJointConstantInactiveIncidenceRate g localCross ∨
        (1 : ℝ) / 2 ≤ fanoAffineJointColumnPlaneRate g localCross) := by
  obtain ⟨localCross, herror⟩ :=
    exists_fanoAffineLocalCrosses_jointColumnBoundaryRate_add_sliceError_le g
  exact ⟨localCross, herror,
    one_sixth_le_constantInactiveRate_or_half_le_columnPlaneRate g localCross⟩

end
end Grassmann.BilinearForms
