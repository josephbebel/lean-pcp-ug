import Grassmann.BilinearForms.Fano.Affine.JointOverlapAgreement

/-!
# Row/column plane dichotomy for the jointly selected affine Fano crosses

This file is part of the Fano-plane localization argument for three row coordinates (`p = 3`).
A jointly selected plane is column-type
(`FanoAffineJointColumnPlane`) when one of its inactive overlap incidences is nonconstant; the
affine line classifier then shows that the plane's fixed cross stores a nonzero column
direction. Otherwise every inactive overlap is constant, and since every plane has an inactive
incidence, this gives row-type mass.

## Main results

* `one_sixth_le_constantInactiveRate_or_half_le_columnPlaneRate`: either the inactive constant
  incidences have mass at least `1 / 6`, or at least half the planes are column-type.
* `exists_fanoAffineLocalCrosses_jointError_and_planeTypeDichotomy`: the same dichotomy for
  local crosses that also satisfy the joint error bound.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- A jointly selected plane is column-type when it has an inactive,
nonconstant overlap incidence. -/
def FanoAffineJointColumnPlane {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Prop :=
  ∃ x : FanoPlanePoint n,
    ¬(fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
      (fanoPlanePointCoordinate n x) ∧
    ¬IsConstantRowSketch
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x)

/-- The fixed cross of every column-type selected plane stores a nonzero column direction. -/
theorem FanoAffineJointColumnPlane.exists_storedColumnDirection {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (hcolumn : FanoAffineJointColumnPlane g localCross n) :
    ∃ v : NonzeroVector q,
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v := by
  obtain ⟨x, hinactive, hnonconstant⟩ := hcolumn
  rcases fanoAffineJointSelectedPlaneOverlap_inactiveClassification
      g localCross n x hinactive with hconstant | hparity
  · exact False.elim (hnonconstant hconstant)
  · obtain ⟨v, hv, _profile, _hprofile⟩ := hparity
    exact ⟨v, hv⟩

/-- The incidence points of a jointly selected plane that are inactive and whose overlap sketch
is constant. -/
def fanoAffineJointConstantInactivePoints {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Finset (FanoPlanePoint n) :=
  Finset.univ.filter (fun x ↦
    ¬(fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n x) ∧
      IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x))

/-- A plane that is not column-type has an inactive incidence with constant overlap. -/
theorem fanoAffineJointConstantInactivePoints_nonempty_of_not_column {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3)
    (hnotColumn : ¬FanoAffineJointColumnPlane g localCross n) :
    (fanoAffineJointConstantInactivePoints g localCross n).Nonempty := by
  obtain ⟨x, hinactive⟩ := exists_fanoAffineJoint_inactivePoint g localCross n
  have hconstant : IsConstantRowSketch
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) := by
    by_contra hnonconstant
    exact hnotColumn ⟨x, hinactive, hnonconstant⟩
  exact ⟨x, by simp [fanoAffineJointConstantInactivePoints, hinactive, hconstant]⟩

/-- The average over planes `n` of the fraction (out of the three incidence points) of inactive
incidences with constant overlap. -/
def fanoAffineJointConstantInactiveIncidenceRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    ((fanoAffineJointConstantInactivePoints g localCross n).card : ℝ) / 3)

/-- The fraction of jointly selected planes that are column-type. -/
def fanoAffineJointColumnPlaneRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    if FanoAffineJointColumnPlane g localCross n then 1 else 0)

/-- On each selected plane, the inactive constant incidences (counted with weight `1 / 3`) plus
one third of the column-type indicator is at least `1 / 3`. -/
theorem one_third_le_constantInactiveDensity_add_columnIndicator {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    (1 : ℝ) / 3 ≤
      ((fanoAffineJointConstantInactivePoints g localCross n).card : ℝ) / 3 +
        (if FanoAffineJointColumnPlane g localCross n then 1 else 0) / 3 := by
  by_cases hcolumn : FanoAffineJointColumnPlane g localCross n
  · rw [ite_eq_left hcolumn]
    have hcard : 0 ≤
        ((fanoAffineJointConstantInactivePoints g localCross n).card : ℝ) := by
      positivity
    linarith
  · rw [ite_eq_right hcolumn]
    simp only [zero_div, add_zero]
    have hnonempty :=
      fanoAffineJointConstantInactivePoints_nonempty_of_not_column
        g localCross n hcolumn
    have hcard : 1 ≤ (fanoAffineJointConstantInactivePoints g localCross n).card :=
      Finset.one_le_card.mpr hnonempty
    have hcardReal : (1 : ℝ) ≤
        (fanoAffineJointConstantInactivePoints g localCross n).card := by
      exact_mod_cast hcard
    exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 3)).2
      hcardReal

/-- Averaging `one_third_le_constantInactiveDensity_add_columnIndicator` over planes: the
inactive constant incidence rate plus one third of the column-plane rate is at least `1 / 3`. -/
theorem one_third_le_fanoAffineJointConstantInactive_add_columnPlaneRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    (1 : ℝ) / 3 ≤
      fanoAffineJointConstantInactiveIncidenceRate g localCross +
        fanoAffineJointColumnPlaneRate g localCross / 3 := by
  rw [← Probability.avg_const (α := NonzeroVector 3) ((1 : ℝ) / 3)]
  calc
    Probability.avg (fun _n : NonzeroVector 3 ↦ (1 : ℝ) / 3) ≤
        Probability.avg (fun n : NonzeroVector 3 ↦
          ((fanoAffineJointConstantInactivePoints g localCross n).card : ℝ) / 3 +
            (if FanoAffineJointColumnPlane g localCross n then 1 else 0) / 3) := by
      apply Probability.avg_le_avg
      exact one_third_le_constantInactiveDensity_add_columnIndicator g localCross
    _ = fanoAffineJointConstantInactiveIncidenceRate g localCross +
        fanoAffineJointColumnPlaneRate g localCross / 3 := by
      unfold fanoAffineJointConstantInactiveIncidenceRate
        fanoAffineJointColumnPlaneRate
      rw [Probability.avg_add]
      rw [show (fun n : NonzeroVector 3 ↦
          (if FanoAffineJointColumnPlane g localCross n then 1 else 0) / 3) =
          fun n ↦ (3 : ℝ)⁻¹ *
            (if FanoAffineJointColumnPlane g localCross n then 1 else 0) by
        funext n
        rw [div_eq_inv_mul]]
      rw [Probability.avg_mul_left, div_eq_mul_inv]
      ring

/-- Quantitative row/column plane dichotomy: either inactive constant incidences have mass at
least `1 / 6`, or at least half the planes are column-type (and so store a nonzero column
direction). -/
theorem one_sixth_le_constantInactiveRate_or_half_le_columnPlaneRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    (1 : ℝ) / 6 ≤ fanoAffineJointConstantInactiveIncidenceRate g localCross ∨
      (1 : ℝ) / 2 ≤ fanoAffineJointColumnPlaneRate g localCross := by
  have htotal := one_third_le_fanoAffineJointConstantInactive_add_columnPlaneRate
    g localCross
  by_contra hsmall
  rw [not_or] at hsmall
  have hconstant := lt_of_not_ge hsmall.1
  have hcolumn := lt_of_not_ge hsmall.2
  linarith

/-- There are local crosses whose inactive-direction conflict rate plus four times the selected
affine-slice error is at most `3600 * √√(42 * highRankTail g)`, and which satisfy the row/column
plane dichotomy of `one_sixth_le_constantInactiveRate_or_half_le_columnPlaneRate`. -/
theorem exists_fanoAffineLocalCrosses_jointError_and_planeTypeDichotomy
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointInactiveDirectionConflictRate g localCross +
          4 * fanoAffineJointSelectedSliceError g localCross ≤
        3600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) ∧
      ((1 : ℝ) / 6 ≤ fanoAffineJointConstantInactiveIncidenceRate g localCross ∨
        (1 : ℝ) / 2 ≤ fanoAffineJointColumnPlaneRate g localCross) := by
  obtain ⟨localCross, herror⟩ :=
    exists_fanoAffineLocalCrosses_jointDirectionConflictRate_add_sliceError_le g
  exact ⟨localCross, herror,
    one_sixth_le_constantInactiveRate_or_half_le_columnPlaneRate g localCross⟩

end
end Grassmann.BilinearForms
