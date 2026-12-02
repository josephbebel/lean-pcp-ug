import Grassmann.BilinearForms.Fano.AffineColumn.RateNormalization

/-!
# Constant-incidence rates of the ordered Fano incidence events

The sample space here is the 63 triples of a Fano point and an ordered pair of planes through
it. The left and right inactive-constant endpoint events (an ordered pair of distinct planes
whose left, resp. right, plane is inactive with constant overlap at the common point) have
normalized size exactly `2 / 3` times the constant inactive incidence rate, since each plane
through a point has two distinct companions among the three. Together with the analogous
identities for the active endpoint events, this bounds the normalized size of the paid
majorant event `fanoAffineJointScalarPaidMajorantIncidences` by the far-overlap-pair rate plus
`4 / 3` times the active and constant inactive incidence rates
(`normalizedCard_paidMajorant_le_farRate_add_incidenceRates`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- An ordered incidence lies in the left-constant event exactly when its two planes are
distinct and the left plane is inactive with constant overlap at the common point. -/
theorem mem_fanoAffineJointLeftConstantOrderedIncidences_iff
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    (⟨x, (n, m)⟩ : FanoOrderedPlanePairIncidence) ∈
        fanoAffineJointLeftConstantOrderedIncidences g localCross ↔
      n.1 ≠ m.1 ∧
        ¬(fanoAffineJointSelectedPlaneCross g localCross n.1).AffineRowLineActive
          (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩) ∧
        IsConstantRowSketch
          (fanoLocalLabelAtPoint
            (fanoAffineJointSelectedOverlapFamily g localCross) x n) := by
  simp only [fanoAffineJointLeftConstantOrderedIncidences, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnm, hinactive, hconstant⟩
    refine ⟨hnm, ?_⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hpoint : (⟨x, n.2⟩ : FanoPlanePoint n.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_left n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    unfold fanoLocalLabelAtPoint at hconstant ⊢
    rw [hpoint]
    exact ⟨hinactive, hconstant⟩
  · rintro ⟨hnm, hinactive, hconstant⟩
    refine ⟨hnm, ?_⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hpoint : (⟨x, n.2⟩ : FanoPlanePoint n.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_left n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    unfold fanoLocalLabelAtPoint at hconstant ⊢
    rw [← hpoint]
    exact ⟨hinactive, hconstant⟩

/-- The left inactive-constant endpoint event has normalized size `2 / 3` times the constant
inactive incidence rate. -/
theorem normalizedCard_leftConstantOrderedIncidences_eq
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    ((fanoAffineJointLeftConstantOrderedIncidences g localCross).card : ℝ) / 63 =
      (2 : ℝ) / 3 * fanoAffineJointConstantInactiveIncidenceRate g localCross := by
  rw [normalizedCard_fanoOrderedEvent_eq_avg]
  simp_rw [mem_fanoAffineJointLeftConstantOrderedIncidences_iff]
  have hrate : fanoAffineJointConstantInactiveIncidenceRate g localCross =
      Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          if ¬(fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
                (fanoPlanePointCoordinate n x) ∧
              IsConstantRowSketch
                (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x)
          then 1 else 0)) := by
    unfold fanoAffineJointConstantInactiveIncidenceRate
    apply Probability.avg_eq_of_const
    intro n
    rw [Probability.avg_indicator_eq_card_filter_div_card, card_fanoPlanePoint]
    rfl
  rw [hrate]
  rw [avg_avg_fanoIncidence_comm (weight := fun n x ↦
    if ¬(fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
          (fanoPlanePointCoordinate n x) ∧
        IsConstantRowSketch
          (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x)
    then 1 else 0)]
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro x
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro n
  let endpointEvent : Prop :=
    ¬(fanoAffineJointSelectedPlaneCross g localCross n.1).AffineRowLineActive
        (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩) ∧
      IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩)
  change Probability.avg (fun m : FanoPlanesThroughPoint x ↦
      if n.1 ≠ m.1 ∧ endpointEvent then 1 else 0) =
    (2 : ℝ) / 3 * (if endpointEvent then 1 else 0)
  by_cases hendpoint : endpointEvent
  · simp only [hendpoint, and_true, ite_true, mul_one]
    exact avg_fanoDistinctCompanionIndicator x n
  · simp only [hendpoint, and_false, ite_false, mul_zero]
    simp [Probability.avg]

/-- An ordered incidence lies in the right-constant event exactly when its two planes are
distinct and the right plane is inactive with constant overlap at the common point. -/
theorem mem_fanoAffineJointRightConstantOrderedIncidences_iff
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    (⟨x, (n, m)⟩ : FanoOrderedPlanePairIncidence) ∈
        fanoAffineJointRightConstantOrderedIncidences g localCross ↔
      n.1 ≠ m.1 ∧
        ¬(fanoAffineJointSelectedPlaneCross g localCross m.1).AffineRowLineActive
          (fanoPlanePointCoordinate m.1 ⟨x, m.2⟩) ∧
        IsConstantRowSketch
          (fanoLocalLabelAtPoint
            (fanoAffineJointSelectedOverlapFamily g localCross) x m) := by
  simp only [fanoAffineJointRightConstantOrderedIncidences, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnm, hinactive, hconstant⟩
    refine ⟨hnm, ?_⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hpoint : (⟨x, m.2⟩ : FanoPlanePoint m.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_right n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    unfold fanoLocalLabelAtPoint at hconstant ⊢
    rw [hpoint]
    exact ⟨hinactive, hconstant⟩
  · rintro ⟨hnm, hinactive, hconstant⟩
    refine ⟨hnm, ?_⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hpoint : (⟨x, m.2⟩ : FanoPlanePoint m.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_right n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    unfold fanoLocalLabelAtPoint at hconstant ⊢
    rw [← hpoint]
    exact ⟨hinactive, hconstant⟩

/-- The right inactive-constant endpoint event has normalized size `2 / 3` times the constant
inactive incidence rate. -/
theorem normalizedCard_rightConstantOrderedIncidences_eq
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    ((fanoAffineJointRightConstantOrderedIncidences g localCross).card : ℝ) / 63 =
      (2 : ℝ) / 3 * fanoAffineJointConstantInactiveIncidenceRate g localCross := by
  rw [normalizedCard_fanoOrderedEvent_eq_avg]
  simp_rw [mem_fanoAffineJointRightConstantOrderedIncidences_iff]
  have hrate : fanoAffineJointConstantInactiveIncidenceRate g localCross =
      Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          if ¬(fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
                (fanoPlanePointCoordinate n x) ∧
              IsConstantRowSketch
                (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x)
          then 1 else 0)) := by
    unfold fanoAffineJointConstantInactiveIncidenceRate
    apply Probability.avg_eq_of_const
    intro n
    rw [Probability.avg_indicator_eq_card_filter_div_card, card_fanoPlanePoint]
    rfl
  rw [hrate]
  rw [avg_avg_fanoIncidence_comm (weight := fun n x ↦
    if ¬(fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
          (fanoPlanePointCoordinate n x) ∧
        IsConstantRowSketch
          (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x)
    then 1 else 0)]
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro x
  rw [Probability.avg_avg_comm]
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro m
  let endpointEvent : Prop :=
    ¬(fanoAffineJointSelectedPlaneCross g localCross m.1).AffineRowLineActive
        (fanoPlanePointCoordinate m.1 ⟨x, m.2⟩) ∧
      IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩)
  change Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      if n.1 ≠ m.1 ∧ endpointEvent then 1 else 0) =
    (2 : ℝ) / 3 * (if endpointEvent then 1 else 0)
  by_cases hendpoint : endpointEvent
  · simp only [hendpoint, and_true, ite_true, mul_one]
    simpa [ne_comm] using avg_fanoDistinctCompanionIndicator x m
  · simp only [hendpoint, and_false, ite_false, mul_zero]
    simp [Probability.avg]

/-- The paid majorant event has normalized size at most the far-overlap-pair rate plus `4 / 3`
times the sum of the active and constant inactive incidence rates; the four endpoint events each
contribute `2 / 3` of their incidence rate. -/
theorem normalizedCard_paidMajorant_le_farRate_add_incidenceRates
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    ((fanoAffineJointScalarPaidMajorantIncidences g localCross).card : ℝ) / 63 ≤
      fanoAffineJointFarOverlapPairRate g localCross +
        (4 : ℝ) / 3 * (fanoAffineJointActiveIncidenceRate g localCross +
          fanoAffineJointConstantInactiveIncidenceRate g localCross) := by
  calc
    ((fanoAffineJointScalarPaidMajorantIncidences g localCross).card : ℝ) / 63 ≤
        fanoAffineJointFarOverlapPairRate g localCross +
          ((fanoAffineJointLeftActiveOrderedIncidences g localCross).card +
            (fanoAffineJointRightActiveOrderedIncidences g localCross).card +
              (fanoAffineJointLeftConstantOrderedIncidences g localCross).card +
                (fanoAffineJointRightConstantOrderedIncidences g localCross).card : ℕ) /
            63 :=
      normalizedCard_fanoAffineJointScalarPaidMajorantIncidences_le_farRate_add_endpoints
        g localCross
    _ = fanoAffineJointFarOverlapPairRate g localCross +
        (4 : ℝ) / 3 * (fanoAffineJointActiveIncidenceRate g localCross +
          fanoAffineJointConstantInactiveIncidenceRate g localCross) := by
      push_cast
      rw [show ∀ a b c d : ℝ, (a + b + c + d) / 63 =
          a / 63 + b / 63 + c / 63 + d / 63 by
        intro a b c d
        ring]
      rw [normalizedCard_leftActiveOrderedIncidences_eq,
        normalizedCard_rightActiveOrderedIncidences_eq,
        normalizedCard_leftConstantOrderedIncidences_eq,
        normalizedCard_rightConstantOrderedIncidences_eq]
      ring

end
end Grassmann.BilinearForms
