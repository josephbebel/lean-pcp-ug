import Grassmann.BilinearForms.Fano.AffineColumn.GlobalEventSplit

/-!
# Rate normalization for paid affine component-paste events

This file expresses the left and right active endpoint events of the global paid split
(`Grassmann.BilinearForms.Fano.AffineColumn.GlobalEventSplit`) through the active incidence rate
`fanoAffineJointActiveIncidenceRate`: each has normalized size `2 / 3` times that rate, because
a fixed plane through a Fano point has exactly two distinct companions among the three planes
through it. The constant endpoint events are treated the same way in
`Grassmann.BilinearForms.Fano.AffineColumn.ConstantRates`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The average over planes `n` of the fraction of the three points of `n` that are active
incidences of the selected cross. -/
def fanoAffineJointActiveIncidenceRate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    ((fanoAffineJointActivePoints g localCross n).card : ℝ) / 3)

/-- A fixed plane through a Fano point has exactly two distinct companions
among the three planes through that point. -/
theorem avg_fanoDistinctCompanionIndicator
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) :
    Probability.avg (fun m : FanoPlanesThroughPoint x ↦
      if n.1 ≠ m.1 then 1 else 0) = (2 : ℝ) / 3 := by
  rw [Probability.avg_indicator_eq_card_filter_div_card]
  rw [card_fanoPlanesThroughPoint]
  have hfilter :
      (Finset.univ.filter fun m : FanoPlanesThroughPoint x ↦ n.1 ≠ m.1) =
        Finset.univ.erase n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro hval
      refine ⟨?_, trivial⟩
      intro hmn
      apply hval
      exact congrArg Subtype.val hmn.symm
    · rintro ⟨hmn, _⟩ hval
      apply hmn
      apply Subtype.ext
      exact hval.symm
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ n)]
  rw [Finset.card_univ, card_fanoPlanesThroughPoint]
  norm_num

/-- The size of an ordered plane-pair event divided by `63` is the average over Fano points `x`,
then over ordered pairs of planes through `x`, of its indicator. -/
theorem normalizedCard_fanoOrderedEvent_eq_avg
    (event : Finset FanoOrderedPlanePairIncidence) :
    (event.card : ℝ) / 63 =
      Probability.avg (fun x : NonzeroVector 3 ↦
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            if (⟨x, (n, m)⟩ : FanoOrderedPlanePairIncidence) ∈ event
            then 1 else 0))) := by
  have hcardReal : (Fintype.card FanoOrderedPlanePairIncidence : ℝ) = 63 := by
    exact_mod_cast card_fanoOrderedPlanePairIncidence
  calc
    (event.card : ℝ) / 63 =
        (event.card : ℝ) / Fintype.card FanoOrderedPlanePairIncidence := by
      rw [hcardReal]
    _ = Probability.avg (fun incidence : FanoOrderedPlanePairIncidence ↦
        if incidence ∈ event then 1 else 0) :=
      (Probability.avg_indicator_finset event).symm
    _ = Probability.avg (fun x : NonzeroVector 3 ↦
        Probability.avg (fun pair :
          FanoPlanesThroughPoint x × FanoPlanesThroughPoint x ↦
            if (⟨x, pair⟩ : FanoOrderedPlanePairIncidence) ∈ event
            then 1 else 0)) := by
      exact Probability.avg_sigma_eq_avg_avg_of_card_eq
        (β := fun x : NonzeroVector 3 =>
          FanoPlanesThroughPoint x × FanoPlanesThroughPoint x)
        9 (fun x => by
          simp only [Fintype.card_prod, card_fanoPlanesThroughPoint])
        (by norm_num)
        (fun x pair => if (⟨x, pair⟩ : FanoOrderedPlanePairIncidence) ∈ event
          then 1 else 0)
    _ = Probability.avg (fun x : NonzeroVector 3 ↦
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            if (⟨x, (n, m)⟩ : FanoOrderedPlanePairIncidence) ∈ event
            then 1 else 0))) := by
      apply Probability.avg_eq_of_const
      intro x
      exact Probability.avg_prod_eq_avg_avg
        (fun n m => if (⟨x, (n, m)⟩ : FanoOrderedPlanePairIncidence) ∈ event
          then 1 else 0)

/-- An ordered incidence lies in the left-active event exactly when its two planes are distinct
and the left plane is active at the common point. -/
theorem mem_fanoAffineJointLeftActiveOrderedIncidences_iff
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    (⟨x, (n, m)⟩ : FanoOrderedPlanePairIncidence) ∈
        fanoAffineJointLeftActiveOrderedIncidences g localCross ↔
      n.1 ≠ m.1 ∧
        (fanoAffineJointSelectedPlaneCross g localCross n.1).AffineRowLineActive
          (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩) := by
  simp only [fanoAffineJointLeftActiveOrderedIncidences, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnm, hactive⟩
    refine ⟨hnm, ?_⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hpoint : (⟨x, n.2⟩ : FanoPlanePoint n.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_left n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    rw [hpoint]
    exact hactive
  · rintro ⟨hnm, hactive⟩
    refine ⟨hnm, ?_⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hpoint : (⟨x, n.2⟩ : FanoPlanePoint n.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_left n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    rw [← hpoint]
    exact hactive

/-- The left-active endpoint event has normalized size `2 / 3` times the active incidence rate. -/
theorem normalizedCard_leftActiveOrderedIncidences_eq
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    ((fanoAffineJointLeftActiveOrderedIncidences g localCross).card : ℝ) / 63 =
      (2 : ℝ) / 3 * fanoAffineJointActiveIncidenceRate g localCross := by
  rw [normalizedCard_fanoOrderedEvent_eq_avg]
  simp_rw [mem_fanoAffineJointLeftActiveOrderedIncidences_iff]
  have hrate : fanoAffineJointActiveIncidenceRate g localCross =
      Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          if (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
            (fanoPlanePointCoordinate n x) then 1 else 0)) := by
    unfold fanoAffineJointActiveIncidenceRate
    apply Probability.avg_eq_of_const
    intro n
    rw [Probability.avg_indicator_eq_card_filter_div_card, card_fanoPlanePoint]
    rfl
  rw [hrate]
  rw [avg_avg_fanoIncidence_comm (weight := fun n x ↦
    if (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
      (fanoPlanePointCoordinate n x) then 1 else 0)]
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro x
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro n
  by_cases hactive :
      (fanoAffineJointSelectedPlaneCross g localCross n.1).AffineRowLineActive
        (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩)
  · simp only [hactive, and_true, ite_true, mul_one]
    exact avg_fanoDistinctCompanionIndicator x n
  · simp only [hactive, and_false, ite_false, mul_zero]
    simp [Probability.avg]

/-- An ordered incidence lies in the right-active event exactly when its two planes are distinct
and the right plane is active at the common point. -/
theorem mem_fanoAffineJointRightActiveOrderedIncidences_iff
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    (⟨x, (n, m)⟩ : FanoOrderedPlanePairIncidence) ∈
        fanoAffineJointRightActiveOrderedIncidences g localCross ↔
      n.1 ≠ m.1 ∧
        (fanoAffineJointSelectedPlaneCross g localCross m.1).AffineRowLineActive
          (fanoPlanePointCoordinate m.1 ⟨x, m.2⟩) := by
  simp only [fanoAffineJointRightActiveOrderedIncidences, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnm, hactive⟩
    refine ⟨hnm, ?_⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hpoint : (⟨x, m.2⟩ : FanoPlanePoint m.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_right n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    rw [hpoint]
    exact hactive
  · rintro ⟨hnm, hactive⟩
    refine ⟨hnm, ?_⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hpoint : (⟨x, m.2⟩ : FanoPlanePoint m.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_right n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    rw [← hpoint]
    exact hactive

/-- The right-active endpoint event has normalized size `2 / 3` times the active incidence
rate. -/
theorem normalizedCard_rightActiveOrderedIncidences_eq
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    ((fanoAffineJointRightActiveOrderedIncidences g localCross).card : ℝ) / 63 =
      (2 : ℝ) / 3 * fanoAffineJointActiveIncidenceRate g localCross := by
  rw [normalizedCard_fanoOrderedEvent_eq_avg]
  simp_rw [mem_fanoAffineJointRightActiveOrderedIncidences_iff]
  have hrate : fanoAffineJointActiveIncidenceRate g localCross =
      Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          if (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
            (fanoPlanePointCoordinate n x) then 1 else 0)) := by
    unfold fanoAffineJointActiveIncidenceRate
    apply Probability.avg_eq_of_const
    intro n
    rw [Probability.avg_indicator_eq_card_filter_div_card, card_fanoPlanePoint]
    rfl
  rw [hrate]
  rw [avg_avg_fanoIncidence_comm (weight := fun n x ↦
    if (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
      (fanoPlanePointCoordinate n x) then 1 else 0)]
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro x
  rw [Probability.avg_avg_comm]
  rw [← Probability.avg_mul_left]
  apply Probability.avg_eq_of_const
  intro m
  by_cases hactive :
      (fanoAffineJointSelectedPlaneCross g localCross m.1).AffineRowLineActive
        (fanoPlanePointCoordinate m.1 ⟨x, m.2⟩)
  · simp only [hactive, and_true, ite_true, mul_one]
    simpa [ne_comm] using avg_fanoDistinctCompanionIndicator x m
  · simp only [hactive, and_false, ite_false, mul_zero]
    simp [Probability.avg]

end
end Grassmann.BilinearForms
