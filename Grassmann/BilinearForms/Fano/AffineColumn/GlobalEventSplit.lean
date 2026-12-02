import Grassmann.BilinearForms.Fano.AffineColumn.IncidenceMajorant
import Probability.Average.Sigma

/-!
# Global event split for paid affine component pairs

On the 63-element space `FanoOrderedPlanePairIncidence` of a Fano point with an ordered pair of
planes through it, the paid majorant event `fanoAffineJointScalarPaidMajorantIncidences` is
covered by five events: far overlap, an active left or right endpoint, or an inactive constant
left or right endpoint. The union bound then bounds the component-paste mismatch count by twice
the sum of the five event sizes
(`card_fanoAffineJointColumnComponentPasteMismatches_le_globalEventSum`), and the far event's
normalized size equals the far-overlap-pair rate.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The point-first ordered plane-pair incidence space has cardinality
`7 * 3 * 3 = 63`. -/
theorem card_fanoOrderedPlanePairIncidence :
    Fintype.card FanoOrderedPlanePairIncidence = 63 := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_prod, card_fanoPlanesThroughPoint]
  rw [Finset.sum_const, Finset.card_univ, card_nonzeroVector_three]
  norm_num

/-- Ordered Fano plane-pair incidences whose overlap sketches are far. -/
def fanoAffineJointFarOrderedIncidences {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Finset FanoOrderedPlanePairIncidence :=
  Finset.univ.filter fun incidence ↦
    ∃ hnm : incidence.2.1.1 ≠ incidence.2.2.1,
      let x := fanoPlaneCommonPoint incidence.2.1.1 incidence.2.2.1 hnm
      let xn : FanoPlanesThroughPoint x :=
        ⟨incidence.2.1.1,
          fanoPlaneCommonPoint_mem_left incidence.2.1.1 incidence.2.2.1 hnm⟩
      let xm : FanoPlanesThroughPoint x :=
        ⟨incidence.2.2.1,
          fanoPlaneCommonPoint_mem_right incidence.2.1.1 incidence.2.2.1 hnm⟩
      (1 : ℝ) / 2 ≤ hammingDistance
        (fanoLocalLabelAtPoint
          (fanoAffineJointSelectedOverlapFamily g localCross) x xn)
        (fanoLocalLabelAtPoint
          (fanoAffineJointSelectedOverlapFamily g localCross) x xm)

/-- Ordered distinct plane-pair incidences whose left endpoint is active. -/
def fanoAffineJointLeftActiveOrderedIncidences {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Finset FanoOrderedPlanePairIncidence :=
  Finset.univ.filter fun incidence ↦
    ∃ hnm : incidence.2.1.1 ≠ incidence.2.2.1,
      let x := fanoPlaneCommonPoint incidence.2.1.1 incidence.2.2.1 hnm
      (fanoAffineJointSelectedPlaneCross g localCross incidence.2.1.1).AffineRowLineActive
        (fanoPlanePointCoordinate incidence.2.1.1
          ⟨x, fanoPlaneCommonPoint_mem_left
            incidence.2.1.1 incidence.2.2.1 hnm⟩)

/-- Ordered distinct plane-pair incidences whose right endpoint is active. -/
def fanoAffineJointRightActiveOrderedIncidences {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Finset FanoOrderedPlanePairIncidence :=
  Finset.univ.filter fun incidence ↦
    ∃ hnm : incidence.2.1.1 ≠ incidence.2.2.1,
      let x := fanoPlaneCommonPoint incidence.2.1.1 incidence.2.2.1 hnm
      (fanoAffineJointSelectedPlaneCross g localCross incidence.2.2.1).AffineRowLineActive
        (fanoPlanePointCoordinate incidence.2.2.1
          ⟨x, fanoPlaneCommonPoint_mem_right
            incidence.2.1.1 incidence.2.2.1 hnm⟩)

/-- Ordered distinct plane-pair incidences whose left endpoint is inactive
and has constant overlap sketch. -/
def fanoAffineJointLeftConstantOrderedIncidences {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Finset FanoOrderedPlanePairIncidence :=
  Finset.univ.filter fun incidence ↦
    ∃ hnm : incidence.2.1.1 ≠ incidence.2.2.1,
      let x := fanoPlaneCommonPoint incidence.2.1.1 incidence.2.2.1 hnm
      let xn : FanoPlanesThroughPoint x :=
        ⟨incidence.2.1.1,
          fanoPlaneCommonPoint_mem_left incidence.2.1.1 incidence.2.2.1 hnm⟩
      ¬(fanoAffineJointSelectedPlaneCross g localCross incidence.2.1.1).AffineRowLineActive
        (fanoPlanePointCoordinate incidence.2.1.1
          ⟨x, xn.2⟩) ∧
      IsConstantRowSketch
        (fanoLocalLabelAtPoint
          (fanoAffineJointSelectedOverlapFamily g localCross)
          x xn)

/-- Ordered distinct plane-pair incidences whose right endpoint is inactive
and has constant overlap sketch. -/
def fanoAffineJointRightConstantOrderedIncidences {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Finset FanoOrderedPlanePairIncidence :=
  Finset.univ.filter fun incidence ↦
    ∃ hnm : incidence.2.1.1 ≠ incidence.2.2.1,
      let x := fanoPlaneCommonPoint incidence.2.1.1 incidence.2.2.1 hnm
      let xm : FanoPlanesThroughPoint x :=
        ⟨incidence.2.2.1,
          fanoPlaneCommonPoint_mem_right incidence.2.1.1 incidence.2.2.1 hnm⟩
      ¬(fanoAffineJointSelectedPlaneCross g localCross incidence.2.2.1).AffineRowLineActive
        (fanoPlanePointCoordinate incidence.2.2.1
          ⟨x, xm.2⟩) ∧
      IsConstantRowSketch
        (fanoLocalLabelAtPoint
          (fanoAffineJointSelectedOverlapFamily g localCross)
          x xm)

/-- An ordered incidence lies in the far event exactly when the overlap sketches of its two
planes at its point are at Hamming distance at least `1 / 2`. Such a pair cannot be diagonal,
since a sketch has distance `0` from itself. -/
theorem mem_fanoAffineJointFarOrderedIncidences_iff
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (incidence : FanoOrderedPlanePairIncidence) :
    incidence ∈ fanoAffineJointFarOrderedIncidences g localCross ↔
      (1 : ℝ) / 2 ≤ hammingDistance
        (fanoLocalLabelAtPoint
          (fanoAffineJointSelectedOverlapFamily g localCross)
          incidence.1 incidence.2.1)
        (fanoLocalLabelAtPoint
          (fanoAffineJointSelectedOverlapFamily g localCross)
          incidence.1 incidence.2.2) := by
  rcases incidence with ⟨x, ⟨n, m⟩⟩
  simp only [fanoAffineJointFarOrderedIncidences, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hnm, hfar⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hleft : (⟨x, n.2⟩ : FanoPlanePoint n.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_left n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    have hright : (⟨x, m.2⟩ : FanoPlanePoint m.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_right n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    unfold fanoLocalLabelAtPoint at hfar ⊢
    rw [hleft, hright]
    exact hfar
  · intro hfar
    have hnm : n.1 ≠ m.1 := by
      intro heq
      have hnmSubtype : n = m := by
        apply Subtype.ext
        exact heq
      have hzero : hammingDistance
          (fanoLocalLabelAtPoint
            (fanoAffineJointSelectedOverlapFamily g localCross) x n)
          (fanoLocalLabelAtPoint
            (fanoAffineJointSelectedOverlapFamily g localCross) x m) = 0 := by
        rw [hnmSubtype, hammingDistance_self]
      rw [hzero] at hfar
      norm_num at hfar
    refine ⟨hnm, ?_⟩
    have hx : x = fanoPlaneCommonPoint n.1 m.1 hnm :=
      eq_fanoPlaneCommonPoint_of_mem n.1 m.1 x hnm n.2 m.2
    have hleft : (⟨x, n.2⟩ : FanoPlanePoint n.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_left n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    have hright : (⟨x, m.2⟩ : FanoPlanePoint m.1) =
        ⟨fanoPlaneCommonPoint n.1 m.1 hnm,
          fanoPlaneCommonPoint_mem_right n.1 m.1 hnm⟩ := by
      apply Subtype.ext
      exact hx
    unfold fanoLocalLabelAtPoint at hfar ⊢
    rw [← hleft, ← hright]
    exact hfar

/-- The far-overlap-pair rate equals the size of the far event divided by `63`. -/
theorem fanoAffineJointFarOverlapPairRate_eq_normalizedCard
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointFarOverlapPairRate g localCross =
      ((fanoAffineJointFarOrderedIncidences g localCross).card : ℝ) / 63 := by
  have hcardReal : (Fintype.card FanoOrderedPlanePairIncidence : ℝ) = 63 := by
    exact_mod_cast card_fanoOrderedPlanePairIncidence
  rw [← hcardReal]
  rw [← Probability.avg_indicator_finset
    (fanoAffineJointFarOrderedIncidences g localCross)]
  rw [Probability.avg_sigma_eq_avg_avg_of_card_eq
    (β := fun x : NonzeroVector 3 =>
      FanoPlanesThroughPoint x × FanoPlanesThroughPoint x)
    9 (fun x => by
      simp only [Fintype.card_prod, card_fanoPlanesThroughPoint]) (by norm_num)
    (fun x pair => if (⟨x, pair⟩ : FanoOrderedPlanePairIncidence) ∈
      fanoAffineJointFarOrderedIncidences g localCross then 1 else 0)]
  unfold fanoAffineJointFarOverlapPairRate
  apply Probability.avg_eq_of_const
  intro x
  rw [Probability.avg_prod_eq_avg_avg
    (f := fun n m => if (⟨x, (n, m)⟩ : FanoOrderedPlanePairIncidence) ∈
      fanoAffineJointFarOrderedIncidences g localCross then 1 else 0)]
  apply Probability.avg_eq_of_const
  intro n
  apply Probability.avg_eq_of_const
  intro m
  simp [mem_fanoAffineJointFarOrderedIncidences_iff]

/-- Every paid majorant incidence belongs to one of the five far, active and constant endpoint
events. -/
theorem fanoAffineJointScalarPaidMajorantIncidences_subset_eventUnion
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointScalarPaidMajorantIncidences g localCross ⊆
      fanoAffineJointFarOrderedIncidences g localCross ∪
        fanoAffineJointLeftActiveOrderedIncidences g localCross ∪
          fanoAffineJointRightActiveOrderedIncidences g localCross ∪
            fanoAffineJointLeftConstantOrderedIncidences g localCross ∪
              fanoAffineJointRightConstantOrderedIncidences g localCross := by
  intro incidence hincidence
  simp only [fanoAffineJointScalarPaidMajorantIncidences, Finset.mem_filter,
    Finset.mem_univ, true_and] at hincidence
  obtain ⟨hnm, hpaid⟩ := hincidence
  unfold FanoAffineJointScalarPairPaid at hpaid
  dsimp only at hpaid
  simp only [Finset.mem_union, fanoAffineJointFarOrderedIncidences,
    fanoAffineJointLeftActiveOrderedIncidences,
    fanoAffineJointRightActiveOrderedIncidences,
    fanoAffineJointLeftConstantOrderedIncidences,
    fanoAffineJointRightConstantOrderedIncidences, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rcases hpaid with hfar | hleft | hright | hleft | hright
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hnm, hfar⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hnm, hleft⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨hnm, hright⟩))
  · exact Or.inl (Or.inr ⟨hnm, hleft⟩)
  · exact Or.inr ⟨hnm, hright⟩

/-- Union bound: the paid majorant event has at most as many elements as the five far, active
and constant endpoint events together. -/
theorem card_fanoAffineJointScalarPaidMajorantIncidences_le_eventSum
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    (fanoAffineJointScalarPaidMajorantIncidences g localCross).card ≤
      (fanoAffineJointFarOrderedIncidences g localCross).card +
        (fanoAffineJointLeftActiveOrderedIncidences g localCross).card +
          (fanoAffineJointRightActiveOrderedIncidences g localCross).card +
            (fanoAffineJointLeftConstantOrderedIncidences g localCross).card +
              (fanoAffineJointRightConstantOrderedIncidences g localCross).card := by
  let far := fanoAffineJointFarOrderedIncidences g localCross
  let leftActive := fanoAffineJointLeftActiveOrderedIncidences g localCross
  let rightActive := fanoAffineJointRightActiveOrderedIncidences g localCross
  let leftConstant := fanoAffineJointLeftConstantOrderedIncidences g localCross
  let rightConstant := fanoAffineJointRightConstantOrderedIncidences g localCross
  have hsubset : fanoAffineJointScalarPaidMajorantIncidences g localCross ⊆
      far ∪ leftActive ∪ rightActive ∪ leftConstant ∪ rightConstant :=
    fanoAffineJointScalarPaidMajorantIncidences_subset_eventUnion g localCross
  have hpaid := Finset.card_le_card hsubset
  have h₁ := Finset.card_union_le far leftActive
  have h₂ := Finset.card_union_le (far ∪ leftActive) rightActive
  have h₃ := Finset.card_union_le (far ∪ leftActive ∪ rightActive) leftConstant
  have h₄ := Finset.card_union_le
    (far ∪ leftActive ∪ rightActive ∪ leftConstant) rightConstant
  dsimp only [far, leftActive, rightActive, leftConstant, rightConstant]
    at hpaid h₁ h₂ h₃ h₄ ⊢
  omega

/-- The union bound `card_fanoAffineJointScalarPaidMajorantIncidences_le_eventSum`, divided
by `63`. -/
theorem normalizedCard_fanoAffineJointScalarPaidMajorantIncidences_le_eventSum
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    ((fanoAffineJointScalarPaidMajorantIncidences g localCross).card : ℝ) / 63 ≤
      ((fanoAffineJointFarOrderedIncidences g localCross).card +
        (fanoAffineJointLeftActiveOrderedIncidences g localCross).card +
          (fanoAffineJointRightActiveOrderedIncidences g localCross).card +
            (fanoAffineJointLeftConstantOrderedIncidences g localCross).card +
              (fanoAffineJointRightConstantOrderedIncidences g localCross).card : ℕ) / 63 := by
  have hcard := card_fanoAffineJointScalarPaidMajorantIncidences_le_eventSum
    g localCross
  have hcardReal :
      ((fanoAffineJointScalarPaidMajorantIncidences g localCross).card : ℝ) ≤
        ((fanoAffineJointFarOrderedIncidences g localCross).card +
          (fanoAffineJointLeftActiveOrderedIncidences g localCross).card +
            (fanoAffineJointRightActiveOrderedIncidences g localCross).card +
              (fanoAffineJointLeftConstantOrderedIncidences g localCross).card +
                (fanoAffineJointRightConstantOrderedIncidences g localCross).card : ℕ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hcardReal (by norm_num)

/-- The paid majorant event, divided by `63`, is at most the far-overlap-pair rate plus the four
endpoint event sizes divided by `63`. -/
theorem normalizedCard_fanoAffineJointScalarPaidMajorantIncidences_le_farRate_add_endpoints
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    ((fanoAffineJointScalarPaidMajorantIncidences g localCross).card : ℝ) / 63 ≤
      fanoAffineJointFarOverlapPairRate g localCross +
        ((fanoAffineJointLeftActiveOrderedIncidences g localCross).card +
          (fanoAffineJointRightActiveOrderedIncidences g localCross).card +
            (fanoAffineJointLeftConstantOrderedIncidences g localCross).card +
              (fanoAffineJointRightConstantOrderedIncidences g localCross).card : ℕ) / 63 := by
  calc
    ((fanoAffineJointScalarPaidMajorantIncidences g localCross).card : ℝ) / 63 ≤
        ((fanoAffineJointFarOrderedIncidences g localCross).card +
          (fanoAffineJointLeftActiveOrderedIncidences g localCross).card +
            (fanoAffineJointRightActiveOrderedIncidences g localCross).card +
              (fanoAffineJointLeftConstantOrderedIncidences g localCross).card +
                (fanoAffineJointRightConstantOrderedIncidences g localCross).card : ℕ) / 63 :=
      normalizedCard_fanoAffineJointScalarPaidMajorantIncidences_le_eventSum
        g localCross
    _ = fanoAffineJointFarOverlapPairRate g localCross +
        ((fanoAffineJointLeftActiveOrderedIncidences g localCross).card +
          (fanoAffineJointRightActiveOrderedIncidences g localCross).card +
            (fanoAffineJointLeftConstantOrderedIncidences g localCross).card +
              (fanoAffineJointRightConstantOrderedIncidences g localCross).card : ℕ) / 63 := by
      rw [fanoAffineJointFarOverlapPairRate_eq_normalizedCard]
      push_cast
      ring

/-- If all planes of the column component of `root` store the column direction `v`, the
component-paste mismatch count is at most twice the sum of the sizes of the five far, active and
constant endpoint events. -/
theorem card_fanoAffineJointColumnComponentPasteMismatches_le_globalEventSum
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3) (v : NonzeroVector q)
    (hdirection : ∀ n ∈ fanoAffineJointColumnComponent g localCross root,
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v) :
    (fanoPlanePatchPasteMismatches
        (fanoAffineJointColumnComponent g localCross root) root
        (fun n ↦ fanoAffineJointSelectedColumnPatch g localCross n v)).card ≤
      2 * ((fanoAffineJointFarOrderedIncidences g localCross).card +
        (fanoAffineJointLeftActiveOrderedIncidences g localCross).card +
          (fanoAffineJointRightActiveOrderedIncidences g localCross).card +
            (fanoAffineJointLeftConstantOrderedIncidences g localCross).card +
              (fanoAffineJointRightConstantOrderedIncidences g localCross).card) := by
  let component := fanoAffineJointColumnComponent g localCross root
  let paid := fanoAffineJointScalarPaidPlanePairs g localCross component
  let majorant := fanoAffineJointScalarPaidMajorantIncidences g localCross
  let eventSum :=
    (fanoAffineJointFarOrderedIncidences g localCross).card +
      (fanoAffineJointLeftActiveOrderedIncidences g localCross).card +
        (fanoAffineJointRightActiveOrderedIncidences g localCross).card +
          (fanoAffineJointLeftConstantOrderedIncidences g localCross).card +
            (fanoAffineJointRightConstantOrderedIncidences g localCross).card
  have hpaste :
      (fanoPlanePatchPasteMismatches component root
          (fun n ↦ fanoAffineJointSelectedColumnPatch g localCross n v)).card ≤
        2 * paid.card :=
    card_fanoAffineJointColumnComponentPasteMismatches_le_paidPairs
      g localCross root v hdirection
  have hpaid : paid.card ≤ majorant.card :=
    card_fanoAffineJointScalarPaidPlanePairs_le_majorantIncidences
      g localCross component
  have hmajorant : majorant.card ≤ eventSum :=
    card_fanoAffineJointScalarPaidMajorantIncidences_le_eventSum g localCross
  dsimp only [component, paid, majorant, eventSum] at hpaste hpaid hmajorant ⊢
  omega

end
end Grassmann.BilinearForms
