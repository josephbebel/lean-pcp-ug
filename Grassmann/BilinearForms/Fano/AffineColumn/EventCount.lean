import Grassmann.BilinearForms.Fano.AffineColumn.EventSplit

/-!
# Cardinality bound for paid affine component-paste events

For a component whose planes share one stored column direction, every scalar patch disagreement
lies in the paid event (far overlap, active incidence, or inactive constant incidence) of its
ordered plane pair, times the two scalars of `F2`. Hence the number of paste mismatches is at
most twice the number of paid ordered plane pairs
(`card_fanoAffineJointColumnComponentPasteMismatches_le_paidPairs`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- Ordered pairs of distinct component planes satisfying `FanoAffineJointScalarPairPaid` at their
common Fano point. -/
def fanoAffineJointScalarPaidPlanePairs {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (component : Finset (NonzeroVector 3)) :
    Finset (NonzeroVector 3 × NonzeroVector 3) :=
  Finset.univ.filter fun pair ↦
    pair.1 ∈ component ∧ pair.2 ∈ component ∧
      ∃ hnm : pair.1 ≠ pair.2,
        FanoAffineJointScalarPairPaid g localCross pair.1 pair.2 hnm

/-- The paid ordered component-plane pairs, each paired with a scalar `b : F2`. -/
def fanoAffineJointScalarPaidPairs {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (component : Finset (NonzeroVector 3)) :
    Finset ((NonzeroVector 3 × NonzeroVector 3) × F2) :=
  fanoAffineJointScalarPaidPlanePairs g localCross component ×ˢ Finset.univ

/-- The scalar-paid event has twice as many elements as the paid ordered plane-pair event. -/
theorem card_fanoAffineJointScalarPaidPairs {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (component : Finset (NonzeroVector 3)) :
    (fanoAffineJointScalarPaidPairs g localCross component).card =
      2 * (fanoAffineJointScalarPaidPlanePairs g localCross component).card := by
  rw [fanoAffineJointScalarPaidPairs, Finset.card_product]
  norm_num
  omega

/-- Scalar disagreements of fixed selected column patches are contained in
the two scalar copies of the paid ordered-plane-pair event. -/
theorem fanoAffineJointSelectedScalarDisagreements_subset_paidPairs
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (component : Finset (NonzeroVector 3)) (v : NonzeroVector q)
    (hdirection : ∀ n ∈ component,
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v) :
    fanoPlanePatchPairScalarDisagreements component
        (fun n ↦ fanoAffineJointSelectedColumnPatch g localCross n v) ⊆
      fanoAffineJointScalarPaidPairs g localCross component := by
  intro index hindex
  simp only [fanoPlanePatchPairScalarDisagreements, Finset.mem_filter,
    Finset.mem_univ, true_and] at hindex
  obtain ⟨hnComponent, hmComponent, hnm, hdisagree⟩ := hindex
  simp only [fanoAffineJointScalarPaidPairs, Finset.mem_product,
    fanoAffineJointScalarPaidPlanePairs, Finset.mem_filter, Finset.mem_univ,
    true_and]
  exact ⟨⟨hnComponent, hmComponent, hnm,
    scalarPairPaid_of_selectedColumnPatch_disagreement
      g localCross index.1.1 index.1.2 hnm v
        (hdirection index.1.1 hnComponent) index.2 hdisagree⟩, trivial⟩

/-- The fixed selected scalar-disagreement count is at most twice the paid
ordered-plane-pair count. -/
theorem card_fanoAffineJointSelectedScalarDisagreements_le_paidPairs
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (component : Finset (NonzeroVector 3)) (v : NonzeroVector q)
    (hdirection : ∀ n ∈ component,
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v) :
    (fanoPlanePatchPairScalarDisagreements component
        (fun n ↦ fanoAffineJointSelectedColumnPatch g localCross n v)).card ≤
      2 * (fanoAffineJointScalarPaidPlanePairs g localCross component).card := by
  calc
    (fanoPlanePatchPairScalarDisagreements component
        (fun n ↦ fanoAffineJointSelectedColumnPatch g localCross n v)).card ≤
        (fanoAffineJointScalarPaidPairs g localCross component).card :=
      Finset.card_le_card
        (fanoAffineJointSelectedScalarDisagreements_subset_paidPairs
          g localCross component v hdirection)
    _ = 2 * (fanoAffineJointScalarPaidPlanePairs g localCross component).card :=
      card_fanoAffineJointScalarPaidPairs g localCross component

/-- If all planes of the column component of `root` store the column direction `v`, the number of
plane-point mismatches of the component paste is at most twice the number of paid ordered plane
pairs. -/
theorem card_fanoAffineJointColumnComponentPasteMismatches_le_paidPairs
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (root : NonzeroVector 3) (v : NonzeroVector q)
    (hdirection : ∀ n ∈ fanoAffineJointColumnComponent g localCross root,
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v) :
    (fanoPlanePatchPasteMismatches
        (fanoAffineJointColumnComponent g localCross root) root
        (fun n ↦ fanoAffineJointSelectedColumnPatch g localCross n v)).card ≤
      2 * (fanoAffineJointScalarPaidPlanePairs g localCross
        (fanoAffineJointColumnComponent g localCross root)).card := by
  let component := fanoAffineJointColumnComponent g localCross root
  let patch := fun n ↦ fanoAffineJointSelectedColumnPatch g localCross n v
  calc
    (fanoPlanePatchPasteMismatches component root patch).card ≤
        (fanoPlanePatchPairDisagreements component patch).card :=
      card_fanoPlanePatchPasteMismatches_le_pairDisagreements component root patch
    _ ≤ (fanoPlanePatchPairScalarDisagreements component patch).card :=
      card_fanoPlanePatchPairDisagreements_le_scalarDisagreements component patch
    _ ≤ 2 * (fanoAffineJointScalarPaidPlanePairs g localCross component).card :=
      card_fanoAffineJointSelectedScalarDisagreements_le_paidPairs
        g localCross component v hdirection

end
end Grassmann.BilinearForms
