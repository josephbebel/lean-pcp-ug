import Grassmann.BilinearForms.Fano.AffineColumn.ScalarReindex

/-!
# Event split for affine Fano component-paste disagreements

Two fixed selected column patches agree on the common scalar line of a close adjacency edge.
Hence a scalar disagreement between them at the common point of two distinct planes satisfies
`FanoAffineJointScalarPairPaid`: the overlap is far (Hamming distance at least `1 / 2`), or one
endpoint incidence is active, or one is inactive with constant overlap. These are the events
whose rates are already bounded, which is what "paid" refers to in the names here.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- On a close affine column adjacency edge between distinct planes `n` and `m`, the two fixed
selected column patches (for the stored direction `v` of `n`) agree at both points `b • x` of the
scalar line through the common point `x`. -/
theorem selectedColumnPatches_eq_on_pairLine_of_adjacency
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n m : NonzeroVector 3) (hnm : n ≠ m) (v : NonzeroVector q)
    (hnDirection :
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v)
    (hadjacent : FanoAffineJointColumnAdjacency g localCross n m) (b : F2) :
    fanoAffineJointSelectedColumnPatch g localCross n v
        (fanoPlanePairLinePointLeft n m hnm b) =
      fanoAffineJointSelectedColumnPatch g localCross m v
        (fanoPlanePairLinePointRight n m hnm b) := by
  obtain ⟨x, hxn, hxm, w, hnDirectionW, _, hagree⟩ :=
    exists_agreeingSelectedColumnPatches_of_FanoAffineJointColumnAdjacency
      g localCross hadjacent
  have hwv : w = v := by
    apply Option.some.inj
    exact hnDirectionW.symm.trans hnDirection
  subst w
  have hx : x = fanoPlaneCommonPoint n m hnm :=
    eq_fanoPlaneCommonPoint_of_mem n m x hnm hxn hxm
  have hxval : x.1 = (fanoPlaneCommonPoint n m hnm).1 :=
    congrArg Subtype.val hx
  have hleft :
      fanoPlanePointScalar n ⟨x, hxn⟩ b =
        fanoPlanePairLinePointLeft n m hnm b := by
    apply Subtype.ext
    change b • x.1 = b • (fanoPlaneCommonPoint n m hnm).1
    rw [hxval]
  have hright :
      fanoPlanePointScalar m ⟨x, hxm⟩ b =
        fanoPlanePairLinePointRight n m hnm b := by
    apply Subtype.ext
    change b • x.1 = b • (fanoPlaneCommonPoint n m hnm).1
    rw [hxval]
  have hagreeAtB := hagree b
  rw [hleft, hright] at hagreeAtB
  exact hagreeAtB

/-- The paid alternatives for distinct selected planes `n`, `m` at their common point: the overlap
sketches are at Hamming distance at least `1 / 2`, or one endpoint incidence is active, or one
endpoint incidence is inactive with constant overlap sketch. -/
def FanoAffineJointScalarPairPaid {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n m : NonzeroVector 3) (hnm : n ≠ m) : Prop :=
  let x := fanoPlaneCommonPoint n m hnm
  let xn : FanoPlanesThroughPoint x :=
    ⟨n, fanoPlaneCommonPoint_mem_left n m hnm⟩
  let xm : FanoPlanesThroughPoint x :=
    ⟨m, fanoPlaneCommonPoint_mem_right n m hnm⟩
  (1 : ℝ) / 2 ≤ hammingDistance
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x xn)
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x xm) ∨
    (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
      (fanoPlanePointCoordinate n ⟨x, xn.2⟩) ∨
    (fanoAffineJointSelectedPlaneCross g localCross m).AffineRowLineActive
      (fanoPlanePointCoordinate m ⟨x, xm.2⟩) ∨
    (¬(fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
          (fanoPlanePointCoordinate n ⟨x, xn.2⟩) ∧
      IsConstantRowSketch
        (fanoLocalLabelAtPoint
          (fanoAffineJointSelectedOverlapFamily g localCross) x xn)) ∨
    (¬(fanoAffineJointSelectedPlaneCross g localCross m).AffineRowLineActive
          (fanoPlanePointCoordinate m ⟨x, xm.2⟩) ∧
      IsConstantRowSketch
        (fanoLocalLabelAtPoint
          (fanoAffineJointSelectedOverlapFamily g localCross) x xm))

/-- A scalar disagreement of the fixed selected column patches at the common scalar line of two
distinct planes implies `FanoAffineJointScalarPairPaid`. -/
theorem scalarPairPaid_of_selectedColumnPatch_disagreement
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n m : NonzeroVector 3) (hnm : n ≠ m) (v : NonzeroVector q)
    (hnDirection :
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v)
    (b : F2)
    (hdisagree :
      fanoAffineJointSelectedColumnPatch g localCross m v
          (fanoPlanePairLinePointRight n m hnm b) ≠
        fanoAffineJointSelectedColumnPatch g localCross n v
          (fanoPlanePairLinePointLeft n m hnm b)) :
    FanoAffineJointScalarPairPaid g localCross n m hnm := by
  let x := fanoPlaneCommonPoint n m hnm
  let xn : FanoPlanesThroughPoint x :=
    ⟨n, fanoPlaneCommonPoint_mem_left n m hnm⟩
  let xm : FanoPlanesThroughPoint x :=
    ⟨m, fanoPlaneCommonPoint_mem_right n m hnm⟩
  unfold FanoAffineJointScalarPairPaid
  dsimp only
  by_cases hnActive :
      (fanoAffineJointSelectedPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n ⟨x, xn.2⟩)
  · exact Or.inr (Or.inl hnActive)
  by_cases hmActive :
      (fanoAffineJointSelectedPlaneCross g localCross m).AffineRowLineActive
        (fanoPlanePointCoordinate m ⟨x, xm.2⟩)
  · exact Or.inr (Or.inr (Or.inl hmActive))
  by_cases hnConstant : IsConstantRowSketch
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x xn)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hnActive, hnConstant⟩)))
  by_cases hmConstant : IsConstantRowSketch
      (fanoLocalLabelAtPoint
        (fanoAffineJointSelectedOverlapFamily g localCross) x xm)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hmActive, hmConstant⟩)))
  apply Or.inl
  by_contra hfar
  have hadjacent : FanoAffineJointColumnAdjacency g localCross n m := by
    exact ⟨x, xn.2, xm.2, hnActive, hmActive, hnConstant, hmConstant,
      lt_of_not_ge hfar⟩
  have hagree := selectedColumnPatches_eq_on_pairLine_of_adjacency
    g localCross n m hnm v hnDirection hadjacent b
  exact hdisagree hagree.symm

end
end Grassmann.BilinearForms
