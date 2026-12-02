import Grassmann.BilinearForms.Fano.SemanticNormalization
import Grassmann.BilinearForms.Fano.Affine.ActiveRowPattern

/-!
# Semantic active-row patterns on selected affine Fano planes

On each Fano plane the selected local cross is replaced by its semantic row normal form
(`Cross.semanticRowNormalize`). This preserves every function value but removes the row
direction whenever the function also has a rowless generalized-cross presentation. The
resulting semantic active points of a plane are either empty (rowless) or all points but one
(`fanoAffineJointSemanticActivePoints_exact_pattern`), so each plane's pattern is encoded by an
optional omitted point (`fanoAffineJointSemanticOmittedPoint?`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The semantically row-normalized cross selected on one Fano plane. -/
def fanoAffineJointSemanticPlaneCross
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Cross 2 q :=
  (fanoAffineJointSelectedPlaneCross g localCross n).semanticRowNormalize

/-- Semantic normalization does not alter any selected-plane prediction. -/
@[simp] theorem fanoAffineJointSemanticPlaneCross_apply
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (T : MatrixSpace 2 q) :
    fanoAffineJointSemanticPlaneCross g localCross n T =
      fanoAffineJointSelectedPlaneCross g localCross n T := by
  exact Cross.semanticRowNormalize_apply _ T

/-- The overlap-line sketch furnished by the semantic normal form. -/
def fanoAffineJointSemanticPlaneOverlapSketch
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) : FanoRowSketch q :=
  fun z ↦ fanoAffineJointSemanticPlaneCross g localCross n
    (fanoAffineJointSelectedPlaneCoordinate g localCross n +
      outerProduct (fanoPlanePointCoordinate n x).1 z)

/-- Semantic normalization leaves every selected overlap sketch unchanged. -/
@[simp] theorem fanoAffineJointSemanticPlaneOverlapSketch_eq_selected
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    fanoAffineJointSemanticPlaneOverlapSketch g localCross n x =
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n x := by
  funext z
  exact fanoAffineJointSemanticPlaneCross_apply g localCross n _

/-- Active incidences of the semantic row normal form on one selected plane. -/
def fanoAffineJointSemanticActivePoints
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Finset (FanoPlanePoint n) :=
  Finset.univ.filter (fun x ↦
    (fanoAffineJointSemanticPlaneCross g localCross n).AffineRowLineActive
      (fanoPlanePointCoordinate n x))

/-- Plane-first density of semantically essential active incidences. -/
def fanoAffineJointSemanticActiveIncidenceRate
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    ((fanoAffineJointSemanticActivePoints g localCross n).card : ℝ) / 3)

/-- If the semantic normal form is rowless, it has no active Fano incidence. -/
theorem fanoAffineJointSemanticActivePoints_eq_empty_of_rowDirection_eq_none
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3)
    (hrow : (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none) :
    fanoAffineJointSemanticActivePoints g localCross n = ∅ := by
  ext x
  constructor
  · intro hx
    have hactive := (Finset.mem_filter.mp hx).2
    rcases hactive with ⟨u, hu, _⟩
    rw [hrow] at hu
    cases hu
  · simp

/-- If the semantic normal form retains row normal `u`, its active set is the
complement of the perpendicular Fano point. -/
theorem fanoAffineJointSemanticActivePoints_eq_erase_perpendicular
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (u : NonzeroVector 2)
    (hrow : (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? =
      some u) :
    fanoAffineJointSemanticActivePoints g localCross n =
      Finset.univ.erase
        (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u)) := by
  ext x
  rw [Finset.mem_erase]
  simp only [fanoAffineJointSemanticActivePoints, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [Cross.affineRowLineActive_iff_ne_perpendicular_of_rowDirection
    (hrow := hrow)]
  constructor
  · intro hcoordinate
    refine ⟨?_, trivial⟩
    intro hx
    apply hcoordinate
    rw [hx]
    exact (fanoPlanePointCoordinateEquiv n).left_inv
      (perpendicularTwoVector u)
  · rintro ⟨hx, _⟩ hcoordinate
    apply hx
    calc
      x = fanoPlanePointCoordinateEquiv n
          (fanoPlanePointCoordinate n x) :=
        ((fanoPlanePointCoordinateEquiv n).right_inv x).symm
      _ = fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u) := by
        rw [hcoordinate]

/-- Exact semantic active-pattern dichotomy: a selected plane is rowless, or
its active set is the complement of one point and its surviving row direction
cannot be removed by changing to an extensionally equal cross presentation. -/
theorem fanoAffineJointSemanticActivePoints_exact_pattern
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    (fanoAffineJointSemanticActivePoints g localCross n = ∅ ∧
        (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none) ∨
      ∃ u : NonzeroVector 2,
        (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = some u ∧
        fanoAffineJointSemanticActivePoints g localCross n =
          Finset.univ.erase
            (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u)) ∧
        ¬∃ H : Cross 2 q,
          Cross.IsRowlessPresentationOf
            (fanoAffineJointSelectedPlaneCross g localCross n) H := by
  cases hrow : (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? with
  | none =>
      left
      exact ⟨fanoAffineJointSemanticActivePoints_eq_empty_of_rowDirection_eq_none
        g localCross n hrow, rfl⟩
  | some u =>
      right
      refine ⟨u, rfl,
        fanoAffineJointSemanticActivePoints_eq_erase_perpendicular
          g localCross n u hrow, ?_⟩
      exact Cross.not_exists_rowlessPresentation_of_semanticRowDirection
        (fanoAffineJointSelectedPlaneCross g localCross n) u hrow

/-- The omitted point of a semantic local row pattern, with `none` denoting
the rowless empty pattern. -/
def fanoAffineJointSemanticOmittedPoint?
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Option (FanoPlanePoint n) :=
  match (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? with
  | none => none
  | some u =>
      some (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u))

/-- A point is semantically active exactly when the plane has an omitted point and `x` is not
it; a rowless plane has no active points. -/
theorem mem_fanoAffineJointSemanticActivePoints_iff_omittedPoint
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    x ∈ fanoAffineJointSemanticActivePoints g localCross n ↔
      match fanoAffineJointSemanticOmittedPoint? g localCross n with
      | none => False
      | some y => x ≠ y := by
  cases hrow : (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? with
  | none =>
      rw [fanoAffineJointSemanticActivePoints_eq_empty_of_rowDirection_eq_none
        g localCross n hrow]
      simp [fanoAffineJointSemanticOmittedPoint?, hrow]
  | some u =>
      rw [fanoAffineJointSemanticActivePoints_eq_erase_perpendicular
        g localCross n u hrow]
      simp [fanoAffineJointSemanticOmittedPoint?, hrow]

/-- Every semantic local row pattern has zero active points (rowless) or exactly two (with a row
direction). -/
theorem card_fanoAffineJointSemanticActivePoints_eq_zero_or_two
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    (fanoAffineJointSemanticActivePoints g localCross n).card = 0 ∨
      (fanoAffineJointSemanticActivePoints g localCross n).card = 2 := by
  rcases fanoAffineJointSemanticActivePoints_exact_pattern g localCross n with
      ⟨hempty, _⟩ | ⟨u, _hrow, hactive, _hessential⟩
  · left
    rw [hempty]
    exact Finset.card_empty
  · right
    rw [hactive, Finset.card_erase_of_mem (Finset.mem_univ _)]
    rw [Finset.card_univ, card_fanoPlanePoint]

/-- Semantic normalization can remove raw active incidences but cannot create
new ones. -/
theorem fanoAffineJointSemanticActivePoints_subset_activePoints
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) :
    fanoAffineJointSemanticActivePoints g localCross n ⊆
      fanoAffineJointActivePoints g localCross n := by
  classical
  by_cases hrowless : ∃ H : Cross 2 q,
      Cross.IsRowlessPresentationOf
        (fanoAffineJointSelectedPlaneCross g localCross n) H
  · have hnone :
        (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none :=
      Cross.semanticRowNormalize_rowDirection?_eq_none_of_exists _ hrowless
    rw [fanoAffineJointSemanticActivePoints_eq_empty_of_rowDirection_eq_none
      g localCross n hnone]
    exact Finset.empty_subset _
  · have hcross : fanoAffineJointSemanticPlaneCross g localCross n =
        fanoAffineJointSelectedPlaneCross g localCross n := by
      unfold fanoAffineJointSemanticPlaneCross Cross.semanticRowNormalize
      rw [dite_eq_right hrowless]
    intro x hx
    simp only [fanoAffineJointSemanticActivePoints, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx
    rw [hcross] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩

/-- Every semantically inactive selected overlap is constant or is a parity profile in the
column direction stored by the semantic normal form. The profile is that of the original
selected overlap sketch, since normalization preserves function values. -/
theorem fanoAffineJointSelectedPlaneOverlap_semanticInactiveClassification
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n)
    (hinactive :
      ¬(fanoAffineJointSemanticPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n x)) :
    IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) ∨
      (fanoAffineJointSemanticPlaneCross g localCross n).IsStoredColumnParityRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) := by
  have hclassification :=
    Cross.affineRowLineRestriction_constant_or_storedColumnParity_of_not_active
      (fanoAffineJointSemanticPlaneCross g localCross n)
      (fanoAffineJointSelectedPlaneCoordinate g localCross n)
      (fanoPlanePointCoordinate n x) hinactive
  have hoverlap :
      fanoAffineJointSemanticPlaneOverlapSketch g localCross n x =
        (fanoAffineJointSemanticPlaneCross g localCross n).affineRowLineRestriction
          (fanoAffineJointSelectedPlaneCoordinate g localCross n)
          (fanoPlanePointCoordinate n x) := by
    rfl
  rw [← fanoAffineJointSemanticPlaneOverlapSketch_eq_selected]
  rw [hoverlap]
  exact hclassification

end
end Grassmann.BilinearForms
