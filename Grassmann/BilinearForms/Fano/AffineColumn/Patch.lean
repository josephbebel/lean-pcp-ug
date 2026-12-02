import Grassmann.BilinearForms.Fano.AffineColumn.Boundary

/-!
# Ambient affine-plane coordinates for selected column branches

The column branch of a selected `Cross 2 q` (`Cross.columnBranchFunction`) is a function of
local two-row coordinates. This file transports it to a patch on the corresponding Fano plane
inside `F₂³` (`fanoAffineJointSelectedColumnPatch`). On a close column adjacency edge, the two
transported patches agree on the scalar line through the common point
(`exists_agreeingSelectedColumnPatches_of_FanoAffineJointColumnAdjacency`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Local coordinate used by a selected column branch at an offset in one
ambient Fano plane.  The selected plane coordinate contributes the translation
`columnReadout X v`. -/
def fanoAffineColumnPatchCoordinate {q : ℕ}
    (n : NonzeroVector 3) (X : MatrixSpace 2 q) (v : NonzeroVector q)
    (y : fanoPlane n) : Fin 2 → F2 :=
  (fanoPlaneCoordinateEquiv n).symm
    (y + fanoPlaneCoordinateEquiv n (columnReadout X v.1))

/-- Transport a local Boolean column branch to one ambient Fano-plane patch. -/
def fanoAffineColumnPatch {q : ℕ}
    (n : NonzeroVector 3) (X : MatrixSpace 2 q) (v : NonzeroVector q)
    (psi : (Fin 2 → F2) → Sign) : fanoPlane n → Sign :=
  fun y ↦ psi (fanoAffineColumnPatchCoordinate n X v y)

/-- Scalar multiples of an incident Fano point, regarded inside its plane. -/
def fanoPlanePointScalar (n : NonzeroVector 3) (x : FanoPlanePoint n)
    (b : F2) : fanoPlane n :=
  b • (⟨x.1.1, x.2⟩ : fanoPlane n)

/-- On the line through a Fano point, ambient patch coordinates are exactly
the translated local line coordinates. -/
theorem fanoAffineColumnPatchCoordinate_pointScalar {q : ℕ}
    (n : NonzeroVector 3) (x : FanoPlanePoint n)
    (X : MatrixSpace 2 q) (v : NonzeroVector q) (b : F2) :
    fanoAffineColumnPatchCoordinate n X v (fanoPlanePointScalar n x b) =
      columnReadout X v.1 + b • (fanoPlanePointCoordinate n x).1 := by
  apply (fanoPlaneCoordinateEquiv n).injective
  simp [fanoAffineColumnPatchCoordinate, fanoPlanePointScalar,
    fanoPlanePointCoordinate, add_comm]

/-- Evaluation of an ambient column patch on a common Fano line. -/
theorem fanoAffineColumnPatch_pointScalar {q : ℕ}
    (n : NonzeroVector 3) (x : FanoPlanePoint n)
    (X : MatrixSpace 2 q) (v : NonzeroVector q)
    (psi : (Fin 2 → F2) → Sign) (b : F2) :
    fanoAffineColumnPatch n X v psi (fanoPlanePointScalar n x b) =
      psi (columnReadout X v.1 + b • (fanoPlanePointCoordinate n x).1) := by
  unfold fanoAffineColumnPatch
  rw [fanoAffineColumnPatchCoordinate_pointScalar]

/-- The Boolean column branch of a column or mixed cross. For a row cross, which has no column
direction, it is the constant `1`. -/
def Cross.columnBranchFunction {p q : ℕ} :
    Cross p q → (Fin p → F2) → Sign
  | Cross.rowSketch _ _ => fun _ ↦ ⟨1, Or.inr rfl⟩
  | Cross.columnSketch _ psi => psi
  | Cross.mixedCross _ _ _ _ _ _ psi => psi

/-- If a cross stores column direction `v`, then on an inactive line with nonconstant
restriction it is evaluated by its column branch at the translated local line point
`columnReadout X v + (z ⬝ v) • d`. -/
theorem Cross.columnBranchFunction_lineRepresentation {q : ℕ}
    (G : Cross 2 q) (X : MatrixSpace 2 q) (d : NonzeroVector 2)
    (v : NonzeroVector q) (hdirection : G.columnDirection? = some v)
    (hinactive : ¬G.AffineRowLineActive d)
    (hnonconstant : ¬IsConstantRowSketch (G.affineRowLineRestriction X d)) :
    ∀ z, G.affineRowLineRestriction X d z =
      G.columnBranchFunction
        (columnReadout X v.1 + (dotProduct z v.1) • d.1) := by
  cases G with
  | rowSketch u phi =>
      simp [Cross.columnDirection?] at hdirection
  | columnSketch w psi =>
      by_cases hw : w = 0
      · simp [Cross.columnDirection?, hw] at hdirection
      · have hwv : w = v.1 := by
          have hsubtype : (⟨w, hw⟩ : NonzeroVector q) = v := by
            exact Option.some.inj (by simpa [Cross.columnDirection?, hw] using hdirection)
          exact congrArg Subtype.val hsubtype
        intro z
        simp [Cross.affineRowLineRestriction, Cross.columnBranchFunction, columnReadout_add,
          columnReadout_outerProduct, hwv]
        congr 1
  | mixedCross u w hu hw sigma phi psi =>
      have hwv : w = v.1 := by
        have hsubtype : (⟨w, hw⟩ : NonzeroVector q) = v := by
          exact Option.some.inj (by simpa [Cross.columnDirection?] using hdirection)
        exact congrArg Subtype.val hsubtype
      have hpair : dotProduct u d.1 = 0 := by
        rcases f2_eq_zero_or_one (dotProduct u d.1) with hzero | hone
        · exact hzero
        · exact False.elim (hinactive ⟨⟨u, hu⟩, rfl, hone⟩)
      have hbranch : dotProduct w (rowReadout u X) ≠ sigma := by
        intro hrowBranch
        apply hnonconstant
        refine ⟨phi (rowReadout u X), ?_⟩
        intro z
        have hrow : rowReadout u (X + outerProduct d.1 z) = rowReadout u X := by
          rw [rowReadout_add, rowReadout_outerProduct, hpair]
          ext j
          simp
        unfold Cross.affineRowLineRestriction
        rw [Cross.mixedCross_apply_of_branch_eq]
        · exact congrArg phi hrow
        · rw [hrow]
          exact hrowBranch
      intro z
      unfold Cross.affineRowLineRestriction
      have hrow : rowReadout u (X + outerProduct d.1 z) = rowReadout u X := by
        rw [rowReadout_add, rowReadout_outerProduct, hpair]
        ext j
        simp
      rw [Cross.mixedCross_apply_of_branch_ne]
      · rw [columnReadout_add, columnReadout_outerProduct]
        change psi (columnReadout X w + fun i ↦ dotProduct z w * d.1 i) =
          psi (columnReadout X v.1 + (dotProduct z v.1) • d.1)
        rw [hwv]
        congr 1
      · rw [hrow]
        exact hbranch

/-- Existential form of `Cross.columnBranchFunction_lineRepresentation`. -/
theorem Cross.exists_columnBranch_lineRepresentation {q : ℕ}
    (G : Cross 2 q) (X : MatrixSpace 2 q) (d : NonzeroVector 2)
    (v : NonzeroVector q) (hdirection : G.columnDirection? = some v)
    (hinactive : ¬G.AffineRowLineActive d)
    (hnonconstant : ¬IsConstantRowSketch (G.affineRowLineRestriction X d)) :
    ∃ psi : (Fin 2 → F2) → Sign, ∀ z,
      G.affineRowLineRestriction X d z =
        psi (columnReadout X v.1 + (dotProduct z v.1) • d.1) := by
  exact ⟨G.columnBranchFunction,
    G.columnBranchFunction_lineRepresentation X d v hdirection hinactive hnonconstant⟩

/-- The ambient Fano-plane patch of the selected cross on plane `n`: its column branch, transported
with column direction `v` and the selected plane coordinate. -/
def fanoAffineJointSelectedColumnPatch {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (v : NonzeroVector q) : fanoPlane n → Sign :=
  fanoAffineColumnPatch n
    (fanoAffineJointSelectedPlaneCoordinate g localCross n) v
    (fanoAffineJointSelectedPlaneCross g localCross n).columnBranchFunction

/-- On a close affine column adjacency edge between `n` and `m`, there are a common point `x` and a
common stored column direction `v` such that the selected column patches of `n` and `m` agree at
both points `b • x`. Since the patches depend only on each endpoint, this agreement composes
along a component. -/
theorem exists_agreeingSelectedColumnPatches_of_FanoAffineJointColumnAdjacency
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    {n m : NonzeroVector 3}
    (h : FanoAffineJointColumnAdjacency g localCross n m) :
    ∃ (x : NonzeroVector 3) (hn : x.1 ∈ fanoPlane n) (hm : x.1 ∈ fanoPlane m)
        (v : NonzeroVector q),
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v ∧
      (fanoAffineJointSelectedPlaneCross g localCross m).columnDirection? = some v ∧
      ∀ b : F2,
        fanoAffineJointSelectedColumnPatch g localCross n v
            (fanoPlanePointScalar n (⟨x, hn⟩ : FanoPlanePoint n) b) =
          fanoAffineJointSelectedColumnPatch g localCross m v
            (fanoPlanePointScalar m (⟨x, hm⟩ : FanoPlanePoint m) b) := by
  obtain ⟨x, hn, hm, hnInactive, hmInactive, hnNonconstant,
    hmNonconstant, hclose⟩ := h
  let xn : FanoPlanePoint n := ⟨x, hn⟩
  let xm : FanoPlanePoint m := ⟨x, hm⟩
  obtain ⟨v, hnDirection⟩ :=
    (show FanoAffineJointColumnPlane g localCross n from
      ⟨⟨x, hn⟩, hnInactive, hnNonconstant⟩).exists_storedColumnDirection
        g localCross n
  have hmDirection :
      (fanoAffineJointSelectedPlaneCross g localCross m).columnDirection? = some v := by
    rw [← hnDirection]
    exact (columnDirection?_eq_of_FanoAffineJointColumnAdjacency g localCross
      ⟨x, hn, hm, hnInactive, hmInactive, hnNonconstant,
        hmNonconstant, hclose⟩).symm
  have hbranchN :=
      (fanoAffineJointSelectedPlaneCross g localCross n).columnBranchFunction_lineRepresentation
      (fanoAffineJointSelectedPlaneCoordinate g localCross n)
      (fanoPlanePointCoordinate n xn)
      v hnDirection hnInactive hnNonconstant
  have hbranchM :=
      (fanoAffineJointSelectedPlaneCross g localCross m).columnBranchFunction_lineRepresentation
      (fanoAffineJointSelectedPlaneCoordinate g localCross m)
      (fanoPlanePointCoordinate m xm)
      v hmDirection hmInactive hmNonconstant
  have hnParity :
      (fanoAffineJointSelectedPlaneCross g localCross n).IsStoredColumnParityRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n xn) := by
    exact Or.resolve_left
      (fanoAffineJointSelectedPlaneOverlap_inactiveClassification
        g localCross n xn hnInactive) hnNonconstant
  have hmParity :
      (fanoAffineJointSelectedPlaneCross g localCross m).IsStoredColumnParityRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross m xm) := by
    exact Or.resolve_left
      (fanoAffineJointSelectedPlaneOverlap_inactiveClassification
        g localCross m xm hmInactive) hmNonconstant
  have hoverlap := storedColumnParityRowSketch_eq_of_distance_lt_half
    (fanoAffineJointSelectedPlaneCross g localCross n)
    (fanoAffineJointSelectedPlaneCross g localCross m)
    (fanoAffineJointSelectedPlaneOverlapSketch g localCross n xn)
    (fanoAffineJointSelectedPlaneOverlapSketch g localCross m xm)
    hnParity hmParity hnNonconstant hmNonconstant hclose
  refine ⟨x, hn, hm, v, hnDirection, hmDirection, ?_⟩
  change ∀ b : F2,
    fanoAffineJointSelectedColumnPatch g localCross n v
        (fanoPlanePointScalar n xn b) =
      fanoAffineJointSelectedColumnPatch g localCross m v
        (fanoPlanePointScalar m xm b)
  intro b
  obtain ⟨z, hz⟩ := dotFunctional_surjective_of_ne_zero v b
  have hz' : dotProduct z v.1 = b := by
    change dotProduct v.1 z = b at hz
    simpa [dotProduct, mul_comm] using hz
  unfold fanoAffineJointSelectedColumnPatch
  rw [fanoAffineColumnPatch_pointScalar, fanoAffineColumnPatch_pointScalar]
  rw [← hz']
  rw [← hbranchN z, ← hbranchM z]
  exact congrFun hoverlap z

/-- On a close affine column adjacency edge, there are a common stored column direction `v` and
local column functions `psiN`, `psiM` whose ambient patches agree on the scalar line through a
common point. -/
theorem exists_agreeingColumnPatches_of_FanoAffineJointColumnAdjacency {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    {n m : NonzeroVector 3}
    (h : FanoAffineJointColumnAdjacency g localCross n m) :
    ∃ (x : NonzeroVector 3) (hn : x.1 ∈ fanoPlane n) (hm : x.1 ∈ fanoPlane m)
        (v : NonzeroVector q) (psiN psiM : (Fin 2 → F2) → Sign),
      (fanoAffineJointSelectedPlaneCross g localCross n).columnDirection? = some v ∧
      (fanoAffineJointSelectedPlaneCross g localCross m).columnDirection? = some v ∧
      ∀ b : F2,
        fanoAffineColumnPatch n
            (fanoAffineJointSelectedPlaneCoordinate g localCross n) v psiN
            (fanoPlanePointScalar n ⟨x, hn⟩ b) =
          fanoAffineColumnPatch m
            (fanoAffineJointSelectedPlaneCoordinate g localCross m) v psiM
            (fanoPlanePointScalar m ⟨x, hm⟩ b) := by
  obtain ⟨x, hn, hm, v, hnDirection, hmDirection, hagree⟩ :=
    exists_agreeingSelectedColumnPatches_of_FanoAffineJointColumnAdjacency
      g localCross h
  refine ⟨x, hn, hm, v,
    (fanoAffineJointSelectedPlaneCross g localCross n).columnBranchFunction,
    (fanoAffineJointSelectedPlaneCross g localCross m).columnBranchFunction,
    hnDirection, hmDirection, ?_⟩
  exact hagree

end
end Grassmann.BilinearForms
