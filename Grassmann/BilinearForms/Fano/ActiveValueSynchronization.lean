import Grassmann.HGraph.Basic
import Grassmann.BilinearForms.Fano.AffineColumn.ValueSynchronization

/-!
# Active-value synchronization for aligned affine Fano crosses

An aligned two-row generalized cross has two active row directions and one
inactive direction.  Its two active affine-line restrictions are equal unless
the inactive restriction is constant.  This is the local constructor law
consumed by the four-active-point Fano synchronization argument.
-/

noncomputable section

namespace Grassmann.BilinearForms

attribute [local instance] Classical.propDecidable

/-- For a two-row cross aligned with `u`, two active lines through the same
base carry the same Boolean sketch unless the intervening inactive line is
constant. -/
theorem Cross.activeLinePair_eq_or_inactiveLine_constant
    {q : ℕ} (G : Cross 2 q) (X : MatrixSpace 2 q)
    (u d₀ d₁ d₂ : NonzeroVector 2)
    (hrow : G.rowDirection? = some u)
    (h₀ : dotProduct u.1 d₀.1 = 0)
    (h₁ : dotProduct u.1 d₁.1 = 1)
    (h₂ : dotProduct u.1 d₂.1 = 1) :
    G.affineRowLineRestriction X d₁ =
        G.affineRowLineRestriction X d₂ ∨
      IsConstantRowSketch (G.affineRowLineRestriction X d₀) := by
  cases G with
  | rowSketch r phi =>
      by_cases hr : r = 0
      · simp [Cross.rowDirection?, hr] at hrow
      · have hru : r = u.1 := by
          have hsubtype : (⟨r, hr⟩ : NonzeroVector 2) = u := by
            exact Option.some.inj (by simpa [Cross.rowDirection?, hr] using hrow)
          exact congrArg Subtype.val hsubtype
        left
        funext z
        unfold Cross.affineRowLineRestriction
        simp only [Cross.rowSketch_apply]
        apply congrArg phi
        rw [rowReadout_add, rowReadout_add, rowReadout_outerProduct,
          rowReadout_outerProduct, hru, h₁, h₂]
  | columnSketch v psi =>
      simp [Cross.rowDirection?] at hrow
  | mixedCross r v hr hv sigma phi psi =>
      have hru : r = u.1 := by
        have hsubtype : (⟨r, hr⟩ : NonzeroVector 2) = u := by
          exact Option.some.inj hrow
        exact congrArg Subtype.val hsubtype
      by_cases hbase : dotProduct v (rowReadout r X) = sigma
      · right
        refine ⟨phi (rowReadout r X), ?_⟩
        intro z
        unfold Cross.affineRowLineRestriction
        have hreadout :
            rowReadout r (X + outerProduct d₀.1 z) = rowReadout r X := by
          rw [rowReadout_add, rowReadout_outerProduct, hru, h₀]
          ext j
          simp
        rw [Cross.mixedCross_apply_of_branch_eq]
        · exact congrArg phi hreadout
        · rw [hreadout]
          exact hbase
      · left
        funext z
        unfold Cross.affineRowLineRestriction
        have hreadout₁ :
            rowReadout r (X + outerProduct d₁.1 z) = rowReadout r X + z := by
          rw [rowReadout_add, rowReadout_outerProduct, hru, h₁]
          ext j
          simp
        have hreadout₂ :
            rowReadout r (X + outerProduct d₂.1 z) = rowReadout r X + z := by
          rw [rowReadout_add, rowReadout_outerProduct, hru, h₂]
          ext j
          simp
        by_cases hbranch : dotProduct v (rowReadout r X + z) = sigma
        · rw [Cross.mixedCross_apply_of_branch_eq]
          · rw [Cross.mixedCross_apply_of_branch_eq]
            · rw [hreadout₁, hreadout₂]
            · rw [hreadout₂]
              exact hbranch
          · rw [hreadout₁]
            exact hbranch
        · have hparity : dotProduct z v = 0 := by
            rcases f2_eq_zero_or_one (dotProduct z v) with hzero | hone
            · exact hzero
            · exfalso
              apply hbranch
              rw [dotProduct_add, dotProduct_comm v z, hone]
              have hoffset :
                  dotProduct v (rowReadout r X) = sigma + 1 :=
                (f2_eq_add_one_iff_ne _ _).mpr hbase
              rw [hoffset, add_assoc, f2_add_self, add_zero]
          rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ (by
            rw [hreadout₁]
            exact hbranch)]
          rw [Cross.mixedCross_apply_of_branch_ne _ _ _ _ _ _ _ _ (by
            rw [hreadout₂]
            exact hbranch)]
          rw [columnReadout_add, columnReadout_add,
            columnReadout_outerProduct, columnReadout_outerProduct, hparity]
          simp

/-- On one semantically row-bearing selected Fano plane, its two active
point labels agree unless the omitted point label is constant. -/
theorem fanoAffineJointSelectedActiveOverlapPair_eq_or_omittedOverlap_constant
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (u : NonzeroVector 2)
    (hrow :
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = some u)
    (x y : FanoPlanePoint n)
    (hx : x ∈ fanoAffineJointSemanticActivePoints g localCross n)
    (hy : y ∈ fanoAffineJointSemanticActivePoints g localCross n) :
    fanoAffineJointSelectedPlaneOverlapSketch g localCross n x =
        fanoAffineJointSelectedPlaneOverlapSketch g localCross n y ∨
      IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n
          (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u))) := by
  have h₀ : dotProduct u.1 (perpendicularTwoVector u).1 = 0 :=
    dotProduct_perpendicularTwoVector u
  have h₁ : dotProduct u.1 (fanoPlanePointCoordinate n x).1 = 1 := by
    rcases (Finset.mem_filter.mp hx).2 with ⟨u', hu', hpair⟩
    have hu : u' = u := Option.some.inj (hu'.symm.trans hrow)
    rwa [hu] at hpair
  have h₂ : dotProduct u.1 (fanoPlanePointCoordinate n y).1 = 1 := by
    rcases (Finset.mem_filter.mp hy).2 with ⟨u', hu', hpair⟩
    have hu : u' = u := Option.some.inj (hu'.symm.trans hrow)
    rwa [hu] at hpair
  have hlocal := Cross.activeLinePair_eq_or_inactiveLine_constant
    (fanoAffineJointSemanticPlaneCross g localCross n)
    (fanoAffineJointSelectedPlaneCoordinate g localCross n)
    u (perpendicularTwoVector u) (fanoPlanePointCoordinate n x)
    (fanoPlanePointCoordinate n y) hrow h₀ h₁ h₂
  change
    fanoAffineJointSemanticPlaneOverlapSketch g localCross n x =
        fanoAffineJointSemanticPlaneOverlapSketch g localCross n y ∨
      IsConstantRowSketch
        (Cross.affineRowLineRestriction
          (fanoAffineJointSemanticPlaneCross g localCross n)
          (fanoAffineJointSelectedPlaneCoordinate g localCross n)
          (perpendicularTwoVector u)) at hlocal
  have hcoordinate :
      fanoPlanePointCoordinate n
          (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u)) =
        perpendicularTwoVector u :=
    (fanoPlanePointCoordinateEquiv n).left_inv (perpendicularTwoVector u)
  rw [← hcoordinate] at hlocal
  change
    fanoAffineJointSemanticPlaneOverlapSketch g localCross n x =
        fanoAffineJointSemanticPlaneOverlapSketch g localCross n y ∨
      IsConstantRowSketch
        (fanoAffineJointSemanticPlaneOverlapSketch g localCross n
          (fanoPlanePointCoordinateEquiv n (perpendicularTwoVector u))) at hlocal
  simpa only [fanoAffineJointSemanticPlaneOverlapSketch_eq_selected] using hlocal

/-- For a plane carrying the restriction of an ambient normal `a`, the
exceptional inactive label in the active-pair dichotomy is precisely the
label at the common point of that plane with the kernel plane of `a`. -/
theorem fanoAffineJointSelectedActiveOverlapPair_eq_or_commonPoint_constant
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n a : NonzeroVector 3) (hna : n ≠ a)
    (hrow :
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? =
        some (fanoPlaneRestrictedRowDirection n a hna))
    (x y : FanoPlanePoint n)
    (hx : x ∈ fanoAffineJointSemanticActivePoints g localCross n)
    (hy : y ∈ fanoAffineJointSemanticActivePoints g localCross n) :
    fanoAffineJointSelectedPlaneOverlapSketch g localCross n x =
        fanoAffineJointSelectedPlaneOverlapSketch g localCross n y ∨
      IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n
          ⟨fanoPlaneCommonPoint n a hna,
            fanoPlaneCommonPoint_mem_left n a hna⟩) := by
  have hlocal :=
    fanoAffineJointSelectedActiveOverlapPair_eq_or_omittedOverlap_constant
      g localCross n (fanoPlaneRestrictedRowDirection n a hna) hrow x y hx hy
  have homitted :
      fanoPlanePointCoordinateEquiv n
          (perpendicularTwoVector (fanoPlaneRestrictedRowDirection n a hna)) =
        (⟨fanoPlaneCommonPoint n a hna,
          fanoPlaneCommonPoint_mem_left n a hna⟩ : FanoPlanePoint n) := by
    apply Subtype.ext
    exact fanoPlanePointCoordinateEquiv_perpendicular_restrictedRowDirection
      n a hna
  rwa [homitted] at hlocal

/-- A selected plane has an active-value conflict when two of its semantic
active incidences carry different Boolean overlap functions. -/
def FanoAffineJointPlaneActiveValueConflict {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Prop :=
  ∃ x y : FanoPlanePoint n,
    x ∈ fanoAffineJointSemanticActivePoints g localCross n ∧
      y ∈ fanoAffineJointSemanticActivePoints g localCross n ∧
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n x ≠
        fanoAffineJointSelectedPlaneOverlapSketch g localCross n y

/-- Under exact overlap synchronization, every active-value conflict on a
plane aligned with ambient normal `a` forces the corresponding line of the
kernel-plane anchor to be constant. -/
theorem activeValueConflict_forces_kernelAnchorLine_constant
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n a : NonzeroVector 3) (hna : n ≠ a)
    (hrow :
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? =
        some (fanoPlaneRestrictedRowDirection n a hna))
    (hconflict : FanoAffineJointPlaneActiveValueConflict g localCross n)
    (hsmall :
      126 * fanoAffineJointSelectedOverlapError g localCross <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹) :
    IsConstantRowSketch
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross a
        ⟨fanoPlaneCommonPoint n a hna,
          fanoPlaneCommonPoint_mem_right n a hna⟩) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hconflict
  rcases fanoAffineJointSelectedActiveOverlapPair_eq_or_commonPoint_constant
      g localCross n a hna hrow x y hx hy with hequal | hconstant
  · exact False.elim (hxy hequal)
  · have hoverlap :=
      fanoAffineJointSelectedPlaneOverlapSketch_eq_of_small_overlap
        g localCross hsmall (fanoPlaneCommonPoint n a hna)
        (⟨n, fanoPlaneCommonPoint_mem_left n a hna⟩ :
          FanoPlanesThroughPoint (fanoPlaneCommonPoint n a hna))
        (⟨a, fanoPlaneCommonPoint_mem_right n a hna⟩ :
          FanoPlanesThroughPoint (fanoPlaneCommonPoint n a hna))
    rw [hoverlap] at hconstant
    exact hconstant

/-! ## The constant-inactive exception is genuine -/

/-- A nonlinear active-line label used by the explicit two-row obstruction. -/
def activeValueObstructionPositiveLabel (z : Fin 2 → F2) : Sign :=
  if z 0 = 0 then f2SignSign (z 1) else ⟨1, Or.inr rfl⟩

/-- The companion nonlinear label, differing from the positive label on the
half `z 0 = 1`. -/
def activeValueObstructionNegativeLabel (z : Fin 2 → F2) : Sign :=
  if z 0 = 0 then f2SignSign (z 1) else ⟨-1, Or.inl rfl⟩

/-- A semantically row-relevant mixed cross whose inactive line is constant
but whose two active line restrictions are the two different obstruction
labels above. -/
def activeValueObstructionCross : Cross 2 2 :=
  Cross.mixedCross twoRowFirst.1 twoRowFirst.1 twoRowFirst.2 twoRowFirst.2
    0 activeValueObstructionPositiveLabel
    (fun c ↦ if c 1 = 0 then ⟨1, Or.inr rfl⟩ else ⟨-1, Or.inl rfl⟩)

/-- The obstruction cross retains the first row direction in its native
presentation. -/
@[simp] theorem activeValueObstructionCross_rowDirection :
    activeValueObstructionCross.rowDirection? = some twoRowFirst := by
  rfl

/-- Its inactive second-coordinate line through zero is constant. -/
theorem activeValueObstructionCross_inactiveLine_constant :
    IsConstantRowSketch
      (activeValueObstructionCross.affineRowLineRestriction 0 twoRowSecond) := by
  refine ⟨⟨1, Or.inr rfl⟩, ?_⟩
  intro z
  unfold activeValueObstructionCross Cross.affineRowLineRestriction
  rw [Cross.mixedCross_apply_of_branch_eq]
  · simp [activeValueObstructionPositiveLabel, rowReadout_apply, outerProduct,
      twoRowFirst, twoRowSecond]
    apply Subtype.ext
    exact Grassmann.f2Sign_zero
  · simp [rowReadout_apply, outerProduct, dotProduct, twoRowFirst, twoRowSecond]

/-- The first active line is the positive obstruction label. -/
theorem activeValueObstructionCross_firstLine :
    activeValueObstructionCross.affineRowLineRestriction 0 twoRowFirst =
      activeValueObstructionPositiveLabel := by
  funext z
  unfold activeValueObstructionCross Cross.affineRowLineRestriction
  by_cases hz : z 0 = 0
  · rw [Cross.mixedCross_apply_of_branch_eq]
    · simp [activeValueObstructionPositiveLabel, hz, rowReadout_apply,
        outerProduct, twoRowFirst]
    · simp [rowReadout_apply, outerProduct, dotProduct, twoRowFirst, hz]
  · rw [Cross.mixedCross_apply_of_branch_ne]
    · simp [activeValueObstructionPositiveLabel, hz, columnReadout_apply,
        outerProduct, twoRowFirst]
    · simp [rowReadout_apply, outerProduct, dotProduct, twoRowFirst, hz]

/-- The diagonal active line is the negative obstruction label. -/
theorem activeValueObstructionCross_diagonalLine :
    activeValueObstructionCross.affineRowLineRestriction 0 twoRowDiagonal =
      activeValueObstructionNegativeLabel := by
  funext z
  unfold activeValueObstructionCross Cross.affineRowLineRestriction
  by_cases hz : z 0 = 0
  · rw [Cross.mixedCross_apply_of_branch_eq]
    · simp [activeValueObstructionPositiveLabel, activeValueObstructionNegativeLabel,
        hz, rowReadout_apply, outerProduct, twoRowFirst, twoRowDiagonal]
    · simp [rowReadout_apply, outerProduct, dotProduct, twoRowFirst,
        twoRowDiagonal, hz]
  · rw [Cross.mixedCross_apply_of_branch_ne]
    · simp [activeValueObstructionNegativeLabel, hz, columnReadout_apply,
        outerProduct, twoRowFirst, twoRowDiagonal]
    · simp [rowReadout_apply, outerProduct, dotProduct, twoRowFirst,
        twoRowDiagonal, hz]

/-- The two active obstruction labels are genuinely different. -/
theorem activeValueObstructionPositiveLabel_ne_negativeLabel :
    activeValueObstructionPositiveLabel ≠ activeValueObstructionNegativeLabel := by
  intro h
  have hvalue := congrArg Subtype.val (congrFun h (fun _ ↦ 1))
  norm_num [activeValueObstructionPositiveLabel,
    activeValueObstructionNegativeLabel] at hvalue

/-- The positive obstruction label is nonconstant. -/
theorem activeValueObstructionPositiveLabel_not_constant :
    ¬IsConstantRowSketch activeValueObstructionPositiveLabel := by
  rintro ⟨value, hvalue⟩
  have heq := (hvalue (0 : Fin 2 → F2)).trans (hvalue twoRowSecond.1).symm
  norm_num [activeValueObstructionPositiveLabel, twoRowSecond, f2SignSign] at heq

/-- The positive obstruction label does not factor through any nonzero
binary parity. -/
theorem activeValueObstructionPositiveLabel_not_columnParity :
    ¬IsColumnParityRowSketch activeValueObstructionPositiveLabel := by
  rintro ⟨v, profile, hprofile⟩
  rcases twoRow_nonzeroVector_classification v with rfl | rfl | rfl
  · have heq :=
      (hprofile (0 : Fin 2 → F2)).trans (hprofile twoRowSecond.1).symm
    norm_num [activeValueObstructionPositiveLabel, dotProduct, twoRowFirst,
      twoRowSecond, f2SignSign] at heq
  · have heq :=
      (hprofile twoRowSecond.1).trans (hprofile twoRowDiagonal.1).symm
    have hsign := congrArg Subtype.val heq
    norm_num [activeValueObstructionPositiveLabel, dotProduct, twoRowSecond,
      twoRowDiagonal, f2SignSign] at hsign
  · have heq :=
      (hprofile twoRowSecond.1).trans (hprofile twoRowFirst.1).symm
    have hsign := congrArg Subtype.val heq
    norm_num [activeValueObstructionPositiveLabel, dotProduct, twoRowFirst,
      twoRowSecond, twoRowDiagonal, f2SignSign] at hsign

/-- The obstruction cross has no extensionally equal rowless presentation. -/
theorem activeValueObstructionCross_not_rowless :
    ¬∃ H : Cross 2 2,
      Cross.IsRowlessPresentationOf activeValueObstructionCross H := by
  rintro ⟨H, hrowless, heval⟩
  have hinactive : ¬H.AffineRowLineActive twoRowFirst := by
    rintro ⟨u, hu, hpair⟩
    rw [hrowless] at hu
    cases hu
  have hstructure :=
    H.affineRowLineRestriction_constant_or_columnParity_of_not_active
      0 twoRowFirst hinactive
  have hline :
      H.affineRowLineRestriction 0 twoRowFirst =
        activeValueObstructionPositiveLabel := by
    calc
      H.affineRowLineRestriction 0 twoRowFirst =
          activeValueObstructionCross.affineRowLineRestriction 0 twoRowFirst := by
        funext z
        exact heval _
      _ = activeValueObstructionPositiveLabel :=
        activeValueObstructionCross_firstLine
  rw [hline] at hstructure
  exact hstructure.elim activeValueObstructionPositiveLabel_not_constant
    activeValueObstructionPositiveLabel_not_columnParity

/-- The explicit constant-inactive obstruction survives semantic row
normalization, so semantic essentiality does not remove this exceptional
constructor branch. -/
theorem activeValueObstructionCross_semanticRowDirection :
    activeValueObstructionCross.semanticRowNormalize.rowDirection? =
      some twoRowFirst := by
  unfold Cross.semanticRowNormalize
  rw [dite_eq_right activeValueObstructionCross_not_rowless]
  exact activeValueObstructionCross_rowDirection

end Grassmann.BilinearForms
