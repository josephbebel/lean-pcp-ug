import Grassmann.BilinearForms.Fano.Affine.DecodedRowAssembly
import Grassmann.BilinearForms.Fano.AffineColumn.Paste

/-!
# Exact value synchronization after affine Fano row decoding

Two distinct functions `F₂^q → Sign` are at Hamming distance at least `(2 ^ q)⁻¹`. Hence
once `126` times the selected-overlap error is below `(2 ^ q)⁻¹`, the overlap bound becomes exact
agreement of the selected overlap sketches on every common Fano line
(`fanoAffineJointSelectedPlaneOverlapSketch_eq_of_small_overlap`).

## Main results

* `FanoAffineDecodedRowAlignment.exists_zeroBranchPureColumnPaste`: if the decoded row normal
  is zero, the seven selected semantic plane crosses are the affine restrictions of one ambient
  pure-column cross `Cross.columnSketch w kappa`.
* `FanoAffineDecodedRowAlignment.exists_zeroBranchPureColumnPaste_with_sliceError`: that
  ambient cross has the same selected affine-slice error as the local crosses.
* `FanoAffineDecodedRowAlignment.exists_nonzeroBranchColumnAnchor_pairwise_eq`: if the decoded
  row normal `a` is nonzero, the column extension of the plane with normal `a` agrees exactly
  with every other selected plane on their common line.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The selected affine two-row slice base for a Fano plane. -/
def fanoAffineJointSelectedSliceBase {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : MatrixSpace 3 q :=
  fanoAffineJointAmbientPoint g localCross +
    (fanoPlaneFrame n).1 *
      fanoAffineJointSelectedPlaneCoordinate g localCross n

/-- Ambient row readout commutes with lifting a two-row matrix through a
Fano-plane frame. -/
theorem rowReadout_fanoPlaneFrameMatrix_mul {q : ℕ}
    (n a : NonzeroVector 3) (Z : MatrixSpace 2 q) :
    rowReadout a.1 (fanoPlaneFrameMatrix n * Z) =
      rowReadout (fanoPlaneRestrictedRowNormal n a) Z := by
  ext j
  simp only [rowReadout_apply, Matrix.mul_apply]
  calc
    (∑ i, a.1 i * ∑ k, fanoPlaneFrameMatrix n i k * Z k j) =
        ∑ i, ∑ k, a.1 i * (fanoPlaneFrameMatrix n i k * Z k j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
    _ = ∑ k, ∑ i, a.1 i * (fanoPlaneFrameMatrix n i k * Z k j) :=
      Finset.sum_comm
    _ = ∑ k, (∑ i, a.1 i * fanoPlaneFrameMatrix n i k) * Z k j := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_assoc]

/-- On any selected Fano slice, ambient row readout is the sum of the
readout at the common ambient point and the corresponding restricted local
row readout. -/
theorem rowReadout_fanoAffineJointSelectedSlice {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n a : NonzeroVector 3) (Z : MatrixSpace 2 q) :
    rowReadout a.1
        (fanoAffineJointSelectedSliceBase g localCross n +
          (fanoPlaneFrame n).1 * Z) =
      rowReadout a.1 (fanoAffineJointAmbientPoint g localCross) +
        rowReadout (fanoPlaneRestrictedRowNormal n a)
          (fanoAffineJointSelectedPlaneCoordinate g localCross n + Z) := by
  unfold fanoAffineJointSelectedSliceBase
  rw [rowReadout_add, rowReadout_add]
  change
    rowReadout a.1 (fanoAffineJointAmbientPoint g localCross) +
          rowReadout a.1
            (fanoPlaneFrameMatrix n *
              fanoAffineJointSelectedPlaneCoordinate g localCross n) +
        rowReadout a.1 (fanoPlaneFrameMatrix n * Z) = _
  rw [rowReadout_fanoPlaneFrameMatrix_mul,
    rowReadout_fanoPlaneFrameMatrix_mul, rowReadout_add]
  rw [add_assoc]

/-- The ambient row readout with normal `a` is constant on the selected
affine slice of its own kernel plane. -/
theorem rowReadout_fanoAffineJointSelectedSlice_self {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : NonzeroVector 3) (Z : MatrixSpace 2 q) :
    rowReadout a.1
        (fanoAffineJointSelectedSliceBase g localCross a +
          (fanoPlaneFrame a).1 * Z) =
      rowReadout a.1 (fanoAffineJointAmbientPoint g localCross) := by
  unfold fanoAffineJointSelectedSliceBase
  rw [rowReadout_add, rowReadout_add]
  change
    rowReadout a.1 (fanoAffineJointAmbientPoint g localCross) +
          rowReadout a.1
            (fanoPlaneFrameMatrix a *
              fanoAffineJointSelectedPlaneCoordinate g localCross a) +
        rowReadout a.1 (fanoPlaneFrameMatrix a * Z) =
      rowReadout a.1 (fanoAffineJointAmbientPoint g localCross)
  rw [rowReadout_fanoPlaneFrameMatrix_mul,
    rowReadout_fanoPlaneFrameMatrix_mul, fanoPlaneRestrictedRowNormal_self]
  have hcoordinate :
      rowReadout (0 : Fin 2 → F2)
          (fanoAffineJointSelectedPlaneCoordinate g localCross a) = 0 := by
    ext j
    simp [rowReadout_apply]
  have hZ : rowReadout (0 : Fin 2 → F2) Z = 0 := by
    ext j
    simp [rowReadout_apply]
  rw [hcoordinate, hZ]
  simp

/-- The branch bit `w ⬝ rowReadout a T₀ + 1`, where `T₀` is the jointly selected ambient point:
the complement of the row-branch test of a mixed cross with row normal `a` at `T₀`. -/
def fanoAffineKernelComplementBranchBit {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : NonzeroVector 3) (w : Fin q → F2) : F2 :=
  dotProduct w
      (rowReadout a.1 (fanoAffineJointAmbientPoint g localCross)) + 1

/-- On the selected slice of plane `n`, the ambient branch test with bit
`fanoAffineKernelComplementBranchBit` holds exactly when the restricted local row test has
value `1`. -/
theorem fanoAffineKernelComplementBranch_iff_local_one {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n a : NonzeroVector 3) (w : Fin q → F2) (Z : MatrixSpace 2 q) :
    dotProduct w
        (rowReadout a.1
          (fanoAffineJointSelectedSliceBase g localCross n +
            (fanoPlaneFrame n).1 * Z)) =
        fanoAffineKernelComplementBranchBit g localCross a w ↔
      dotProduct w
          (rowReadout (fanoPlaneRestrictedRowNormal n a)
            (fanoAffineJointSelectedPlaneCoordinate g localCross n + Z)) = 1 := by
  rw [rowReadout_fanoAffineJointSelectedSlice, dotProduct_add]
  unfold fanoAffineKernelComplementBranchBit
  constructor
  · intro h
    apply add_left_cancel
    exact h
  · intro h
    rw [h]

/-- With branch bit `fanoAffineKernelComplementBranchBit`, an ambient mixed cross with row
normal `a` agrees with its column sketch on the whole selected slice of the plane with normal
`a`. -/
theorem mixedCross_fanoAffineJointSelectedSlice_self_eq_columnSketch
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (a : NonzeroVector 3) (w : Fin q → F2) (hw : w ≠ 0)
    (phi : (Fin q → F2) → Sign) (psi : (Fin 3 → F2) → Sign)
    (Z : MatrixSpace 2 q) :
    Cross.mixedCross a.1 w a.2 hw
        (fanoAffineKernelComplementBranchBit g localCross a w) phi psi
        (fanoAffineJointSelectedSliceBase g localCross a +
          (fanoPlaneFrame a).1 * Z) =
      Cross.columnSketch w psi
        (fanoAffineJointSelectedSliceBase g localCross a +
          (fanoPlaneFrame a).1 * Z) := by
  apply Cross.mixedCross_apply_of_branch_ne
  rw [rowReadout_fanoAffineJointSelectedSlice_self]
  unfold fanoAffineKernelComplementBranchBit
  intro h
  exact (f2_eq_add_one_iff_ne _ _).mp h rfl

/-- Translate one common-direction local column branch to a patch on its
linear ambient Fano plane, using the jointly selected ambient point as the
common origin. -/
def fanoAffineZeroBranchColumnPatch {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (w : Fin q → F2)
    (psi : NonzeroVector 3 → (Fin 2 → F2) → Sign)
    (n : NonzeroVector 3) : fanoPlane n → Sign :=
  fun y ↦
    fanoAffineColumnSketchExtension n
      (fanoAffineJointSelectedSliceBase g localCross n) w (psi n)
      (columnReadout (fanoAffineJointAmbientPoint g localCross) w + y.1)

/-- A translated plane patch evaluated on the scalar point reached by a
rank-one overlap line is exactly the corresponding selected overlap sketch. -/
theorem fanoAffineZeroBranchColumnPatch_pointScalar
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (w : Fin q → F2)
    (psi : NonzeroVector 3 → (Fin 2 → F2) → Sign)
    (hrepresentation : ∀ (n : NonzeroVector 3) (Z : MatrixSpace 2 q),
      fanoAffineJointSemanticPlaneCross g localCross n Z =
        Cross.columnSketch w (psi n) Z)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) (z : Fin q → F2) :
    fanoAffineZeroBranchColumnPatch g localCross w psi n
        (fanoPlanePointScalar n x (dotProduct z w)) =
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n x z := by
  rw [← fanoAffineColumnSketchExtension_overlap_apply
    g localCross n w (psi n) (hrepresentation n)]
  unfold fanoAffineZeroBranchColumnPatch fanoAffineJointSelectedSliceBase
  simp only [Cross.eval]
  congr 1
  rw [columnReadout_add, columnReadout_outerProduct]
  rfl

/-- If `63` times the average pairwise Fano disagreement is below `(2 ^ q)⁻¹`, every two labels
at the same Fano point are equal. -/
theorem fanoLocalLabelAtPoint_eq_of_sixty_three_mul_pairwise_lt_inv_card
    {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (hsmall :
      63 * fanoAveragePairwiseSketchDisagreement sketch <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    fanoLocalLabelAtPoint sketch x n =
      fanoLocalLabelAtPoint sketch x m := by
  apply eq_of_hammingDistance_lt_inv_card
  exact (hammingDistance_fanoLocalLabelAtPoint_le_sixty_three_mul_pairwise
    sketch x n m).trans_lt hsmall

/-- If `126` times the selected-overlap error is below `(2 ^ q)⁻¹`, every two selected plane
overlap sketches at the same Fano point are equal. -/
theorem fanoAffineJointSelectedPlaneOverlapSketch_eq_of_small_overlap
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (hsmall :
      126 * fanoAffineJointSelectedOverlapError g localCross <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x) :
    fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ =
      fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩ := by
  have hpairwise :=
    fanoAffineJointSelectedOverlapPairwiseDisagreement_le g localCross
  have hscaled :
      63 * fanoAveragePairwiseSketchDisagreement
          (fanoAffineJointSelectedOverlapFamily g localCross) <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹ := by
    have hmul :
        63 * fanoAveragePairwiseSketchDisagreement
            (fanoAffineJointSelectedOverlapFamily g localCross) ≤
          126 * fanoAffineJointSelectedOverlapError g localCross := by
      linarith
    exact hmul.trans_lt hsmall
  exact fanoLocalLabelAtPoint_eq_of_sixty_three_mul_pairwise_lt_inv_card
    (sketch := fanoAffineJointSelectedOverlapFamily g localCross)
    hscaled x n m

/-- If the decoded row normal is zero and `126` times the selected-overlap error is below
`(2 ^ q)⁻¹`, every semantic plane cross is a pure column sketch, and the seven ambient
column extensions agree exactly on every shared Fano line. -/
theorem FanoAffineDecodedRowAlignment.exists_zeroBranchColumnExtensions_pairwise_eq
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross)
    (hzero : fanoAffineJointDecodedRowNormal g localCross = 0)
    (hsmall :
      126 * fanoAffineJointSelectedOverlapError g localCross <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹) :
    ∃ (v : NonzeroVector 3 → Fin q → F2)
        (psi : NonzeroVector 3 → (Fin 2 → F2) → Sign),
      (∀ (n : NonzeroVector 3) (Z : MatrixSpace 2 q),
        fanoAffineJointSemanticPlaneCross g localCross n Z =
          Cross.columnSketch (v n) (psi n) Z) ∧
      let extensionFamily :
          (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q :=
        fun n x z ↦
          fanoAffineJointAmbientColumnExtension g localCross n (v n) (psi n)
            (fanoAffineJointAmbientPoint g localCross + outerProduct x.1.1 z)
      ∀ (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x),
        fanoLocalLabelAtPoint extensionFamily x n =
          fanoLocalLabelAtPoint extensionFamily x m := by
  obtain ⟨v, psi, hrepresentation, hpairwise⟩ :=
    halignment.exists_zeroBranchColumnExtensions_pairwise_le
      g localCross hzero
  refine ⟨v, psi, hrepresentation, ?_⟩
  let extensionFamily :
      (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q :=
    fun n x z ↦
      fanoAffineJointAmbientColumnExtension g localCross n (v n) (psi n)
        (fanoAffineJointAmbientPoint g localCross + outerProduct x.1.1 z)
  have hscaled :
      63 * fanoAveragePairwiseSketchDisagreement extensionFamily <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹ := by
    have hmul :
        63 * fanoAveragePairwiseSketchDisagreement extensionFamily ≤
          126 * fanoAffineJointSelectedOverlapError g localCross := by
      linarith
    exact hmul.trans_lt hsmall
  change ∀ (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x),
    fanoLocalLabelAtPoint extensionFamily x n =
      fanoLocalLabelAtPoint extensionFamily x m
  intro x n m
  exact @fanoLocalLabelAtPoint_eq_of_sixty_three_mul_pairwise_lt_inv_card
    q extensionFamily hscaled x n m

/-- A nonconstant overlap of a semantically rowless selected plane is a parity profile in the
column direction stored by that semantic normal form. -/
theorem semanticStoredColumnParity_of_rowless_nonconstant
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n)
    (hrowless :
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none)
    (hnonconstant :
      ¬IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x)) :
    (fanoAffineJointSemanticPlaneCross g localCross n).IsStoredColumnParityRowSketch
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) := by
  have hinactive :
      ¬(fanoAffineJointSemanticPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n x) := by
    rintro ⟨u, hu, _⟩
    rw [hrowless] at hu
    cases hu
  rcases fanoAffineJointSelectedPlaneOverlap_semanticInactiveClassification
      g localCross n x hinactive with hconstant | hstored
  · exact False.elim (hnonconstant hconstant)
  · exact hstored

/-- If all semantic plane crosses are rowless and the selected overlaps agree on every common
line, any two nonconstant incidences store the same column direction. When the two incidence
points differ, the argument goes through the Fano plane containing both points. -/
theorem exists_commonStoredColumnDirection_of_compatible_nonconstantIncidences
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (hrowless : ∀ n : NonzeroVector 3,
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none)
    (hcompatible : ∀ (x : NonzeroVector 3)
      (n m : FanoPlanesThroughPoint x),
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ =
        fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩)
    (first second : FanoIncidence)
    (hfirst : ¬IsConstantRowSketch
      (fanoAffineJointSelectedPlaneOverlapSketch
        g localCross first.1 first.2))
    (hsecond : ¬IsConstantRowSketch
      (fanoAffineJointSelectedPlaneOverlapSketch
        g localCross second.1 second.2)) :
    ∃ v : NonzeroVector q,
      (fanoAffineJointSemanticPlaneCross g localCross first.1).columnDirection? =
          some v ∧
        (fanoAffineJointSemanticPlaneCross g localCross second.1).columnDirection? =
          some v := by
  let firstSketch :=
    fanoAffineJointSelectedPlaneOverlapSketch g localCross first.1 first.2
  let secondSketch :=
    fanoAffineJointSelectedPlaneOverlapSketch g localCross second.1 second.2
  have hfirstStored := semanticStoredColumnParity_of_rowless_nonconstant
    g localCross first.1 first.2 (hrowless first.1) hfirst
  have hsecondStored := semanticStoredColumnParity_of_rowless_nonconstant
    g localCross second.1 second.2 (hrowless second.1) hsecond
  by_cases hpoints : first.2.1 = second.2.1
  · let x := first.2.1
    let firstPlane : FanoPlanesThroughPoint x := ⟨first.1, first.2.2⟩
    have hsecondMem : x.1 ∈ fanoPlane second.1 := by
      change first.2.1.1 ∈ fanoPlane second.1
      rw [hpoints]
      exact second.2.2
    let secondPlane : FanoPlanesThroughPoint x :=
      ⟨second.1, hsecondMem⟩
    have hequal : firstSketch = secondSketch := by
      have h := hcompatible x firstPlane secondPlane
      have hfirstPoint : (⟨x, firstPlane.2⟩ : FanoPlanePoint first.1) =
          first.2 := by
        apply Subtype.ext
        rfl
      have hsecondPoint : (⟨x, secondPlane.2⟩ : FanoPlanePoint second.1) =
          second.2 := by
        apply Subtype.ext
        exact hpoints
      change fanoAffineJointSelectedPlaneOverlapSketch
          g localCross first.1 ⟨x, firstPlane.2⟩ =
        fanoAffineJointSelectedPlaneOverlapSketch
          g localCross second.1 ⟨x, secondPlane.2⟩ at h
      rw [hfirstPoint, hsecondPoint] at h
      exact h
    have hclose : hammingDistance firstSketch secondSketch < (1 : ℝ) / 2 := by
      rw [hequal, hammingDistance_self]
      norm_num
    exact storedColumnDirections_eq_of_nonconstantParity_distance_lt_half
      (fanoAffineJointSemanticPlaneCross g localCross first.1)
      (fanoAffineJointSemanticPlaneCross g localCross second.1)
      firstSketch secondSketch hfirstStored hsecondStored hfirst hsecond hclose
  · let bridge : NonzeroVector 3 :=
      fanoPlaneCommonPoint first.2.1 second.2.1 hpoints
    have hfirstBridge : first.2.1.1 ∈ fanoPlane bridge := by
      change dotProduct bridge.1 first.2.1.1 = 0
      rw [dotProduct_comm]
      exact fanoPlaneCommonPoint_mem_left first.2.1 second.2.1 hpoints
    have hsecondBridge : second.2.1.1 ∈ fanoPlane bridge := by
      change dotProduct bridge.1 second.2.1.1 = 0
      rw [dotProduct_comm]
      exact fanoPlaneCommonPoint_mem_right first.2.1 second.2.1 hpoints
    let bridgeFirstPoint : FanoPlanePoint bridge :=
      ⟨first.2.1, hfirstBridge⟩
    let bridgeSecondPoint : FanoPlanePoint bridge :=
      ⟨second.2.1, hsecondBridge⟩
    let bridgeFirstSketch :=
      fanoAffineJointSelectedPlaneOverlapSketch
        g localCross bridge bridgeFirstPoint
    let bridgeSecondSketch :=
      fanoAffineJointSelectedPlaneOverlapSketch
        g localCross bridge bridgeSecondPoint
    have hfirstEqual : firstSketch = bridgeFirstSketch := by
      exact hcompatible first.2.1
        ⟨first.1, first.2.2⟩ ⟨bridge, hfirstBridge⟩
    have hsecondEqual : bridgeSecondSketch = secondSketch := by
      exact hcompatible second.2.1
        ⟨bridge, hsecondBridge⟩ ⟨second.1, second.2.2⟩
    have hbridgeFirstNonconstant : ¬IsConstantRowSketch bridgeFirstSketch := by
      rwa [← hfirstEqual]
    have hbridgeSecondNonconstant : ¬IsConstantRowSketch bridgeSecondSketch := by
      rwa [hsecondEqual]
    have hbridgeFirstStored := semanticStoredColumnParity_of_rowless_nonconstant
      g localCross bridge bridgeFirstPoint (hrowless bridge)
        hbridgeFirstNonconstant
    have hbridgeSecondStored := semanticStoredColumnParity_of_rowless_nonconstant
      g localCross bridge bridgeSecondPoint (hrowless bridge)
        hbridgeSecondNonconstant
    have hfirstClose :
        hammingDistance firstSketch bridgeFirstSketch < (1 : ℝ) / 2 := by
      rw [hfirstEqual, hammingDistance_self]
      norm_num
    have hsecondClose :
        hammingDistance bridgeSecondSketch secondSketch < (1 : ℝ) / 2 := by
      rw [hsecondEqual, hammingDistance_self]
      norm_num
    obtain ⟨v, hfirstDirection, hbridgeDirection⟩ :=
      storedColumnDirections_eq_of_nonconstantParity_distance_lt_half
        (fanoAffineJointSemanticPlaneCross g localCross first.1)
        (fanoAffineJointSemanticPlaneCross g localCross bridge)
        firstSketch bridgeFirstSketch hfirstStored hbridgeFirstStored
          hfirst hbridgeFirstNonconstant hfirstClose
    obtain ⟨w, hbridgeDirection', hsecondDirection⟩ :=
      storedColumnDirections_eq_of_nonconstantParity_distance_lt_half
        (fanoAffineJointSemanticPlaneCross g localCross bridge)
        (fanoAffineJointSemanticPlaneCross g localCross second.1)
        bridgeSecondSketch secondSketch hbridgeSecondStored hsecondStored
          hbridgeSecondNonconstant hsecond hsecondClose
    have hvw : v = w := Option.some.inj
      (hbridgeDirection.symm.trans hbridgeDirection')
    subst w
    exact ⟨v, hfirstDirection, hsecondDirection⟩

/-- If all semantic plane crosses are rowless, the selected overlaps agree on every common line,
and some incidence is nonconstant, then there is one nonzero column direction `v` stored at
every nonconstant incidence. -/
theorem exists_globalStoredColumnDirection_of_compatible_rowlessPlanes
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (hrowless : ∀ n : NonzeroVector 3,
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none)
    (hcompatible : ∀ (x : NonzeroVector 3)
      (n m : FanoPlanesThroughPoint x),
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ =
        fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩)
    (hexists : ∃ incidence : FanoIncidence,
      ¬IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch
          g localCross incidence.1 incidence.2)) :
    ∃ v : NonzeroVector q, ∀ incidence : FanoIncidence,
      ¬IsConstantRowSketch
          (fanoAffineJointSelectedPlaneOverlapSketch
            g localCross incidence.1 incidence.2) →
        (fanoAffineJointSemanticPlaneCross
          g localCross incidence.1).columnDirection? = some v := by
  obtain ⟨reference, hreference⟩ := hexists
  obtain ⟨v, hreferenceDirection, _⟩ :=
    exists_commonStoredColumnDirection_of_compatible_nonconstantIncidences
      g localCross hrowless hcompatible reference reference
        hreference hreference
  refine ⟨v, ?_⟩
  intro incidence hincidence
  obtain ⟨w, hreferenceDirection', hincidenceDirection⟩ :=
    exists_commonStoredColumnDirection_of_compatible_nonconstantIncidences
      g localCross hrowless hcompatible reference incidence
        hreference hincidence
  have hvw : v = w := Option.some.inj
    (hreferenceDirection.symm.trans hreferenceDirection')
  rwa [hvw]

/-- If the decoded row normal is zero, `126` times the selected-overlap error is below
`(2 ^ q)⁻¹`, and some incidence is nonconstant, then there is one nonzero column direction
stored at every nonconstant selected incidence. -/
theorem FanoAffineDecodedRowAlignment.exists_globalStoredColumnDirection_of_zeroBranch
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross)
    (hzero : fanoAffineJointDecodedRowNormal g localCross = 0)
    (hsmall :
      126 * fanoAffineJointSelectedOverlapError g localCross <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹)
    (hexists : ∃ incidence : FanoIncidence,
      ¬IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch
          g localCross incidence.1 incidence.2)) :
    ∃ v : NonzeroVector q, ∀ incidence : FanoIncidence,
      ¬IsConstantRowSketch
          (fanoAffineJointSelectedPlaneOverlapSketch
            g localCross incidence.1 incidence.2) →
        (fanoAffineJointSemanticPlaneCross
          g localCross incidence.1).columnDirection? = some v := by
  have hrowless : ∀ n : NonzeroVector 3,
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none := by
    unfold FanoAffineDecodedRowAlignment at halignment
    rcases halignment with ⟨_, hall⟩ | ⟨hnonzero, _⟩
    · exact hall
    · exact False.elim (hnonzero hzero)
  have hpairwise :=
    fanoAffineJointSelectedOverlapPairwiseDisagreement_le g localCross
  have hscaled :
      63 * fanoAveragePairwiseSketchDisagreement
          (fanoAffineJointSelectedOverlapFamily g localCross) <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹ := by
    have hmul :
        63 * fanoAveragePairwiseSketchDisagreement
            (fanoAffineJointSelectedOverlapFamily g localCross) ≤
          126 * fanoAffineJointSelectedOverlapError g localCross := by
      linarith
    exact hmul.trans_lt hsmall
  have hcompatible : ∀ (x : NonzeroVector 3)
      (n m : FanoPlanesThroughPoint x),
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ =
        fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩ := by
    intro x n m
    exact fanoLocalLabelAtPoint_eq_of_sixty_three_mul_pairwise_lt_inv_card
      (sketch := fanoAffineJointSelectedOverlapFamily g localCross)
      hscaled x n m
  exact exists_globalStoredColumnDirection_of_compatible_rowlessPlanes
    g localCross hrowless hcompatible hexists

/-- A rowless generalized cross that stores the nonzero column direction `v` is
`Cross.columnSketch v psi` for some `psi`. -/
theorem Cross.exists_columnSketch_eq_of_rowless_columnDirection
    {p q : ℕ} (G : Cross p q) (v : NonzeroVector q)
    (hrowless : G.rowDirection? = none)
    (hcolumn : G.columnDirection? = some v) :
    ∃ psi : (Fin p → F2) → Sign, G = Cross.columnSketch v.1 psi := by
  cases G with
  | rowSketch u phi =>
      simp [Cross.columnDirection?] at hcolumn
  | columnSketch w psi =>
      by_cases hw : w = 0
      · simp [Cross.columnDirection?, hw] at hcolumn
      · have hwv : (⟨w, hw⟩ : NonzeroVector q) = v := by
          exact Option.some.inj (by
            simpa [Cross.columnDirection?, hw] using hcolumn)
        refine ⟨psi, ?_⟩
        rw [← hwv]
  | mixedCross u w hu hw sigma phi psi =>
      simp [Cross.rowDirection?] at hrowless

/-- A pure column sketch on two rows is constant if all three affine lines
through one base matrix are constant.  The three nonzero binary directions
cover all four possible column readout values. -/
theorem Cross.columnSketch_eq_constant_of_all_affineRowLines_constant
    {q : ℕ} (w : Fin q → F2) (psi : (Fin 2 → F2) → Sign)
    (X : MatrixSpace 2 q)
    (hall : ∀ d : NonzeroVector 2,
      IsConstantRowSketch
        ((Cross.columnSketch w psi).affineRowLineRestriction X d)) :
    ∃ value : Sign, ∀ Z : MatrixSpace 2 q,
      Cross.columnSketch w psi Z = value := by
  refine ⟨psi (columnReadout X w), ?_⟩
  intro Z
  simp only [Cross.eval]
  by_cases hw : w = 0
  · subst w
    congr 1
  · let center := columnReadout X w
    let target := columnReadout Z w
    by_cases htarget : target = center
    · exact congrArg psi htarget
    · have hdiff : target + center ≠ 0 := by
        intro hzero
        apply htarget
        funext i
        have hi := congrFun hzero i
        exact (f2_add_eq_zero_iff_eq _ _).mp hi
      let d : NonzeroVector 2 := ⟨target + center, hdiff⟩
      obtain ⟨lineValue, hline⟩ := hall d
      obtain ⟨i, hwi⟩ := exists_apply_eq_one_of_ne_zero hw
      let z : Fin q → F2 := Pi.single i 1
      have hdot : dotProduct z w = 1 := by
        rw [dotProduct_comm]
        simp [z, dotProduct, Pi.single_apply, hwi]
      have hlineEq := (hline z).trans (hline 0).symm
      unfold Cross.affineRowLineRestriction at hlineEq
      simp only [Cross.eval, columnReadout_add,
        columnReadout_outerProduct] at hlineEq
      rw [hdot] at hlineEq
      have hleft :
          columnReadout X w + (fun j ↦ d.1 j) = target := by
        funext j
        change center j + (target j + center j) = target j
        calc
          center j + (target j + center j) =
              (center j + center j) + target j := by abel
          _ = target j := by rw [f2_add_self, zero_add]
      have hright :
          columnReadout X w + (fun _j ↦ (0 : F2)) = center := by
        funext j
        simp [center]
      simp only [one_mul, zero_dotProduct, zero_mul] at hlineEq
      rw [hleft] at hlineEq
      rw [hright] at hlineEq
      exact hlineEq

/-- A semantically rowless two-row cross is constant when its three affine
lines through one base matrix are constant. -/
theorem Cross.eq_constant_of_rowless_all_affineRowLines_constant
    {q : ℕ} (G : Cross 2 q) (X : MatrixSpace 2 q)
    (hrowless : G.rowDirection? = none)
    (hall : ∀ d : NonzeroVector 2,
      IsConstantRowSketch (G.affineRowLineRestriction X d)) :
    ∃ value : Sign, ∀ Z : MatrixSpace 2 q, G Z = value := by
  obtain ⟨w, psi, hrepresentation⟩ :=
    Cross.exists_columnSketch_eq_of_rowDirection_eq_none G hrowless
  have hallColumn : ∀ d : NonzeroVector 2,
      IsConstantRowSketch
        ((Cross.columnSketch w psi).affineRowLineRestriction X d) := by
    intro d
    obtain ⟨value, hvalue⟩ := hall d
    refine ⟨value, ?_⟩
    intro z
    change Cross.columnSketch w psi (X + outerProduct d.1 z) = value
    rw [← hrepresentation]
    exact hvalue z
  obtain ⟨value, hvalue⟩ :=
    Cross.columnSketch_eq_constant_of_all_affineRowLines_constant
      w psi X hallColumn
  refine ⟨value, ?_⟩
  intro Z
  rw [hrepresentation]
  exact hvalue Z

/-- If all semantic plane crosses are rowless and every nonconstant incidence stores the column
direction `v`, then every semantic plane cross is `Cross.columnSketch v psi` for some `psi`; a
plane with no nonconstant incidence is constant, hence also of this form. -/
theorem exists_commonDirectionColumnRepresentations_of_rowlessPlanes
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (v : NonzeroVector q)
    (hrowless : ∀ n : NonzeroVector 3,
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none)
    (hdirection : ∀ incidence : FanoIncidence,
      ¬IsConstantRowSketch
          (fanoAffineJointSelectedPlaneOverlapSketch
            g localCross incidence.1 incidence.2) →
        (fanoAffineJointSemanticPlaneCross
          g localCross incidence.1).columnDirection? = some v) :
    ∀ n : NonzeroVector 3,
      ∃ psi : (Fin 2 → F2) → Sign,
        ∀ Z : MatrixSpace 2 q,
          fanoAffineJointSemanticPlaneCross g localCross n Z =
            Cross.columnSketch v.1 psi Z := by
  intro n
  by_cases hnonconstant : ∃ x : FanoPlanePoint n,
      ¬IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x)
  · obtain ⟨x, hx⟩ := hnonconstant
    have hcolumn := hdirection ⟨n, x⟩ hx
    obtain ⟨psi, hconstructor⟩ :=
      Cross.exists_columnSketch_eq_of_rowless_columnDirection
        (fanoAffineJointSemanticPlaneCross g localCross n) v
        (hrowless n) hcolumn
    refine ⟨psi, ?_⟩
    intro Z
    rw [hconstructor]
  · push Not at hnonconstant
    have hall : ∀ d : NonzeroVector 2,
        IsConstantRowSketch
          ((fanoAffineJointSemanticPlaneCross g localCross n).affineRowLineRestriction
            (fanoAffineJointSelectedPlaneCoordinate g localCross n) d) := by
      intro d
      let x := fanoPlanePointCoordinateEquiv n d
      have hx := hnonconstant x
      rw [← fanoAffineJointSemanticPlaneOverlapSketch_eq_selected] at hx
      change IsConstantRowSketch
        ((fanoAffineJointSemanticPlaneCross g localCross n).affineRowLineRestriction
          (fanoAffineJointSelectedPlaneCoordinate g localCross n)
          (fanoPlanePointCoordinate n x)) at hx
      have hcoordinate : fanoPlanePointCoordinate n x = d :=
        (fanoPlanePointCoordinateEquiv n).left_inv d
      rwa [hcoordinate] at hx
    obtain ⟨value, hvalue⟩ :=
      Cross.eq_constant_of_rowless_all_affineRowLines_constant
        (fanoAffineJointSemanticPlaneCross g localCross n)
        (fanoAffineJointSelectedPlaneCoordinate g localCross n)
        (hrowless n) hall
    refine ⟨fun _ ↦ value, ?_⟩
    intro Z
    rw [hvalue]
    rfl

/-- If the decoded row normal is zero and `126` times the selected-overlap error is below
`(2 ^ q)⁻¹`, all seven semantic plane crosses are pure column sketches
`Cross.columnSketch w (psi n)` with one common direction `w`; when `w = 0` each `psi n` is
constant; and the selected overlaps agree on every common line. `w` is zero if every incidence
is constant, and otherwise the column direction shared by all nonconstant incidences. -/
theorem FanoAffineDecodedRowAlignment.exists_zeroBranchCommonDirectionRepresentations
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross)
    (hzero : fanoAffineJointDecodedRowNormal g localCross = 0)
    (hsmall :
      126 * fanoAffineJointSelectedOverlapError g localCross <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹) :
    ∃ (w : Fin q → F2)
        (psi : NonzeroVector 3 → (Fin 2 → F2) → Sign),
      (∀ (n : NonzeroVector 3) (Z : MatrixSpace 2 q),
        fanoAffineJointSemanticPlaneCross g localCross n Z =
          Cross.columnSketch w (psi n) Z) ∧
      (w = 0 → ∀ (n : NonzeroVector 3) (y : Fin 2 → F2),
        psi n y = psi n 0) ∧
      ∀ (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x),
        fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ =
          fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩ := by
  have hrowless : ∀ n : NonzeroVector 3,
      (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? = none := by
    unfold FanoAffineDecodedRowAlignment at halignment
    rcases halignment with ⟨_, hall⟩ | ⟨hnonzero, _⟩
    · exact hall
    · exact False.elim (hnonzero hzero)
  have hpairwise :=
    fanoAffineJointSelectedOverlapPairwiseDisagreement_le g localCross
  have hscaled :
      63 * fanoAveragePairwiseSketchDisagreement
          (fanoAffineJointSelectedOverlapFamily g localCross) <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹ := by
    have hmul :
        63 * fanoAveragePairwiseSketchDisagreement
            (fanoAffineJointSelectedOverlapFamily g localCross) ≤
          126 * fanoAffineJointSelectedOverlapError g localCross := by
      linarith
    exact hmul.trans_lt hsmall
  have hcompatible : ∀ (x : NonzeroVector 3)
      (n m : FanoPlanesThroughPoint x),
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ =
        fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩ := by
    intro x n m
    exact fanoLocalLabelAtPoint_eq_of_sixty_three_mul_pairwise_lt_inv_card
      (sketch := fanoAffineJointSelectedOverlapFamily g localCross)
      hscaled x n m
  by_cases hexists : ∃ incidence : FanoIncidence,
      ¬IsConstantRowSketch
        (fanoAffineJointSelectedPlaneOverlapSketch
          g localCross incidence.1 incidence.2)
  · obtain ⟨v, hdirection⟩ :=
      exists_globalStoredColumnDirection_of_compatible_rowlessPlanes
        g localCross hrowless hcompatible hexists
    have hrepresent :=
      exists_commonDirectionColumnRepresentations_of_rowlessPlanes
        g localCross v hrowless hdirection
    choose psi hpsi using hrepresent
    refine ⟨v.1, psi, hpsi, ?_, hcompatible⟩
    intro hv
    exact False.elim (v.2 hv)
  · push Not at hexists
    have hconstant : ∀ n : NonzeroVector 3,
        ∃ value : Sign, ∀ Z : MatrixSpace 2 q,
          fanoAffineJointSemanticPlaneCross g localCross n Z = value := by
      intro n
      have hall : ∀ d : NonzeroVector 2,
          IsConstantRowSketch
            ((fanoAffineJointSemanticPlaneCross g localCross n).affineRowLineRestriction
              (fanoAffineJointSelectedPlaneCoordinate g localCross n) d) := by
        intro d
        let x := fanoPlanePointCoordinateEquiv n d
        have hx := hexists ⟨n, x⟩
        rw [← fanoAffineJointSemanticPlaneOverlapSketch_eq_selected] at hx
        change IsConstantRowSketch
          ((fanoAffineJointSemanticPlaneCross g localCross n).affineRowLineRestriction
            (fanoAffineJointSelectedPlaneCoordinate g localCross n)
            (fanoPlanePointCoordinate n x)) at hx
        have hcoordinate : fanoPlanePointCoordinate n x = d :=
          (fanoPlanePointCoordinateEquiv n).left_inv d
        rwa [hcoordinate] at hx
      exact Cross.eq_constant_of_rowless_all_affineRowLines_constant
        (fanoAffineJointSemanticPlaneCross g localCross n)
        (fanoAffineJointSelectedPlaneCoordinate g localCross n)
        (hrowless n) hall
    choose value hvalue using hconstant
    refine ⟨0, fun n _ ↦ value n, ?_, ?_, hcompatible⟩
    · intro n Z
      rw [hvalue]
      rfl
    · intro _ n y
      rfl

/-- Compatible common-direction column patches agree at every point of the intersection of
their Fano planes. For a nonzero direction `w`, the intersection point is reached by a line of
parity one; for `w = 0` the profiles are constant by hypothesis. -/
theorem fanoAffineZeroBranchColumnPatch_eq_of_mem_inter
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (w : Fin q → F2)
    (psi : NonzeroVector 3 → (Fin 2 → F2) → Sign)
    (hrepresentation : ∀ (n : NonzeroVector 3) (Z : MatrixSpace 2 q),
      fanoAffineJointSemanticPlaneCross g localCross n Z =
        Cross.columnSketch w (psi n) Z)
    (hzeroProfile : w = 0 → ∀ (n : NonzeroVector 3) (y : Fin 2 → F2),
      psi n y = psi n 0)
    (hcompatible : ∀ (x : NonzeroVector 3)
      (n m : FanoPlanesThroughPoint x),
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ =
        fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩)
    (n m : NonzeroVector 3) (y : Fin 3 → F2)
    (hn : y ∈ fanoPlane n) (hm : y ∈ fanoPlane m) :
    fanoAffineZeroBranchColumnPatch g localCross w psi n ⟨y, hn⟩ =
      fanoAffineZeroBranchColumnPatch g localCross w psi m ⟨y, hm⟩ := by
  by_cases hnm : n = m
  · subst m
    rfl
  by_cases hw : w = 0
  · have hprofile := hzeroProfile hw
    have hpatchConstant : ∀ (k : NonzeroVector 3) (z : fanoPlane k),
        fanoAffineZeroBranchColumnPatch g localCross w psi k z = psi k 0 := by
      intro k z
      subst w
      unfold fanoAffineZeroBranchColumnPatch
        fanoAffineColumnSketchExtension
      rw [dite_eq_left]
      · exact hprofile k _
      · have hambient : columnReadout
            (fanoAffineJointAmbientPoint g localCross) (0 : Fin q → F2) = 0 := by
          ext i
          simp [columnReadout_apply]
        have hbase : columnReadout
            (fanoAffineJointSelectedSliceBase g localCross k)
              (0 : Fin q → F2) = 0 := by
          ext i
          simp [columnReadout_apply]
        rw [hambient, hbase]
        simp
    let x := fanoPlaneCommonPoint n m hnm
    let xn : FanoPlanePoint n :=
      ⟨x, fanoPlaneCommonPoint_mem_left n m hnm⟩
    let xm : FanoPlanePoint m :=
      ⟨x, fanoPlaneCommonPoint_mem_right n m hnm⟩
    have hoverlap := congrFun
      (hcompatible x
        ⟨n, fanoPlaneCommonPoint_mem_left n m hnm⟩
        ⟨m, fanoPlaneCommonPoint_mem_right n m hnm⟩) 0
    have hnLine := fanoAffineZeroBranchColumnPatch_pointScalar
      g localCross w psi hrepresentation n xn 0
    have hmLine := fanoAffineZeroBranchColumnPatch_pointScalar
      g localCross w psi hrepresentation m xm 0
    calc
      fanoAffineZeroBranchColumnPatch g localCross w psi n ⟨y, hn⟩ =
          psi n 0 := hpatchConstant n ⟨y, hn⟩
      _ = fanoAffineJointSelectedPlaneOverlapSketch
          g localCross n xn 0 := by
        rw [← hnLine]
        exact (hpatchConstant n _).symm
      _ = fanoAffineJointSelectedPlaneOverlapSketch
          g localCross m xm 0 := hoverlap
      _ = psi m 0 := by
        rw [← hmLine]
        exact hpatchConstant m _
      _ = fanoAffineZeroBranchColumnPatch
          g localCross w psi m ⟨y, hm⟩ := (hpatchConstant m ⟨y, hm⟩).symm
  · by_cases hy : y = 0
    · subst y
      let x := fanoPlaneCommonPoint n m hnm
      let xn : FanoPlanePoint n :=
        ⟨x, fanoPlaneCommonPoint_mem_left n m hnm⟩
      let xm : FanoPlanePoint m :=
        ⟨x, fanoPlaneCommonPoint_mem_right n m hnm⟩
      have hoverlap := congrFun
        (hcompatible x
          ⟨n, fanoPlaneCommonPoint_mem_left n m hnm⟩
          ⟨m, fanoPlaneCommonPoint_mem_right n m hnm⟩) 0
      have hnLine := fanoAffineZeroBranchColumnPatch_pointScalar
        g localCross w psi hrepresentation n xn 0
      have hmLine := fanoAffineZeroBranchColumnPatch_pointScalar
        g localCross w psi hrepresentation m xm 0
      have hnPoint : fanoPlanePointScalar n xn (dotProduct 0 w) = ⟨0, hn⟩ := by
        apply Subtype.ext
        simp [fanoPlanePointScalar]
      have hmPoint : fanoPlanePointScalar m xm (dotProduct 0 w) = ⟨0, hm⟩ := by
        apply Subtype.ext
        simp [fanoPlanePointScalar]
      rw [hnPoint] at hnLine
      rw [hmPoint] at hmLine
      exact hnLine.trans (hoverlap.trans hmLine.symm)
    · let x : NonzeroVector 3 := ⟨y, hy⟩
      let xn : FanoPlanePoint n := ⟨x, hn⟩
      let xm : FanoPlanePoint m := ⟨x, hm⟩
      obtain ⟨z, hz⟩ := dotFunctional_surjective_of_ne_zero ⟨w, hw⟩ 1
      have hdot : dotProduct z w = 1 := by
        rw [dotProduct_comm]
        exact hz
      have hoverlap := congrFun
        (hcompatible x ⟨n, hn⟩ ⟨m, hm⟩) z
      have hnLine := fanoAffineZeroBranchColumnPatch_pointScalar
        g localCross w psi hrepresentation n xn z
      have hmLine := fanoAffineZeroBranchColumnPatch_pointScalar
        g localCross w psi hrepresentation m xm z
      have hnPoint : fanoPlanePointScalar n xn (dotProduct z w) = ⟨y, hn⟩ := by
        apply Subtype.ext
        simp [fanoPlanePointScalar, hdot, x, xn]
      have hmPoint : fanoPlanePointScalar m xm (dotProduct z w) = ⟨y, hm⟩ := by
        apply Subtype.ext
        simp [fanoPlanePointScalar, hdot, x, xm]
      rw [hnPoint] at hnLine
      rw [hmPoint] at hmLine
      exact hnLine.trans (hoverlap.trans hmLine.symm)

/-- The paste (`fanoPlanePatchPaste`) of the seven translated Fano-plane column patches,
evaluated at `c` shifted by the column readout of the jointly selected ambient point. -/
def fanoAffineZeroBranchColumnPaste {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (w : Fin q → F2)
    (psi : NonzeroVector 3 → (Fin 2 → F2) → Sign)
    (c : Fin 3 → F2) : Sign :=
  fanoPlanePatchPaste Finset.univ (fanoDirectionOfIndex 0)
    (fanoAffineZeroBranchColumnPatch g localCross w psi)
    (c + columnReadout (fanoAffineJointAmbientPoint g localCross) w)

/-- On each selected Fano plane, the paste equals that plane's patch. -/
theorem fanoAffineZeroBranchColumnPaste_eq_patch
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (w : Fin q → F2)
    (psi : NonzeroVector 3 → (Fin 2 → F2) → Sign)
    (hrepresentation : ∀ (n : NonzeroVector 3) (Z : MatrixSpace 2 q),
      fanoAffineJointSemanticPlaneCross g localCross n Z =
        Cross.columnSketch w (psi n) Z)
    (hzeroProfile : w = 0 → ∀ (n : NonzeroVector 3) (y : Fin 2 → F2),
      psi n y = psi n 0)
    (hcompatible : ∀ (x : NonzeroVector 3)
      (n m : FanoPlanesThroughPoint x),
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ =
        fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩)
    (n : NonzeroVector 3) (y : Fin 3 → F2) (hy : y ∈ fanoPlane n) :
    fanoAffineZeroBranchColumnPaste g localCross w psi
        (columnReadout (fanoAffineJointAmbientPoint g localCross) w + y) =
      fanoAffineZeroBranchColumnPatch g localCross w psi n ⟨y, hy⟩ := by
  let base := columnReadout (fanoAffineJointAmbientPoint g localCross) w
  have htranslate : (base + y) + base = y := by
    funext i
    calc
      (base + y + base) i = (base i + base i) + y i := by
        simp only [Pi.add_apply]
        abel
      _ = y i := by rw [f2_add_self, zero_add]
  unfold fanoAffineZeroBranchColumnPaste
  change fanoPlanePatchPaste Finset.univ (fanoDirectionOfIndex 0)
      (fanoAffineZeroBranchColumnPatch g localCross w psi)
      ((base + y) + base) = _
  rw [htranslate]
  let carrier := fanoPlanePatchCarrier
    (Finset.univ : Finset (NonzeroVector 3)) (fanoDirectionOfIndex 0) y
  have hcarrierMem : carrier ∈ (Finset.univ : Finset (NonzeroVector 3)) := by
    simp
  have hcarrierContains : y ∈ fanoPlane carrier :=
    fanoPlanePatchCarrier_contains Finset.univ (fanoDirectionOfIndex 0)
      n y (Finset.mem_univ n) hy
  calc
    fanoPlanePatchPaste Finset.univ (fanoDirectionOfIndex 0)
        (fanoAffineZeroBranchColumnPatch g localCross w psi) y =
      fanoAffineZeroBranchColumnPatch g localCross w psi carrier
        ⟨y, hcarrierContains⟩ :=
      fanoPlanePatchPaste_eq_carrier Finset.univ (fanoDirectionOfIndex 0)
        n (fanoAffineZeroBranchColumnPatch g localCross w psi) y
        (Finset.mem_univ n) hy
    _ = fanoAffineZeroBranchColumnPatch g localCross w psi n ⟨y, hy⟩ :=
      fanoAffineZeroBranchColumnPatch_eq_of_mem_inter
        g localCross w psi hrepresentation hzeroProfile hcompatible
          carrier n y hcarrierContains hy

/-- The pasted ambient pure-column cross agrees exactly with every semantic
plane cross on its selected affine slice. -/
theorem fanoAffineZeroBranchColumnPaste_apply
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (w : Fin q → F2)
    (psi : NonzeroVector 3 → (Fin 2 → F2) → Sign)
    (hrepresentation : ∀ (n : NonzeroVector 3) (Z : MatrixSpace 2 q),
      fanoAffineJointSemanticPlaneCross g localCross n Z =
        Cross.columnSketch w (psi n) Z)
    (hzeroProfile : w = 0 → ∀ (n : NonzeroVector 3) (y : Fin 2 → F2),
      psi n y = psi n 0)
    (hcompatible : ∀ (x : NonzeroVector 3)
      (n m : FanoPlanesThroughPoint x),
      fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ =
        fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩)
    (n : NonzeroVector 3) (Z : MatrixSpace 2 q) :
    Cross.columnSketch w
        (fanoAffineZeroBranchColumnPaste g localCross w psi)
        (fanoAffineJointSelectedSliceBase g localCross n +
          (fanoPlaneFrame n).1 * Z) =
      fanoAffineJointSemanticPlaneCross g localCross n Z := by
  let ambient := fanoAffineJointAmbientPoint g localCross
  let X := fanoAffineJointSelectedPlaneCoordinate g localCross n
  let sliceBase := fanoAffineJointSelectedSliceBase g localCross n
  let matrix := sliceBase + (fanoPlaneFrame n).1 * Z
  let base := columnReadout ambient w
  let y := columnReadout matrix w + base
  have hmatrix : matrix = ambient + (fanoPlaneFrame n).1 * (X + Z) := by
    unfold matrix sliceBase fanoAffineJointSelectedSliceBase ambient X
    rw [Matrix.mul_add]
    abel
  have hyValue : y =
      fanoPlaneCoordinateEmbedding n (columnReadout (X + Z) w) := by
    unfold y base
    rw [hmatrix]
    exact columnReadout_affineFanoSlice_add_base n ambient (X + Z) w
  have hy : y ∈ fanoPlane n := by
    rw [hyValue]
    exact (fanoPlaneCoordinateEquiv n (columnReadout (X + Z) w)).property
  have hbaseY : base + y = columnReadout matrix w := by
    unfold y
    funext i
    calc
      (base + (columnReadout matrix w + base)) i =
          (base i + base i) + columnReadout matrix w i := by
        simp only [Pi.add_apply]
        abel
      _ = columnReadout matrix w i := by rw [f2_add_self, zero_add]
  have hpaste := fanoAffineZeroBranchColumnPaste_eq_patch
    g localCross w psi hrepresentation hzeroProfile hcompatible n y hy
  have hext := fanoAffineColumnSketchExtension_apply
    n sliceBase w (psi n) Z
  change fanoAffineZeroBranchColumnPaste g localCross w psi
      (columnReadout matrix w) = _
  calc
    fanoAffineZeroBranchColumnPaste g localCross w psi
        (columnReadout matrix w) =
      fanoAffineZeroBranchColumnPaste g localCross w psi (base + y) := by
        rw [hbaseY]
    _ = fanoAffineZeroBranchColumnPatch
        g localCross w psi n ⟨y, hy⟩ := hpaste
    _ = fanoAffineColumnSketchExtension n sliceBase w (psi n)
        (columnReadout matrix w) := by
      unfold fanoAffineZeroBranchColumnPatch
      rw [hbaseY]
    _ = Cross.columnSketch w (psi n) Z := by
      simpa only [Cross.eval] using hext
    _ = fanoAffineJointSemanticPlaneCross g localCross n Z :=
      (hrepresentation n Z).symm

/-- Value synchronization for zero decoded normal: if `126` times the selected-overlap error is
below `(2 ^ q)⁻¹`, there is one ambient pure-column cross `Cross.columnSketch w kappa` whose
restriction to the selected affine slice of each Fano plane equals that plane's semantic cross. -/
theorem FanoAffineDecodedRowAlignment.exists_zeroBranchPureColumnPaste
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross)
    (hzero : fanoAffineJointDecodedRowNormal g localCross = 0)
    (hsmall :
      126 * fanoAffineJointSelectedOverlapError g localCross <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹) :
    ∃ (w : Fin q → F2) (kappa : (Fin 3 → F2) → Sign),
      ∀ (n : NonzeroVector 3) (Z : MatrixSpace 2 q),
        Cross.columnSketch w kappa
            (fanoAffineJointSelectedSliceBase g localCross n +
              (fanoPlaneFrame n).1 * Z) =
          fanoAffineJointSemanticPlaneCross g localCross n Z := by
  obtain ⟨w, psi, hrepresentation, hzeroProfile, hcompatible⟩ :=
    halignment.exists_zeroBranchCommonDirectionRepresentations
      g localCross hzero hsmall
  refine ⟨w, fanoAffineZeroBranchColumnPaste g localCross w psi, ?_⟩
  intro n Z
  exact fanoAffineZeroBranchColumnPaste_apply
    g localCross w psi hrepresentation hzeroProfile hcompatible n Z

/-- Under the hypotheses of `exists_zeroBranchPureColumnPaste`, there is a rowless ambient cross
`G : Cross 3 q` whose average Hamming distance to `g` on the selected affine slices equals the
selected affine-slice error. -/
theorem FanoAffineDecodedRowAlignment.exists_zeroBranchPureColumnPaste_with_sliceError
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross)
    (hzero : fanoAffineJointDecodedRowNormal g localCross = 0)
    (hsmall :
      126 * fanoAffineJointSelectedOverlapError g localCross <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹) :
    ∃ G : Cross 3 q,
      G.rowDirection? = none ∧
        Probability.avg (fun n : NonzeroVector 3 ↦
          hammingDistance
            (rowAffineRestriction g
              (fanoAffineJointSelectedSliceBase g localCross n)
              (fanoPlaneFrame n).1)
            (rowAffineRestriction (fun T ↦ G T)
              (fanoAffineJointSelectedSliceBase g localCross n)
              (fanoPlaneFrame n).1)) =
          fanoAffineJointSelectedSliceError g localCross := by
  obtain ⟨w, kappa, hpaste⟩ :=
    halignment.exists_zeroBranchPureColumnPaste g localCross hzero hsmall
  let G : Cross 3 q := Cross.columnSketch w kappa
  refine ⟨G, by simp [G, Cross.rowDirection?], ?_⟩
  unfold fanoAffineJointSelectedSliceError fanoAffineSliceErrorAtAmbient
  apply congrArg Probability.avg
  funext n
  apply congrArg
    (hammingDistance
      (rowAffineRestriction g
        (fanoAffineJointSelectedSliceBase g localCross n)
        (fanoPlaneFrame n).1))
  funext Z
  calc
    rowAffineRestriction (fun T ↦ G T)
        (fanoAffineJointSelectedSliceBase g localCross n)
        (fanoPlaneFrame n).1 Z =
      fanoAffineJointSemanticPlaneCross g localCross n Z := by
        exact hpaste n Z
    _ = fanoAffineJointSelectedPlaneCross g localCross n Z :=
      fanoAffineJointSemanticPlaneCross_apply g localCross n Z
    _ = localCross n
        (fanoAffineJointSelectedSliceBase g localCross n) Z := by
      rfl

/-- If the decoded row normal `a` is nonzero and `126` times the selected-overlap error is below
`(2 ^ q)⁻¹`, the semantic cross of the plane with normal `a` is a column sketch, and its ambient
column extension agrees exactly with every other selected plane's overlap sketch on their common
line; each such plane has semantic row direction the restriction of `a`. -/
theorem FanoAffineDecodedRowAlignment.exists_nonzeroBranchColumnAnchor_pairwise_eq
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (halignment : FanoAffineDecodedRowAlignment g localCross)
    (hnonzero : fanoAffineJointDecodedRowNormal g localCross ≠ 0)
    (hsmall :
      126 * fanoAffineJointSelectedOverlapError g localCross <
        (Fintype.card (Fin q → F2) : ℝ)⁻¹) :
    let a := fanoAffineJointDecodedRowNormal g localCross
    ∃ (ha : a ≠ 0) (v : Fin q → F2) (psi : (Fin 2 → F2) → Sign),
      (∀ Z, fanoAffineJointSemanticPlaneCross g localCross ⟨a, ha⟩ Z =
        Cross.columnSketch v psi Z) ∧
      (∀ (x : FanoPlanePoint ⟨a, ha⟩) (z : Fin q → F2),
        fanoAffineJointAmbientColumnExtension g localCross ⟨a, ha⟩ v psi
            (fanoAffineJointAmbientPoint g localCross + outerProduct x.1.1 z) =
          fanoAffineJointSelectedPlaneOverlapSketch
            g localCross ⟨a, ha⟩ x z) ∧
      ∀ (n : NonzeroVector 3) (hna : n ≠ ⟨a, ha⟩),
        (fanoAffineJointSemanticPlaneCross g localCross n).rowDirection? =
            some (fanoPlaneRestrictedRowDirection n ⟨a, ha⟩ hna) ∧
          (fun z ↦
            fanoAffineJointAmbientColumnExtension
              g localCross ⟨a, ha⟩ v psi
              (fanoAffineJointAmbientPoint g localCross +
                outerProduct (fanoPlaneCommonPoint n ⟨a, ha⟩ hna).1 z)) =
            fanoAffineJointSelectedPlaneOverlapSketch g localCross n
              ⟨fanoPlaneCommonPoint n ⟨a, ha⟩ hna,
                fanoPlaneCommonPoint_mem_left n ⟨a, ha⟩ hna⟩ := by
  obtain ⟨ha, v, psi, hanchor, hoverlap, hothers⟩ :=
    halignment.exists_nonzeroBranchColumnAnchor_pairwise_le
      g localCross hnonzero
  refine ⟨ha, v, psi, hanchor, hoverlap, ?_⟩
  intro n hna
  obtain ⟨hrow, hdistance⟩ := hothers n hna
  refine ⟨hrow, ?_⟩
  apply eq_of_hammingDistance_lt_inv_card
  exact hdistance.trans_lt hsmall

end
end Grassmann.BilinearForms
