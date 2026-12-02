import Grassmann.BilinearForms.Tensor.CommonFrameAtoms
import Grassmann.BilinearForms.Tensor.MixedFrameRefinement

/-!
# Scalar classification of Segre-measurable tensor signs

This file proves `tensorSelectedSet_measurable`: if a sign function `g` on `F₂^p ⊗ F₂^r ⊗ F₂^q`
has Fourier support only at zero and at nonzero pure tensors (`IsBooleanTensorDegreeOne g`), then
its selected set is measurable in a single Segre frame (`TensorCrossFrame.Measurable`).

The proof flattens `g` to a matrix function on `F₂^(p*r) × F₂^q`, applies the matrix
classification into generalized crosses, and treats each case: a row sketch in a decomposable or
nondecomposable direction, a column sketch, and a mixed cross with decomposable or
nondecomposable row direction. The first lemmas record how flattened matrix readouts agree with the
three tensor contractions.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The shared scalar of a tensor `T` relative to a Segre frame `(a, b, c)`: the inner product of
`c` with the `UV` readout `tensorUVReadout a b T`. -/
def TensorCrossFrame.sharedBit {p r q : ℕ} (frame : TensorCrossFrame p r q)
    (T : TensorSpace p r q) : F2 :=
  dotProduct frame.c.1 (tensorUVReadout frame.a.1 frame.b.1 T)

/-- A function on tensors is measurable in a Segre frame `(a, b, c)` when, for each value of the
shared scalar, it depends only on the readout that `frame.mode` selects for that value: the `UV`
readout in `(a, b)`, the `UW` readout in `(a, c)`, or the `VW` readout in `(b, c)`. -/
def TensorCrossFrame.Measurable {p r q : ℕ} {alpha : Type*}
    (frame : TensorCrossFrame p r q) (f : TensorSpace p r q → alpha) : Prop :=
  ∃ uvLabel : (Fin q → F2) → alpha,
    ∃ uwLabel : (Fin r → F2) → alpha,
      ∃ vwLabel : (Fin p → F2) → alpha,
        ∀ T,
          f T = match frame.mode (frame.sharedBit T) with
            | .uv => uvLabel (tensorUVReadout frame.a.1 frame.b.1 T)
            | .uw => uwLabel (tensorUWReadout frame.a.1 frame.c.1 T)
            | .vw => vwLabel (tensorVWReadout frame.b.1 frame.c.1 T)

/-- The flattened row readout in direction `a ⊗ b` is exactly the `UV`
tensor contraction. -/
theorem rowReadout_tensorFlattenUV_tensorPairVector {p r q : ℕ}
    (a : Fin p → F2) (b : Fin r → F2) (T : TensorSpace p r q) :
    rowReadout (tensorPairVector a b) (tensorFlattenUV p r q T) =
      tensorUVReadout a b T := by
  funext k
  simp only [rowReadout_apply, tensorPairVector, tensorFlattenUV, tensorUVReadout,
    tensorContractU]
  change (∑ n : Fin (p * r),
      a (finProdFinEquiv.symm n).1 * b (finProdFinEquiv.symm n).2 *
        T (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 k) = _
  rw [(finProdFinEquiv.symm.sum_comp
    (fun ij : Fin p × Fin r => a ij.1 * b ij.2 * T ij.1 ij.2 k))]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Flattening the `W`-contraction is exactly the flattened matrix column
readout in direction `c`. -/
theorem matrixVectorEquiv_tensorContractW {p r q : ℕ}
    (c : Fin q → F2) (T : TensorSpace p r q) :
    matrixVectorEquiv p r (tensorContractW c T) =
      columnReadout (tensorFlattenUV p r q T) c := by
  funext n
  simp only [columnReadout_apply]
  change (∑ k : Fin q,
      c k * T (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 k) =
    ∑ k : Fin q, T (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 k * c k
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The selected set of a sign-valued tensor function, as the Boolean function
`T ↦ boolSignEquiv.symm (g T)`. -/
def tensorSelectedSet {p r q : ℕ} (g : TensorSpace p r q → Sign) :
    TensorSpace p r q → Bool :=
  fun T => boolSignEquiv.symm (g T)

/-- A globally flattened column sketch with pure-tensor Fourier support induces
a matrix-degree-one sign on the contracted `U ⊗ V` space. -/
theorem tensorColumnLabel_matrixDegreeOne
    {p r q : ℕ} {g : TensorSpace p r q → Sign}
    (hg : IsBooleanTensorDegreeOne g) (c : NonzeroVector q)
    (psi : (Fin (p * r) → F2) → Sign)
    (hcolumn : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) = psi (columnReadout M c.1)) :
    IsBooleanMatrixDegreeOne
      (fun X : MatrixSpace p r => psi (matrixVectorEquiv p r X)) := by
  intro A hA
  have hAne : A ≠ 0 := by
    intro hzero
    subst A
    norm_num at hA
  have hxne : matrixVectorEquiv p r A ≠ 0 := by
    intro hzero
    apply hAne
    apply (matrixVectorEquiv p r).injective
    rw [hzero]
    rfl
  let x : NonzeroVector (p * r) := ⟨matrixVectorEquiv p r A, hxne⟩
  have hxNotPair : ¬IsTensorPairVector x.1 := by
    rintro ⟨a, b, hxpair⟩
    have houter : A = outerProduct a.1 b.1 := by
      apply (matrixVectorEquiv p r).injective
      rw [matrixVectorEquiv_outerProduct]
      exact hxpair
    have hrank := rank_outerProduct_le_one a.1 b.1
    rw [houter] at hA
    omega
  let B : MatrixSpace (p * r) q := outerProduct x.1 c.1
  have hpureNot : ¬IsPureTensorFrequency ((tensorFlattenUV p r q).symm B) :=
    not_isPureTensorFrequency_unflatten_outerProduct x c hxNotPair
  have hgzero := hg ((tensorFlattenUV p r q).symm B) hpureNot
  rw [tensorFourierCoeff_comp_tensorFlattenUV_symm] at hgzero
  have hfunction : (fun M : MatrixSpace (p * r) q =>
      (g ((tensorFlattenUV p r q).symm M) : ℝ)) =
      fun M => (psi (columnReadout M c.1) : ℝ) := by
    funext M
    exact congrArg Subtype.val (hcolumn M)
  rw [hfunction] at hgzero
  change matrixFourierCoeff (fun M : MatrixSpace (p * r) q =>
      (psi (columnReadout M c.1) : ℝ)) (outerProduct x.1 c.1) = 0 at hgzero
  have hgvector : vectorFourierCoeff (fun z => (psi z : ℝ)) x.1 = 0 := by
    rw [← matrixFourierCoeff_comp_columnReadout c (fun z => (psi z : ℝ)) x.1]
    exact hgzero
  have htransport := vectorFourierCoeff_comp_matrixVectorEquiv_symm
    (fun X : MatrixSpace p r => (psi (matrixVectorEquiv p r X) : ℝ)) A
  simp only [Equiv.apply_symm_apply] at htransport
  change vectorFourierCoeff (fun z => (psi z : ℝ)) x.1 = _ at htransport
  exact htransport.symm.trans hgvector

/-- A pure flattened column sketch of a pure-tensor-degree-one sign has a label that is one
geometric generalized cross on `U ⊗ V`: some `G` with `psi (vec X) = G X` for all `X`. -/
theorem exists_geometricCross_for_tensorColumnLabel
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) {q : ℕ}
    {g : TensorSpace p r q → Sign} (hg : IsBooleanTensorDegreeOne g)
    (c : NonzeroVector q) (psi : (Fin (p * r) → F2) → Sign)
    (hcolumn : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) = psi (columnReadout M c.1)) :
    ∃ G : GeometricCross p r,
      ∀ X : MatrixSpace p r, psi (matrixVectorEquiv p r X) = G X := by
  have hdegree := tensorColumnLabel_matrixDegreeOne hg c psi hcolumn
  exact (isBooleanMatrixDegreeOne_iff_isGeometricGeneralizedCross
    p hp r (fun X : MatrixSpace p r => psi (matrixVectorEquiv p r X))).1 hdegree

/-- A flattened row sketch in a decomposable direction is a pure `UV` Segre
sketch. -/
theorem tensorSelectedSet_measurable_of_decomposable_rowSketch
    {p r q : ℕ} {g : TensorSpace p r q → Sign}
    (a : NonzeroVector p) (b : NonzeroVector r)
    (phi : (Fin q → F2) → Sign)
    (hrow : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) =
        phi (rowReadout (tensorPairVector a.1 b.1) M))
    (c : NonzeroVector q) :
    ∃ frame : TensorCrossFrame p r q, frame.Measurable (tensorSelectedSet g) := by
  let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .uv⟩
  refine ⟨frame, fun z => boolSignEquiv.symm (phi z), fun _ => false,
    fun _ => false, ?_⟩
  intro T
  have hgT := hrow (tensorFlattenUV p r q T)
  rw [Equiv.symm_apply_apply] at hgT
  have huv := rowReadout_tensorFlattenUV_tensorPairVector a.1 b.1 T
  change boolSignEquiv.symm (g T) = _
  rw [hgT, huv]

/-- A pure-tensor-degree-one flattened row sketch in a nondecomposable
direction is constant, and hence belongs to every pure `UV` frame. -/
theorem tensorSelectedSet_measurable_of_nondecomposable_rowSketch
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q)
    {g : TensorSpace p r q → Sign} (hg : IsBooleanTensorDegreeOne g)
    (u : NonzeroVector (p * r)) (hnot : ¬IsTensorPairVector u.1)
    (phi : (Fin q → F2) → Sign)
    (hrow : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) = phi (rowReadout u.1 M)) :
    ∃ frame : TensorCrossFrame p r q, frame.Measurable (tensorSelectedSet g) := by
  obtain ⟨s, hs⟩ := tensorSign_constant_of_flattened_rowMeasurable hg u hnot phi hrow
  let a := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector p hp
  let b := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector r hr
  let c := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector q hq
  let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .uv⟩
  refine ⟨frame, fun _ => boolSignEquiv.symm s, fun _ => false, fun _ => false, ?_⟩
  intro T
  change boolSignEquiv.symm (g T) = _
  rw [hs T]

/-- **Scalar classification, decomposable mixed case.**

The selected set of a pure-tensor-degree-one sign presented by a flattened mixed cross with
decomposable row direction `a ⊗ b` is measurable in one Segre frame. -/
theorem tensorSelectedSet_measurable_of_decomposable_mixedCross
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r) {q : ℕ}
    {g : TensorSpace p r q → Sign} (hg : IsBooleanTensorDegreeOne g)
    (a : NonzeroVector p) (b : NonzeroVector r) (c : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin (p * r) → F2) → Sign)
    (hcross : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) =
        Cross.mixedCross (tensorPairVector a.1 b.1) c.1
          (tensorPairVector_ne_zero a b) c.2 sigma phi psi M) :
    ∃ frame : TensorCrossFrame p r q, frame.Measurable (tensorSelectedSet g) := by
  classical
  obtain ⟨data, hdata, halign⟩ :=
    exists_aligned_incidenceUnion_for_mixedColumnSelectedSet
      p hp r hr hg a b c sigma phi psi hcross
  rcases halign with hrow | hcolumn
  · let frame : TensorCrossFrame p r q :=
      ⟨a, b, c, fun s => if s = sigma then .uv else .uw⟩
    refine ⟨frame, ?_⟩
    refine ⟨fun z => boolSignEquiv.symm (phi z),
      fun y => decide (data.SelectsAtom (.row a y)), fun _ => false, ?_⟩
    intro T
    let M := tensorFlattenUV p r q T
    let X := tensorContractW c.1 T
    have hgT := hcross M
    rw [Equiv.symm_apply_apply] at hgT
    have huv := rowReadout_tensorFlattenUV_tensorPairVector a.1 b.1 T
    have hcolumnReadout := matrixVectorEquiv_tensorContractW c.1 T
    by_cases hshared : dotProduct c.1 (tensorUVReadout a.1 b.1 T) = sigma
    · have hmatrix : dotProduct c.1
          (rowReadout (tensorPairVector a.1 b.1) M) = sigma := by
        rw [huv]
        exact hshared
      have hbranch := Cross.mixedCross_apply_of_branch_eq
        (tensorPairVector a.1 b.1) c.1 (tensorPairVector_ne_zero a b) c.2
          sigma phi psi M hmatrix
      change boolSignEquiv.symm (g T) = _
      rw [hgT, hbranch, huv]
      simp [TensorCrossFrame.sharedBit, frame, hshared]
    · have hmatrix : dotProduct c.1
          (rowReadout (tensorPairVector a.1 b.1) M) ≠ sigma := by
        rw [huv]
        exact hshared
      have hbranch := Cross.mixedCross_apply_of_branch_ne
        (tensorPairVector a.1 b.1) c.1 (tensorPairVector_ne_zero a b) c.2
          sigma phi psi M hmatrix
      have hXshared : dotProduct b.1 (rowReadout a.1 X) ≠ sigma := by
        rw [← tensorUWReadout_eq_rowReadout_contractW]
        rw [← dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout]
        exact hshared
      have hset : mixedColumnSelectedSet a b sigma psi X =
          boolSignEquiv.symm (psi (matrixVectorEquiv p r X)) := by
        simp [mixedColumnSelectedSet, hXshared]
      have hiff : boolSignEquiv.symm (psi (matrixVectorEquiv p r X)) = true ↔
          data.SelectsAtom (.row a (rowReadout a.1 X)) := by
        rw [← hset]
        exact mixedColumnSelectedSet_true_iff_selectsRowAtom
          a b sigma psi data hdata hrow X
      have hbool : boolSignEquiv.symm (psi (matrixVectorEquiv p r X)) =
          decide (data.SelectsAtom (.row a (rowReadout a.1 X))) := by
        cases hleft : boolSignEquiv.symm (psi (matrixVectorEquiv p r X)) <;>
          cases hright : decide (data.SelectsAtom (.row a (rowReadout a.1 X))) <;>
            simp_all
      change boolSignEquiv.symm (g T) = _
      rw [hgT, hbranch, ← hcolumnReadout, hbool]
      simp [TensorCrossFrame.sharedBit, frame, hshared, X,
        tensorUWReadout_eq_rowReadout_contractW]
  · let frame : TensorCrossFrame p r q :=
      ⟨a, b, c, fun s => if s = sigma then .uv else .vw⟩
    refine ⟨frame, ?_⟩
    refine ⟨fun z => boolSignEquiv.symm (phi z), fun _ => false,
      fun x => decide (data.SelectsAtom (.column b x)), ?_⟩
    intro T
    let M := tensorFlattenUV p r q T
    let X := tensorContractW c.1 T
    have hgT := hcross M
    rw [Equiv.symm_apply_apply] at hgT
    have huv := rowReadout_tensorFlattenUV_tensorPairVector a.1 b.1 T
    have hcolumnReadout := matrixVectorEquiv_tensorContractW c.1 T
    by_cases hshared : dotProduct c.1 (tensorUVReadout a.1 b.1 T) = sigma
    · have hmatrix : dotProduct c.1
          (rowReadout (tensorPairVector a.1 b.1) M) = sigma := by
        rw [huv]
        exact hshared
      have hbranch := Cross.mixedCross_apply_of_branch_eq
        (tensorPairVector a.1 b.1) c.1 (tensorPairVector_ne_zero a b) c.2
          sigma phi psi M hmatrix
      change boolSignEquiv.symm (g T) = _
      rw [hgT, hbranch, huv]
      simp [TensorCrossFrame.sharedBit, frame, hshared]
    · have hmatrix : dotProduct c.1
          (rowReadout (tensorPairVector a.1 b.1) M) ≠ sigma := by
        rw [huv]
        exact hshared
      have hbranch := Cross.mixedCross_apply_of_branch_ne
        (tensorPairVector a.1 b.1) c.1 (tensorPairVector_ne_zero a b) c.2
          sigma phi psi M hmatrix
      have hXshared : dotProduct a.1 (columnReadout X b.1) ≠ sigma := by
        rw [← tensorVWReadout_eq_columnReadout_contractW]
        rw [← dotProduct_tensorUVReadout_eq_dotProduct_tensorVWReadout]
        exact hshared
      have hset : mixedColumnSelectedSet a b sigma psi X =
          boolSignEquiv.symm (psi (matrixVectorEquiv p r X)) := by
        have hrowShared : dotProduct b.1 (rowReadout a.1 X) ≠ sigma := by
          rw [dotProduct_rowReadout_eq_dotProduct_columnReadout]
          exact hXshared
        simp [mixedColumnSelectedSet, hrowShared]
      have hiff : boolSignEquiv.symm (psi (matrixVectorEquiv p r X)) = true ↔
          data.SelectsAtom (.column b (columnReadout X b.1)) := by
        rw [← hset]
        exact mixedColumnSelectedSet_true_iff_selectsColumnAtom
          a b sigma psi data hdata hcolumn X
      have hbool : boolSignEquiv.symm (psi (matrixVectorEquiv p r X)) =
          decide (data.SelectsAtom (.column b (columnReadout X b.1))) := by
        cases hleft : boolSignEquiv.symm (psi (matrixVectorEquiv p r X)) <;>
          cases hright : decide (data.SelectsAtom (.column b (columnReadout X b.1))) <;>
            simp_all
      change boolSignEquiv.symm (g T) = _
      rw [hgT, hbranch, ← hcolumnReadout, hbool]
      simp [TensorCrossFrame.sharedBit, frame, hshared, X,
        tensorVWReadout_eq_columnReadout_contractW]

/-- A pure-tensor-degree-one flattened mixed cross with a nondecomposable row
direction absorbs into a pure flattened column sketch. -/
theorem exists_columnSketch_of_nondecomposable_mixedCross
    {p r q : ℕ} {g : TensorSpace p r q → Sign}
    (hg : IsBooleanTensorDegreeOne g) (u : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector u.1) (c : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign)
    (psi : (Fin (p * r) → F2) → Sign)
    (hcross : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) =
        Cross.mixedCross u.1 c.1 u.2 c.2 sigma phi psi M) :
    ∃ psi' : (Fin (p * r) → F2) → Sign,
      ∀ M : MatrixSpace (p * r) q,
        g ((tensorFlattenUV p r q).symm M) = psi' (columnReadout M c.1) := by
  classical
  let rowGate : (Fin q → F2) → ℝ :=
    rowBranchGate c.1 sigma (fun z => ((phi z : Sign) : ℝ))
  have hcoeffZero : ∀ w : Fin q → F2, w ≠ 0 → w ≠ c.1 →
      vectorFourierCoeff rowGate w = 0 := by
    intro w hwzero hwc
    let w' : NonzeroVector q := ⟨w, hwzero⟩
    let A : MatrixSpace (p * r) q := outerProduct u.1 w
    have hpureNot :
        ¬IsPureTensorFrequency ((tensorFlattenUV p r q).symm A) :=
      not_isPureTensorFrequency_unflatten_outerProduct u w' hnot
    have hgzero := hg ((tensorFlattenUV p r q).symm A) hpureNot
    rw [tensorFourierCoeff_comp_tensorFlattenUV_symm] at hgzero
    have hsplit : (fun M : MatrixSpace (p * r) q =>
        (g ((tensorFlattenUV p r q).symm M) : ℝ)) =
        fun M => rowGate (rowReadout u.1 M) +
          columnBranchGate u.1 sigma (fun z => ((psi z : Sign) : ℝ))
            (columnReadout M c.1) := by
      funext M
      rw [congrArg Subtype.val (hcross M)]
      exact mixedCross_eq_rowBranchGate_add_columnBranchGate
        u.1 c.1 u.2 c.2 sigma phi psi M
    rw [hsplit, matrixFourierCoeff_add] at hgzero
    have hcolumnZero : matrixFourierCoeff
        (fun M : MatrixSpace (p * r) q =>
          columnBranchGate u.1 sigma (fun z => ((psi z : Sign) : ℝ))
            (columnReadout M c.1)) A = 0 := by
      apply matrixFourierCoeff_comp_columnReadout_eq_zero_of_not_ruling
      intro x houter
      by_cases hx : x = 0
      · subst x
        have hAne : outerProduct u.1 w ≠ 0 := outerProduct_ne_zero u.2 hwzero
        apply hAne
        simpa [A, outerProduct] using houter
      · have hfactor :=
          (outerProduct_eq_outerProduct_iff u.2 hx hwzero c.2).1 houter
        exact hwc hfactor.2
    rw [hcolumnZero, add_zero] at hgzero
    rw [matrixFourierCoeff_comp_rowReadout] at hgzero
    exact hgzero
  have hgateConstant : ∀ y z : Fin q → F2,
      dotProduct c.1 y = sigma → dotProduct c.1 z = sigma →
        rowGate y = rowGate z := by
    intro y z hy hz
    have hyInversion := Boolean.fourierInversion
      (B := UniqueGames.dotPairing (ι := Fin q))
      UniqueGames.dotPairing_flip_nondegenerate rowGate y
    have hzInversion := Boolean.fourierInversion
      (B := UniqueGames.dotPairing (ι := Fin q))
      UniqueGames.dotPairing_flip_nondegenerate rowGate z
    calc
      rowGate y = ∑ w : Fin q → F2,
          vectorFourierCoeff rowGate w *
            Boolean.chi (UniqueGames.dotPairing (ι := Fin q)) w y :=
        hyInversion
      _ = ∑ w : Fin q → F2,
          vectorFourierCoeff rowGate w *
            Boolean.chi (UniqueGames.dotPairing (ι := Fin q)) w z := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases hwzero : w = 0
        · subst w
          simp
        · by_cases hwc : w = c.1
          · subst w
            have hdotEq : (∑ i, c.1 i * y i) = ∑ i, c.1 i * z i := by
              change dotProduct c.1 y = dotProduct c.1 z
              rw [hy, hz]
            simp only [Boolean.chi, UniqueGames.dotPairing_apply,
              UniqueGames.dot]
            rw [hdotEq]
          · rw [hcoeffZero w hwzero hwc]
            simp
      _ = rowGate z := hzInversion.symm
  obtain ⟨k, hck⟩ := exists_apply_eq_one_of_ne_zero c.2
  let y0 : Fin q → F2 := Pi.single k sigma
  have hy0 : dotProduct c.1 y0 = sigma := by
    simp [y0, dotProduct, Pi.single_apply, hck]
  let psi' : (Fin (p * r) → F2) → Sign := fun x =>
    if dotProduct u.1 x = sigma then phi y0 else psi x
  refine ⟨psi', ?_⟩
  intro M
  have hdot := dotProduct_rowReadout_eq_dotProduct_columnReadout u.1 c.1 M
  by_cases hbranch : dotProduct c.1 (rowReadout u.1 M) = sigma
  · have hcolumnBranch : dotProduct u.1 (columnReadout M c.1) = sigma := by
      rw [← hdot]
      exact hbranch
    rw [hcross M, Cross.mixedCross_apply_of_branch_eq
      u.1 c.1 u.2 c.2 sigma phi psi M hbranch]
    simp only [psi', hcolumnBranch, ite_true]
    apply Subtype.ext
    have hconstant := hgateConstant (rowReadout u.1 M) y0 hbranch hy0
    simpa [rowGate, rowBranchGate, hbranch, hy0] using hconstant
  · have hcolumnBranch : dotProduct u.1 (columnReadout M c.1) ≠ sigma := by
      rw [← hdot]
      exact hbranch
    rw [hcross M, Cross.mixedCross_apply_of_branch_ne
      u.1 c.1 u.2 c.2 sigma phi psi M hbranch]
    simp [psi', hcolumnBranch]

/-- A flattened column presentation represented by a matrix cross evaluates
on a tensor by applying that cross to the tensor's `W`-contraction. -/
theorem tensorValue_eq_columnCross_on_contractW
    {p r q : ℕ} {g : TensorSpace p r q → Sign}
    (c : NonzeroVector q) (psi : (Fin (p * r) → F2) → Sign)
    (C : Cross p r)
    (hcolumn : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) = psi (columnReadout M c.1))
    (hC : ∀ X : MatrixSpace p r, psi (matrixVectorEquiv p r X) = C X)
    (T : TensorSpace p r q) :
    g T = C (tensorContractW c.1 T) := by
  have hgT := hcolumn (tensorFlattenUV p r q T)
  rw [Equiv.symm_apply_apply] at hgT
  rw [hgT, ← matrixVectorEquiv_tensorContractW]
  exact hC (tensorContractW c.1 T)

/-- Every matrix cross governing a pure flattened column sketch becomes an
exact Segre-frame measurable set after contraction in the column direction. -/
theorem tensorSelectedSet_measurable_of_columnCross
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r) {q : ℕ}
    {g : TensorSpace p r q → Sign} (c : NonzeroVector q)
    (psi : (Fin (p * r) → F2) → Sign) (C : Cross p r)
    (hcolumn : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) = psi (columnReadout M c.1))
    (hC : ∀ X : MatrixSpace p r, psi (matrixVectorEquiv p r X) = C X) :
    ∃ frame : TensorCrossFrame p r q, frame.Measurable (tensorSelectedSet g) := by
  classical
  cases C with
  | rowSketch u phi =>
      by_cases hu : u = 0
      · subst u
        let a := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector p hp
        let b := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector r hr
        let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .uw⟩
        refine ⟨frame, fun _ => false, fun _ => boolSignEquiv.symm (phi 0),
          fun _ => false, ?_⟩
        intro T
        change boolSignEquiv.symm (g T) = _
        rw [tensorValue_eq_columnCross_on_contractW c psi
          (Cross.rowSketch 0 phi) hcolumn hC]
        have hzero : rowReadout 0 (tensorContractW c.1 T) = 0 := by
          funext j
          simp [rowReadout_apply]
        rw [Cross.rowSketch_apply, hzero]
      · let a : NonzeroVector p := ⟨u, hu⟩
        let b := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector r hr
        let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .uw⟩
        refine ⟨frame, fun _ => false, fun y => boolSignEquiv.symm (phi y),
          fun _ => false, ?_⟩
        intro T
        change boolSignEquiv.symm (g T) = _
        rw [tensorValue_eq_columnCross_on_contractW c psi
          (Cross.rowSketch u phi) hcolumn hC]
        simp [frame, a, tensorUWReadout_eq_rowReadout_contractW]
  | columnSketch v omega =>
      by_cases hv : v = 0
      · subst v
        let a := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector p hp
        let b := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector r hr
        let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .vw⟩
        refine ⟨frame, fun _ => false, fun _ => false,
          fun _ => boolSignEquiv.symm (omega 0), ?_⟩
        intro T
        change boolSignEquiv.symm (g T) = _
        rw [tensorValue_eq_columnCross_on_contractW c psi
          (Cross.columnSketch 0 omega) hcolumn hC]
        have hzero : columnReadout (tensorContractW c.1 T) 0 = 0 := by
          funext i
          simp [columnReadout_apply]
        rw [Cross.columnSketch_apply, hzero]
      · let a := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector p hp
        let b : NonzeroVector r := ⟨v, hv⟩
        let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .vw⟩
        refine ⟨frame, fun _ => false, fun _ => false,
          fun x => boolSignEquiv.symm (omega x), ?_⟩
        intro T
        change boolSignEquiv.symm (g T) = _
        rw [tensorValue_eq_columnCross_on_contractW c psi
          (Cross.columnSketch v omega) hcolumn hC]
        simp [frame, b, tensorVWReadout_eq_columnReadout_contractW]
  | mixedCross u v hu hv sigma phi omega =>
      let a : NonzeroVector p := ⟨u, hu⟩
      let b : NonzeroVector r := ⟨v, hv⟩
      let frame : TensorCrossFrame p r q :=
        ⟨a, b, c, fun s => if s = sigma then .uw else .vw⟩
      refine ⟨frame, fun _ => false, fun y => boolSignEquiv.symm (phi y),
        fun x => boolSignEquiv.symm (omega x), ?_⟩
      intro T
      by_cases hshared : dotProduct c.1 (tensorUVReadout u v T) = sigma
      · have hmatrix : dotProduct v
            (rowReadout u (tensorContractW c.1 T)) = sigma := by
          rw [← tensorUWReadout_eq_rowReadout_contractW]
          rw [← dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout]
          exact hshared
        have hbranch := Cross.mixedCross_apply_of_branch_eq
          u v hu hv sigma phi omega (tensorContractW c.1 T) hmatrix
        change boolSignEquiv.symm (g T) = _
        rw [tensorValue_eq_columnCross_on_contractW c psi
          (Cross.mixedCross u v hu hv sigma phi omega) hcolumn hC, hbranch]
        simp [frame, a, b, TensorCrossFrame.sharedBit, hshared,
          tensorUWReadout_eq_rowReadout_contractW]
      · have hmatrix : dotProduct v
            (rowReadout u (tensorContractW c.1 T)) ≠ sigma := by
          rw [← tensorUWReadout_eq_rowReadout_contractW]
          rw [← dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout]
          exact hshared
        have hbranch := Cross.mixedCross_apply_of_branch_ne
          u v hu hv sigma phi omega (tensorContractW c.1 T) hmatrix
        change boolSignEquiv.symm (g T) = _
        rw [tensorValue_eq_columnCross_on_contractW c psi
          (Cross.mixedCross u v hu hv sigma phi omega) hcolumn hC, hbranch]
        simp [frame, a, b, TensorCrossFrame.sharedBit, hshared,
          tensorVWReadout_eq_columnReadout_contractW]

/-- **Scalar classification, pure-column case.**

The selected set of a pure-tensor-degree-one sign presented as a flattened
column sketch is measurable in one Segre frame. -/
theorem tensorSelectedSet_measurable_of_columnSketch
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r) {q : ℕ}
    {g : TensorSpace p r q → Sign} (hg : IsBooleanTensorDegreeOne g)
    (c : NonzeroVector q) (psi : (Fin (p * r) → F2) → Sign)
    (hcolumn : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) = psi (columnReadout M c.1)) :
    ∃ frame : TensorCrossFrame p r q, frame.Measurable (tensorSelectedSet g) := by
  obtain ⟨G, hG⟩ := exists_geometricCross_for_tensorColumnLabel
    p hp r hg c psi hcolumn
  apply tensorSelectedSet_measurable_of_columnCross
    p hp r hr c psi G.toCross hcolumn
  intro X
  rw [GeometricCross.toCross_apply]
  exact hG X

/-- **Scalar classification, nondecomposable mixed case.**

The selected set of a pure-tensor-degree-one sign presented by a flattened mixed cross with
nondecomposable row direction is measurable in one Segre frame: by
`exists_columnSketch_of_nondecomposable_mixedCross` the presentation is a pure column sketch,
which `tensorSelectedSet_measurable_of_columnSketch` classifies. -/
theorem tensorSelectedSet_measurable_of_nondecomposable_mixedCross
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r) {q : ℕ}
    {g : TensorSpace p r q → Sign} (hg : IsBooleanTensorDegreeOne g)
    (u : NonzeroVector (p * r)) (hnot : ¬IsTensorPairVector u.1)
    (c : NonzeroVector q) (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin (p * r) → F2) → Sign)
    (hcross : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) =
        Cross.mixedCross u.1 c.1 u.2 c.2 sigma phi psi M) :
    ∃ frame : TensorCrossFrame p r q, frame.Measurable (tensorSelectedSet g) := by
  obtain ⟨psi', hcolumn⟩ := exists_columnSketch_of_nondecomposable_mixedCross
    hg u hnot c sigma phi psi hcross
  exact tensorSelectedSet_measurable_of_columnSketch
    p hp r hr hg c psi' hcolumn

/-- **Scalar Segre-set classification.**

Every Boolean tensor sign with Fourier support only at zero and nonzero pure
tensors has a selected set measurable in one Segre frame. -/
theorem tensorSelectedSet_measurable
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q) {g : TensorSpace p r q → Sign}
    (hg : IsBooleanTensorDegreeOne g) :
    ∃ frame : TensorCrossFrame p r q, frame.Measurable (tensorSelectedSet g) := by
  have hflat := hg.matrixDegreeOne_flattenUV
  have hpr : 1 ≤ p * r := Nat.mul_pos hp hr
  obtain ⟨C, hC⟩ :=
    (isBooleanMatrixDegreeOne_iff_isGeneralizedCross
      (p * r) hpr q
        (fun M : MatrixSpace (p * r) q =>
          g ((tensorFlattenUV p r q).symm M))).1 hflat
  cases C with
  | rowSketch u phi =>
      have hrow : ∀ M : MatrixSpace (p * r) q,
          g ((tensorFlattenUV p r q).symm M) = phi (rowReadout u M) := by
        intro M
        calc
          g ((tensorFlattenUV p r q).symm M) = Cross.rowSketch u phi M := hC M
          _ = phi (rowReadout u M) := Cross.rowSketch_apply u phi M
      by_cases hu : u = 0
      · subst u
        let a := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector p hp
        let b := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector r hr
        let c := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector q hq
        let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .uv⟩
        refine ⟨frame, fun _ => boolSignEquiv.symm (phi 0), fun _ => false,
          fun _ => false, ?_⟩
        intro T
        have hgT := hrow (tensorFlattenUV p r q T)
        rw [Equiv.symm_apply_apply] at hgT
        have hzero : rowReadout 0 (tensorFlattenUV p r q T) = 0 := by
          funext k
          simp [rowReadout_apply]
        change boolSignEquiv.symm (g T) = _
        rw [hgT, hzero]
      · let u' : NonzeroVector (p * r) := ⟨u, hu⟩
        by_cases hpair : IsTensorPairVector u
        · obtain ⟨a, b, hab⟩ := hpair
          apply tensorSelectedSet_measurable_of_decomposable_rowSketch
            a b phi
          · intro M
            rw [hrow M, hab]
          · exact TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector q hq
        · exact tensorSelectedSet_measurable_of_nondecomposable_rowSketch
            p hp r hr q hq hg u' hpair phi hrow
  | columnSketch v psi =>
      have hcolumn : ∀ M : MatrixSpace (p * r) q,
          g ((tensorFlattenUV p r q).symm M) = psi (columnReadout M v) := by
        intro M
        calc
          g ((tensorFlattenUV p r q).symm M) = Cross.columnSketch v psi M := hC M
          _ = psi (columnReadout M v) := Cross.columnSketch_apply v psi M
      by_cases hv : v = 0
      · subst v
        let a := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector p hp
        let b := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector r hr
        let c := TensorIncidenceAtom.tensorFirstCoordinateNonzeroVector q hq
        let frame : TensorCrossFrame p r q := ⟨a, b, c, fun _ => .uv⟩
        refine ⟨frame, fun _ => boolSignEquiv.symm (psi 0), fun _ => false,
          fun _ => false, ?_⟩
        intro T
        have hgT := hcolumn (tensorFlattenUV p r q T)
        rw [Equiv.symm_apply_apply] at hgT
        have hzero : columnReadout (tensorFlattenUV p r q T) 0 = 0 := by
          funext n
          simp [columnReadout_apply]
        change boolSignEquiv.symm (g T) = _
        rw [hgT, hzero]
      · let c : NonzeroVector q := ⟨v, hv⟩
        exact tensorSelectedSet_measurable_of_columnSketch
          p hp r hr hg c psi hcolumn
  | mixedCross u v hu hv sigma phi psi =>
      let u' : NonzeroVector (p * r) := ⟨u, hu⟩
      let c : NonzeroVector q := ⟨v, hv⟩
      have hcross : ∀ M : MatrixSpace (p * r) q,
          g ((tensorFlattenUV p r q).symm M) =
            Cross.mixedCross u v hu hv sigma phi psi M := by
        exact hC
      by_cases hpair : IsTensorPairVector u
      · obtain ⟨a, b, hab⟩ := hpair
        subst u
        exact tensorSelectedSet_measurable_of_decomposable_mixedCross
          p hp r hr hg a b c sigma phi psi hcross
      · exact tensorSelectedSet_measurable_of_nondecomposable_mixedCross
          p hp r hr hg u' hpair c sigma phi psi hcross

end
end Grassmann.BilinearForms
