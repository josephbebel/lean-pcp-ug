import Grassmann.Pseudorandom.Eq30.FirstRow
import Grassmann.Pseudorandom.Eq30.SecondRow
import Grassmann.Pseudorandom.Eq30.ThirdRow
import Grassmann.Pseudorandom.Eq30.Diagonal.RestrictedRowPullback
import Grassmann.Pseudorandom.Eq30.Diagonal.Step1SignedPaperReindex

/-!
# Equation (29) representatives with the common R background

The first three normalized rows must expose the same physical
first-three-intersection assignment before the signed equation-(29) reindex.
This file transports the two-family physical normalizations to paper
coordinates while retaining both their existing K-source laws and their exact
`rRows` static readout laws.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

/-- Restrict a paper row to the literal common `rRows` static coordinates. -/
def Basis26.NormalForm.paperRRowsMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (C : FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    (Fin idx.1 → F2) →ₗ[F2] (data.RRowsIndex → F2) :=
  (LinearMap.funLeft F2 F2 (rRowsStaticIndex data)).comp
    (data.paperStaticMap C)

/-- Transport to paper coordinates preserves the exact common `rRows`
readout of a physical row. -/
theorem Basis26.NormalForm.paperRRowsMap_paperRow
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (C : FullRowRankMap
      (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
    data.paperRRowsMap (data.paperRow hnormal C) =
      data.rRowsStaticReadout.comp
        ((C : FullRowRankMap
            (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
          (Fin idx.1 → F2) →ₗ[F2]
            (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) := by
  apply LinearMap.ext
  intro source
  funext j
  unfold Basis26.NormalForm.paperRRowsMap
    Basis26.NormalForm.paperStaticMap
    Basis26.NormalForm.paperRow
    Basis26.NormalForm.rRowsStaticReadout
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply,
    FullRowRankMap.coe_codomainLinEquivAction, LinearEquiv.coe_toLinearMap,
    LinearMap.pi_apply, Finsupp.lapply_apply]
  exact data.paperCoordinateEquiv_apply_split hnormal
    (((C : FullRowRankMap
        (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
      (Fin idx.1 → F2) →ₗ[F2]
        (Fin (FullRowRankMap.fourRowSpaceDim A) → F2)) source)
    (Sum.inl (rRowsStaticIndex data j))

/-- Form-(18) coordinates have no contribution at a first-three-intersection
coordinate when they are embedded in the full-variable summand. -/
theorem Basis26.NormalForm.basis26CoordinateChange_full_firstKernel_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (full : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
      A data.U →₀ F2)
    (firstKernel : data.RRowsIndex) :
    data.basis26CoordinateChange
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) full)
        (data.source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inr firstKernel))) = 0 := by
  rw [Basis26.NormalForm.basis26CoordinateChange, LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables]
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rw [Equiv.symm_apply_apply]
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨coordinate, hcoordinate⟩
  cases hcoordinate

/-- The semantic Step-1 coefficient shear fixes every literal common
`rRows` static coordinate. -/
theorem Basis26.NormalForm.step1SemanticCoefficientEquivFun_rRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : data.source.simultaneousSplitIndex A → F2)
    (j : data.RRowsIndex) :
    data.step1SemanticCoefficientEquivFun coefficient
        (Sum.inl (data.rRowsStaticIndex j)) =
      coefficient (Sum.inl (data.rRowsStaticIndex j)) := by
  let raw := data.basis26CoordinateChange.symm
    ((Finsupp.linearEquivFunOnFinite F2 F2
      (data.source.simultaneousSplitIndex A)).symm coefficient)
  change data.basis26CoordinateChange
      (data.step1Form18CoefficientEquiv raw)
        (Sum.inl (data.rRowsStaticIndex j)) = _
  rw [data.step1Form18CoefficientEquiv_eq_add]
  rw [map_add, Finsupp.add_apply]
  have hcorrection :
      data.basis26CoordinateChange
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (FinePartition.Step1.step1AmbientNilpotent A
              data.source.finePartition
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2 raw).1)).1)))
          (Sum.inl (data.rRowsStaticIndex j)) = 0 := by
    exact data.basis26CoordinateChange_full_firstKernel_eq_zero _ j
  rw [hcorrection, add_zero]
  exact congrArg
    (fun value => value (Sum.inl (data.rRowsStaticIndex j)))
    (data.basis26CoordinateChange.apply_symm_apply
      ((Finsupp.linearEquivFunOnFinite F2 F2
        (data.source.simultaneousSplitIndex A)).symm coefficient))

/-- Step 1 also fixes the common `rRows` coordinates after conjugation to
the complete paper-coordinate carrier. -/
theorem Basis26.NormalForm.step1PaperCoordinateEquiv_rRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coefficient : Fin data.paperDimension → F2)
    (j : data.RRowsIndex) :
    data.step1PaperCoordinateEquiv coefficient
        (data.paperSplit.symm (Sum.inl (data.rRowsStaticIndex j))) =
      coefficient
        (data.paperSplit.symm (Sum.inl (data.rRowsStaticIndex j))) := by
  let splitEquiv :=
    LinearEquiv.funCongrLeft F2 F2 data.paperSplit.symm
  have hsplitSymm :
      splitEquiv.symm =
        LinearEquiv.funCongrLeft F2 F2 data.paperSplit := by
    ext value coordinate
    rfl
  change splitEquiv.symm
      (data.step1SemanticCoefficientEquivFun (splitEquiv coefficient))
        (data.paperSplit.symm
          (Sum.inl (data.rRowsStaticIndex j))) = _
  rw [hsplitSymm]
  rw [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    data.paperSplit.apply_symm_apply]
  rw [data.step1SemanticCoefficientEquivFun_rRows]
  simp [splitEquiv, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- Applying the simultaneous Step-1 paper recoordination preserves the
exact common `rRows` readout of every row. -/
theorem Basis26.NormalForm.paperRRowsMap_step1PaperRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (rows : Fin 4 →
      FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (s : Fin 4) :
    data.paperRRowsMap (MainTheorem.Eq30.step1PaperRows data rows s) =
      data.paperRRowsMap (rows s) := by
  apply LinearMap.ext
  intro source
  funext j
  unfold Basis26.NormalForm.paperRRowsMap
    Basis26.NormalForm.paperStaticMap
    MainTheorem.Eq30.step1PaperRows
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply,
    FullRowRankMap.coe_codomainLinEquivAction]
  exact data.step1PaperCoordinateEquiv_rRows
    (((rows s :
        FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
      (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) source) j

namespace MainTheorem.Eq30

/-- The first paper row has its existing K1 display and the exact shared
`rRows` static display in one representative. -/
theorem exists_firstRowRepresentative_withRRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C1 : FullRowRankMap (Fin idx.1) (Fin data.paperDimension),
      C1.rowSpace = (data.paperRows hnormal 0).rowSpace ∧
        data.paperLiveMap C1 =
          (Basis26.FirstRow.k1Map data).comp
            (Basis26.FirstRow.sourceMap data) ∧
        data.paperRRowsMap C1 =
          LinearMap.funLeft F2 F2 (Basis26.FirstRow.rRowsSourceRows data) := by
  rcases Basis26.FirstRow.exists_normalized_withRRows data hnormal with
    ⟨C1, hC1Row, hC1Live, hC1R, -⟩
  refine ⟨data.paperRow hnormal C1, ?_, ?_, ?_⟩
  · change (data.paperRow hnormal C1).rowSpace =
      (data.paperRow hnormal (data.HN.normalForm.C 0)).rowSpace
    rw [data.paperRow_rowSpace, data.paperRow_rowSpace]
    rw [hC1Row, data.HN.normalForm.rowSpace_eq]
  · apply LinearMap.ext
    intro x
    funext live
    rw [data.paperLiveMap_paperRow_apply]
    unfold Basis26.NormalForm.physicalLiveMap
    exact congrFun (LinearMap.congr_fun hC1Live x) live
  · rw [data.paperRRowsMap_paperRow hnormal]
    exact hC1R

/-- The second paper row has its existing K2 display and the exact shared
`rRows` static display in one representative. -/
theorem exists_secondRowRepresentative_withRRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C2 : FullRowRankMap (Fin idx.1) (Fin data.paperDimension),
      C2.rowSpace = (data.paperRows hnormal 1).rowSpace ∧
        data.paperLiveMap C2 =
          (Basis26.SecondRow.k2Map data).comp
            (Basis26.SecondRow.sourceMap data hnormal) ∧
        data.paperRRowsMap C2 =
          LinearMap.funLeft F2 F2 (Basis26.SecondRow.rRowsSourceRows data) := by
  rcases Basis26.SecondRow.exists_normalized_withRRows data hnormal with
    ⟨C2, hC2Row, hC2Live, hC2R, -⟩
  refine ⟨data.paperRow hnormal C2, ?_, ?_, ?_⟩
  · change (data.paperRow hnormal C2).rowSpace =
      (data.paperRow hnormal (data.HN.normalForm.C 1)).rowSpace
    rw [data.paperRow_rowSpace, data.paperRow_rowSpace]
    rw [hC2Row, data.HN.normalForm.rowSpace_eq]
  · apply LinearMap.ext
    intro x
    funext live
    rw [data.paperLiveMap_paperRow_apply]
    unfold Basis26.NormalForm.physicalLiveMap
    exact congrFun (LinearMap.congr_fun hC2Live x) live
  · rw [data.paperRRowsMap_paperRow hnormal]
    exact hC2R

/-- The third paper row has its existing K3 display and the exact shared
`rRows` static display in one representative. -/
theorem exists_thirdRowRepresentative_withRRows
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    ∃ C3 : FullRowRankMap (Fin idx.1) (Fin data.paperDimension),
      C3.rowSpace = (data.paperRows hnormal 2).rowSpace ∧
        data.paperLiveMap C3 =
          (Basis26.ThirdRow.k3Map data).comp
            (Basis26.ThirdRow.sourceMap data hnormal) ∧
        data.paperRRowsMap C3 =
          LinearMap.funLeft F2 F2 (Basis26.ThirdRow.rRowsSourceRows data) := by
  rcases Basis26.ThirdRow.exists_normalized_withRRows data hnormal with
    ⟨C3, hC3Row, hC3Live, hC3R, -⟩
  refine ⟨data.paperRow hnormal C3, ?_, ?_, ?_⟩
  · change (data.paperRow hnormal C3).rowSpace =
      (data.paperRow hnormal (data.HN.normalForm.C 2)).rowSpace
    rw [data.paperRow_rowSpace, data.paperRow_rowSpace]
    rw [hC3Row, data.HN.normalForm.rowSpace_eq]
  · apply LinearMap.ext
    intro x
    funext live
    rw [data.paperLiveMap_paperRow_apply]
    unfold Basis26.NormalForm.physicalLiveMap
    exact congrFun (LinearMap.congr_fun hC3Live x) live
  · rw [data.paperRRowsMap_paperRow hnormal]
    exact hC3R

end MainTheorem.Eq30

end Grassmann.Pseudorandom
