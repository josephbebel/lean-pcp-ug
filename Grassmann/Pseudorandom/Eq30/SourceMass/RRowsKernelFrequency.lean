import Grassmann.Pseudorandom.FourCorrelation.RowRepresentatives
import Grassmann.Pseudorandom.Eq30.FourthCoordinate.Step1KernelRefinedPaperAggregate

/-!
# The retained fourth-row frequency on the common R background

This is the projected coefficient-map truth gate used by the signed
equation-(29) carrier reindex.  It identifies the canonical fourth paper
row's literal common-`R` readout with the `R` restriction of the M4 kernel
graph, without asserting that the remaining static coordinates vanish.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

namespace MainTheorem.Eq30

/-- Restrict the retained fourth-row kernel source to the common `R`
background. -/
noncomputable def fourthKernelRRowsSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2] (data.RRowsIndex → F2) :=
  (LinearMap.funLeft F2 F2
    (fun j : data.RRowsIndex =>
      (Sum.inr j : step1KernelBackgroundIndex data))).comp
    (fourthKernelBackgroundSourceMap data hnormal)

/-- The Step-1 quotient source has no literal common-`R` coordinate. -/
theorem step1FourthSemanticSourceMap_rRows_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (sourceFrequency : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → F2)
    (j : data.RRowsIndex) :
    data.step1FourthSemanticSourceMap sourceFrequency
        (Sum.inl (data.rRowsStaticIndex j)) = 0 := by
  unfold Basis26.NormalForm.step1FourthSemanticSourceMap
    Basis26.NormalForm.fourthRawForm18SourceMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [data.step1Form18CoefficientEquiv_eq_add]
  rw [map_add, Finsupp.linearEquivFunOnFinite_apply, Finsupp.add_apply]
  rw [← Finsupp.embDomain_eq_mapDomain]
  have hzero (full :
      NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
        A data.U →₀ F2) :
      data.basis26CoordinateChange
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) full)
          (Sum.inl (data.rRowsStaticIndex j)) = 0 := by
    have hroute :
        data.source.simultaneousStaticLiveEquiv A
            (Sum.inl (Sum.inr j)) =
          Sum.inl (data.rRowsStaticIndex j) := by
      rfl
    rw [← hroute]
    exact data.basis26CoordinateChange_full_firstKernel_eq_zero full j
  have hbase := hzero
    ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
      A data.hPairDis).subtype
        ((Basis26.FourthRow.liveStaticCoefficientBasis
          data.source.sharedA2 data.source.finePartition).equivFun.symm
            sourceFrequency))
  rw [hbase, zero_add]
  exact hzero _

/-- The quotient part of the canonical M4 coefficient has no literal
common-`R` coordinate. -/
theorem fourthSemanticSourceMap_rRows_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2)
    (j : data.RRowsIndex) :
    data.fourthSemanticSourceMap
        (data.fourthCoefficientSourceMap hnormal source)
        (Sum.inl (data.rRowsStaticIndex j)) = 0 := by
  unfold Basis26.NormalForm.fourthSemanticSourceMap
    Basis26.NormalForm.fourthRawForm18SourceMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [Finsupp.linearEquivFunOnFinite_apply]
  rw [← Finsupp.embDomain_eq_mapDomain]
  have hroute :
      data.source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inr j)) =
        Sum.inl (data.rRowsStaticIndex j) := by
    rfl
  rw [← hroute]
  exact data.basis26CoordinateChange_full_firstKernel_eq_zero _ j

/-- On the common first-three background, the canonical Step-1 fourth paper
row is exactly the retained M4 kernel remainder. -/
theorem paperRRowsMap_step1Fourth_eq_kernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    data.paperRRowsMap
        (step1PaperRows data (data.paperRows hnormal) 3) =
      fourthKernelRRowsSourceMap data hnormal := by
  rw [data.paperRRowsMap_step1PaperRows]
  apply LinearMap.ext
  intro source
  funext j
  unfold Basis26.NormalForm.paperRRowsMap
    Basis26.NormalForm.paperStaticMap
    fourthKernelRRowsSourceMap
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply]
  change paperFourthSemanticSourceMap data hnormal source
      (Sum.inl (data.rRowsStaticIndex j)) = _
  rw [paperFourthSemanticSourceMap_eq_add_kernel]
  rw [Pi.add_apply]
  rw [fourthSemanticSourceMap_rRows_eq_zero data hnormal source j, zero_add]
  exact fourthKernelSemanticSourceMap_apply_staticLiveEquiv
    data hnormal source (Sum.inl (Sum.inr j))

end MainTheorem.Eq30

end Grassmann.Pseudorandom
