import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.FourthCoordinate.Step1CompleteStaticGuard
import Grassmann.Pseudorandom.Eq30.FourthStep1.SemanticFrequency
import Grassmann.Pseudorandom.Lemma72.Kernel.PairCharacterCovariance

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

namespace MainTheorem.Eq30

/-!
## Frontier audit: TR18-006 equations (29)--(30), Milestone B

The direct consumer is
`MainTheorem.Eq30.abs_cleanCoefficientAggregate_le_paperRolePostDelta`.
The source is the complete signed average defining
`signedBatchDiagonal data hnormal B F (step1PaperRows data rows)`: all five
static batches, all eleven paper roles, `fourthStatic`, the complete M4
source, and all four coefficient signs remain present.  The exact
normalization below still contains the complete M4 quotient source together
with its intersection-kernel frequency; it is not yet
`paperRoleCoefficientProductAtStatic`.

The paper operation order is: apply Step 1 to the complete four-row carrier;
combine the four static characters; use the equation-(29) live-zero
condition and the proved complete static-guard covariance; jointly reindex
the two intersection backgrounds, the paper roles, and `fourthStatic`;
cancel the resulting kernel character; fold `fourthStatic` to genuine K4;
then take the first absolute value.  The variables still averaged during the
new step are the complete static assignment (in particular `g` and `rRows`),
all roles, and `fourthStatic`.  Taking an absolute value, folding M4, or
fixing a role before the joint reindex would lose the signed cancellation.

The Lean source objects are `signedBatchDiagonal`, `translatedSource`,
`step1PaperRows`, and the kernel-refined coefficient below.  The intended
target objects are the same genuine M1--M3 coefficients plus the complete M4
quotient/kernel factor; only after the cancellation may the existing theorem
`sum_fourthStatic_fourierCoeff_restrictedPaperRowFactor` be consumed.  The
retired fingerprints remain a K4-only primal pullback, fixed-role support,
arbitrary weights, full four-source expansion/refolding, and pointwise
independence of the M1--M3 residual shifts from `fourthStatic`.
-/

/-- The two intersection-frequency backgrounds retained by Step 1. -/
abbrev step1KernelBackgroundIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (_data : Basis26.NormalForm A) :=
  Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))

/-- The part of the outer static core after removing the two intersection
backgrounds.  The private Delta/Omega, GammaBar, and Psi batches remain
outside this carrier and are never fixed by this split. -/
abbrev step1KernelCoreRestIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  (Fin (NormalForm.BlockCounts.coreIntersectionCount A) ⊕
      Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)) ⊕
    Fin (NormalForm.BlockCounts.pureRightCount A)

/-- Reassociate the outer static core as the two kernel backgrounds followed
by every other core coordinate. -/
def step1KernelCoreIndexEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    CleanKStaticCoreIndex
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) ≃
      step1KernelBackgroundIndex data ⊕
        step1KernelCoreRestIndex data :=
  (Equiv.sumCongr
      (Equiv.sumAssoc
        (step1KernelBackgroundIndex data)
        (Fin (NormalForm.BlockCounts.coreIntersectionCount A))
        (Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)))
      (Equiv.refl
        (Fin (NormalForm.BlockCounts.pureRightCount A)))).trans
    (Equiv.sumAssoc
      (step1KernelBackgroundIndex data)
      (Fin (NormalForm.BlockCounts.coreIntersectionCount A) ⊕
        Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis))
      (Fin (NormalForm.BlockCounts.pureRightCount A)))

/-- Assignment-level split of the outer static core. -/
def step1KernelCoreAssignmentEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*}
    (data : Basis26.NormalForm A) :
    CleanKStaticCoreAssignment V
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) ≃
      HVertex (step1KernelBackgroundIndex data) V ×
        HVertex (step1KernelCoreRestIndex data) V :=
  (Equiv.arrowCongr (step1KernelCoreIndexEquiv data)
      (Equiv.refl V)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- All outer variables except the two intersection-background assignments. -/
abbrev step1KernelOuterRest
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) (V : Type*) :=
  (HVertex (step1KernelCoreRestIndex data) V ×
      CleanKStaticOmegaAssignment V data.source.omega1Count
        data.source.omega2Count) ×
    CleanKStaticOmegaAssignment V data.source.omega1Count
      data.source.omega2Count

/-- Split `StaticOuter` into the two shared intersection backgrounds and all
remaining outer variables. -/
def step1KernelOuterEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*}
    (data : Basis26.NormalForm A) :
    MainTheorem.Eq30.StaticOuter data V ≃
      HVertex (step1KernelBackgroundIndex data) V ×
        step1KernelOuterRest data V :=
  let splitCore := step1KernelCoreAssignmentEquiv (V := V) data
  let splitOuter := Equiv.prodCongr
    (Equiv.prodCongr splitCore (Equiv.refl _)) (Equiv.refl _)
  splitOuter.trans <|
    (Equiv.prodCongr (Equiv.prodAssoc _ _ _) (Equiv.refl _)).trans <|
      Equiv.prodAssoc _ _ _

/-- The complete semantic coefficient map of the canonical fourth paper row. -/
noncomputable def paperFourthSemanticSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      (data.source.simultaneousSplitIndex A → F2) :=
  (LinearMap.funLeft F2 F2 data.paperSplit.symm).comp
    (MainTheorem.Boundary.commonAmbientCoeffMap
      (data.paperRows hnormal) 3)

/-- The canonical fourth paper row in the complete form-(18) ambient
coefficient carrier, before either intersection quotient. -/
noncomputable def paperFourthRawSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex →₀ F2) :=
  (NormalForm.ambientBasis A hnormal data.hPairDis data.hUsup).repr.toLinearMap.comp
    (data.HN.coeffMap 3)

/-- The raw intersection-kernel remainder discarded by the two Section 5.1
quotients.  Over `F2`, subtraction is addition. -/
noncomputable def fourthKernelRawSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex →₀ F2) :=
  paperFourthRawSourceMap data hnormal +
    data.fourthRawForm18SourceMap.comp
      (data.fourthCoefficientSourceMap hnormal)

/-- The part of the canonical fourth-row semantic source lost by the two
intersection quotients.  Over `F2`, subtraction is addition. -/
noncomputable def fourthKernelSemanticSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      (data.source.simultaneousSplitIndex A → F2) :=
  paperFourthSemanticSourceMap data hnormal +
    data.fourthSemanticSourceMap.comp
      (data.fourthCoefficientSourceMap hnormal)

theorem paperFourthSemanticSourceMap_eq_add_kernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2) :
    paperFourthSemanticSourceMap data hnormal source =
      data.fourthSemanticSourceMap
          (data.fourthCoefficientSourceMap hnormal source) +
        fourthKernelSemanticSourceMap data hnormal source := by
  unfold fourthKernelSemanticSourceMap
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  symm
  calc
    _ = paperFourthSemanticSourceMap data hnormal source +
        (data.fourthSemanticSourceMap
          (data.fourthCoefficientSourceMap hnormal source) +
        data.fourthSemanticSourceMap
          (data.fourthCoefficientSourceMap hnormal source)) := by ac_rfl
    _ = _ := by rw [add_self_eq_zero_of_f2, add_zero]

theorem fourthSemanticSourceMap_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → F2)
    (live : data.source.simultaneousLiveIndex) :
    data.fourthSemanticSourceMap source (Sum.inr live) =
      data.source.fourthSourceLiveMap A hnormal data.hUsup source live := by
  unfold Basis26.NormalForm.fourthSemanticSourceMap
    Basis26.NormalForm.fourthRawForm18SourceMap
    Basis26.Source.fourthSourceLiveMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [Finsupp.linearEquivFunOnFinite_apply]
  rw [Basis26.NormalForm.basis26CoordinateChange]
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    ← Finsupp.embDomain_eq_mapDomain,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables]
  unfold Basis26.Source.fourthCoefficientLiveMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [Finsupp.linearEquivFunOnFinite_apply]
  rw [Finsupp.embDomain_eq_mapDomain]
  rfl

theorem paperFourthSemanticSourceMap_live
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2)
    (live : data.source.simultaneousLiveIndex) :
    paperFourthSemanticSourceMap data hnormal source (Sum.inr live) =
      data.source.fourthSourceLiveMap A hnormal data.hUsup
        (data.fourthCoefficientSourceMap hnormal source) live := by
  change data.paperLiveMap (data.paperRows hnormal 3) source live = _
  have hmap := LinearMap.congr_fun
    (data.paperLiveMap_fourth_factorization hnormal) source
  exact congrFun hmap live

theorem fourthKernelSemanticSourceMap_live_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2)
    (live : data.source.simultaneousLiveIndex) :
    fourthKernelSemanticSourceMap data hnormal source
        (Sum.inr live) = 0 := by
  unfold fourthKernelSemanticSourceMap
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply]
  rw [paperFourthSemanticSourceMap_live,
    fourthSemanticSourceMap_live]
  exact add_self_eq_zero_of_f2 _

theorem fourthKernelRawSourceMap_full_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2) :
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2
          (fourthKernelRawSourceMap data hnormal source)).1)).1 = 0 := by
  unfold fourthKernelRawSourceMap paperFourthRawSourceMap
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  rw [map_add, Prod.fst_add, map_add, Prod.fst_add]
  let physical := data.fourthSourceToPhysical source
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
      data.source.finePartition).equivFun.symm
        (data.fourthCoefficientSourceMap hnormal source)
  have hphysical :
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2
            ((NormalForm.ambientBasis A hnormal data.hPairDis data.hUsup).repr
              (data.HN.coeffMap 3 source))).1)).1 =
        (Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
          data.hUsup physical).1 := by
    exact Basis26.FourthRow.physical_fullVariableCoordinates
      A hnormal data.hUsup physical
  have hcoefficient :
      coefficient = Basis26.FourthRow.physicalToCoefficient
        A hnormal data.hPairDis data.hUsup physical := by
    unfold coefficient physical Basis26.NormalForm.fourthCoefficientSourceMap
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.symm_apply_apply]
  have hraw :
      data.fourthRawForm18SourceMap
          (data.fourthCoefficientSourceMap hnormal source) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
            A data.hPairDis).subtype coefficient) := by
    unfold Basis26.NormalForm.fourthRawForm18SourceMap coefficient
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.embDomain_eq_mapDomain]
    rfl
  have hrawFull :
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2
            (data.fourthRawForm18SourceMap
              (data.fourthCoefficientSourceMap hnormal source))).1)).1 =
        coefficient.1 := by
    rw [hraw]
    ext coordinate
    rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
      Finsupp.fst_sumFinsuppLEquivProdFinsupp,
      Finsupp.embDomain_eq_mapDomain]
    change (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl) coefficient.1)
        ((Function.Embedding.inl.trans Function.Embedding.inl) coordinate) =
      coefficient.1 coordinate
    rw [Finsupp.mapDomain_apply_of_injective
      (Function.Embedding.inl.trans Function.Embedding.inl).injective]
  calc
    _ = (Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
          data.hUsup physical).1 + coefficient.1 :=
      congrArg₂ (fun x y => x + y) hphysical hrawFull
    _ = _ := by
      rw [hcoefficient]
      exact add_self_eq_zero_of_f2 _

/-- An extended coordinate change keeps a zero transformed block zero and
preserves both intersection-kernel blocks coordinatewise. -/
theorem extendFinsuppLinearEquivByTwoKernelBlocks_of_full_eq_zero
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2))
    (coordinates : ((oldIndex ⊕ firstKernel) ⊕ fourwiseKernel) →₀ F2)
    (hfull :
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coordinates).1)).1 = 0) :
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2
          (extendFinsuppLinearEquivByTwoKernelBlocks e coordinates)).1)).1 = 0 ∧
      (∀ first : firstKernel,
        extendFinsuppLinearEquivByTwoKernelBlocks e coordinates
            (Sum.inl (Sum.inr first)) =
          coordinates (Sum.inl (Sum.inr first))) ∧
      (∀ fourwise : fourwiseKernel,
        extendFinsuppLinearEquivByTwoKernelBlocks e coordinates
            (Sum.inr fourwise) = coordinates (Sum.inr fourwise)) := by
  constructor
  · ext new
    rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
      Finsupp.fst_sumFinsuppLEquivProdFinsupp,
      Basis26.extendByKernelBlocks_apply_oldCoordinate, hfull]
    simp
  constructor
  · intro first
    simp [extendFinsuppLinearEquivByTwoKernelBlocks]
  · intro fourwise
    simp [extendFinsuppLinearEquivByTwoKernelBlocks]

/-- Before the final static/live relabeling, the genuine basis-(26) change
keeps the fourth-row kernel remainder entirely in its two kernel blocks. -/
theorem fullBasis26SimultaneousOriginalCoordinateEquiv_fourthKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2) :
    let raw := fourthKernelRawSourceMap data hnormal source
    let transformed :=
      data.source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
        A hnormal data.hUsup data.source.finePartition raw
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2 transformed).1)).1 = 0 ∧
      (∀ first : Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)),
        transformed (Sum.inl (Sum.inr first)) =
          raw (Sum.inl (Sum.inr first))) ∧
      (∀ fourwise : Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)),
        transformed (Sum.inr fourwise) = raw (Sum.inr fourwise)) := by
  let raw := fourthKernelRawSourceMap data hnormal source
  let firstChange :=
    data.source.sharedA2.fullBasis26CoordinateEquiv
      A hnormal data.hUsup data.source.finePartition
  let simultaneousChange :=
    data.source.sharedA2.fullA7SimultaneousCoordinateEquiv
      data.source.finePartition
  let middle := extendFinsuppLinearEquivByTwoKernelBlocks firstChange raw
  have hraw :
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2 raw).1)).1 = 0 := by
    exact fourthKernelRawSourceMap_full_eq_zero data hnormal source
  have hmiddle :=
    extendFinsuppLinearEquivByTwoKernelBlocks_of_full_eq_zero
      firstChange raw hraw
  have hfinal :=
    extendFinsuppLinearEquivByTwoKernelBlocks_of_full_eq_zero
      simultaneousChange middle hmiddle.1
  have hresult :
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2
            (extendFinsuppLinearEquivByTwoKernelBlocks
              simultaneousChange middle)).1)).1 = 0 ∧
        (∀ first : Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)),
          (extendFinsuppLinearEquivByTwoKernelBlocks simultaneousChange middle)
              (Sum.inl (Sum.inr first)) =
            raw (Sum.inl (Sum.inr first))) ∧
        (∀ fourwise : Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A)),
          (extendFinsuppLinearEquivByTwoKernelBlocks simultaneousChange middle)
              (Sum.inr fourwise) = raw (Sum.inr fourwise)) := by
    refine ⟨hfinal.1, ?_, ?_⟩
    · intro first
      exact (hfinal.2.1 first).trans (hmiddle.2.1 first)
    · intro fourwise
      exact (hfinal.2.2 fourwise).trans (hmiddle.2.2 fourwise)
  simpa [raw, middle, firstChange, simultaneousChange,
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    LinearEquiv.trans_apply] using hresult

theorem step1Form18CoefficientEquiv_fourthKernelRaw
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2) :
    data.step1Form18CoefficientEquiv
        (fourthKernelRawSourceMap data hnormal source) =
      fourthKernelRawSourceMap data hnormal source := by
  rw [data.step1Form18CoefficientEquiv_eq_add,
    fourthKernelRawSourceMap_full_eq_zero]
  simp only [map_zero, Finsupp.embDomain_zero, add_zero]

theorem paperFourthSemanticSourceMap_eq_raw
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2) :
    paperFourthSemanticSourceMap data hnormal source =
      Finsupp.linearEquivFunOnFinite F2 F2
        (data.source.simultaneousSplitIndex A)
          (data.basis26CoordinateChange
            (paperFourthRawSourceMap data hnormal source)) := by
  funext coordinate
  unfold paperFourthSemanticSourceMap
    paperFourthRawSourceMap
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply]
  rw [Finsupp.linearEquivFunOnFinite_apply]
  change data.paperCoordinateEquiv hnormal
      (data.HN.coeffMap 3 source) (data.paperSplit.symm coordinate) = _
  rw [data.paperCoordinateEquiv_apply_split hnormal]
  rw [Basis26.NormalForm.basis26Basis,
    data.source.basis26StaticLiveOriginalAmbientBasis_repr
      A hnormal data.hUsup]
  rfl

theorem fourthKernelSemanticSourceMap_eq_raw
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2) :
    fourthKernelSemanticSourceMap data hnormal source =
      Finsupp.linearEquivFunOnFinite F2 F2
        (data.source.simultaneousSplitIndex A)
          (data.basis26CoordinateChange
            (fourthKernelRawSourceMap data hnormal source)) := by
  unfold fourthKernelSemanticSourceMap
    fourthKernelRawSourceMap
    Basis26.NormalForm.fourthSemanticSourceMap
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [paperFourthSemanticSourceMap_eq_raw]
  rfl

/-- The kernel remainder has no transformed full-variable coordinate.  Its
first-three and fourwise kernel coordinates route, unchanged, to the static
`rRows` and `g` backgrounds under the final basis-(26) relabeling. -/
theorem fourthKernelSemanticSourceMap_apply_staticLiveEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2)
    (coordinate :
      (data.source.sharedA2.fullA7SimultaneousCoefficientIndex
          data.source.finePartition ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    fourthKernelSemanticSourceMap data hnormal source
        (data.source.simultaneousStaticLiveEquiv A coordinate) =
      match coordinate with
      | Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr first) =>
          fourthKernelRawSourceMap data hnormal source
            (Sum.inl (Sum.inr first))
      | Sum.inr fourwise =>
          fourthKernelRawSourceMap data hnormal source
            (Sum.inr fourwise) := by
  rw [fourthKernelSemanticSourceMap_eq_raw]
  rw [Finsupp.linearEquivFunOnFinite_apply]
  rw [Basis26.NormalForm.basis26CoordinateChange]
  simp only [LinearEquiv.trans_apply,
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  have hcoordinates :=
    fullBasis26SimultaneousOriginalCoordinateEquiv_fourthKernel
      data hnormal source
  rcases coordinate with (old | first) | fourwise
  · have hzero := DFunLike.congr_fun hcoordinates.1 old
    simpa [Finsupp.fst_sumFinsuppLEquivProdFinsupp] using hzero
  · exact hcoordinates.2.1 first
  · exact hcoordinates.2.2 fourwise

/-- The retained M4 kernel source, expressed directly on the two static
intersection backgrounds.  The paper orders the fourwise background `g`
before the first-three background `rRows`, so this is exactly the first block
of `StaticOuter`. -/
noncomputable def fourthKernelBackgroundSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      (step1KernelBackgroundIndex data → F2) := {
  toFun := fun source coordinate =>
    match coordinate with
    | Sum.inl fourwise =>
        fourthKernelRawSourceMap data hnormal source
          (Sum.inr fourwise)
    | Sum.inr first =>
        fourthKernelRawSourceMap data hnormal source
          (Sum.inl (Sum.inr first))
  map_add' := by
    intro left right
    funext coordinate
    rcases coordinate with fourwise | firstKernel
    · change
        (fourthKernelRawSourceMap data hnormal (left + right))
            (Sum.inr fourwise) = _
      rw [map_add]
      rfl
    · change
        (fourthKernelRawSourceMap data hnormal (left + right))
            (Sum.inl (Sum.inr firstKernel)) = _
      rw [map_add]
      rfl
  map_smul' := by
    intro scalar source
    funext coordinate
    rcases coordinate with fourwise | first
    · change
        (fourthKernelRawSourceMap data hnormal (scalar • source))
            (Sum.inr fourwise) = _
      rw [map_smul]
      rfl
    · change
        (fourthKernelRawSourceMap data hnormal (scalar • source))
            (Sum.inl (Sum.inr first)) = _
      rw [map_smul]
      rfl }

/-- The complete fourth-row source carrier after the two Section 5.1
quotients.  The first summand is the genuine `K4 ⊕ FourthStatic` coefficient
source.  Only the common fourwise-intersection coordinate is a free kernel
coordinate; the first-three-intersection coordinate is determined by the
quotient source because the second quotient is injective on row 4. -/
abbrev fourthQuotientFourwiseIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :=
  Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition ⊕
    Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))

/-- Read an original fourth-row source as its complete quotient coefficient
source together with its common-fourwise ambient coordinate. -/
noncomputable def fourthQuotientFourwiseSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) →ₗ[F2]
      (fourthQuotientFourwiseIndex data → F2) := {
  toFun := fun source coordinate =>
    match coordinate with
    | Sum.inl coefficient =>
        data.fourthCoefficientSourceMap hnormal source coefficient
    | Sum.inr fourwise =>
        fourthKernelRawSourceMap data hnormal source
          (Sum.inr fourwise)
  map_add' := by
    intro left right
    funext coordinate
    rcases coordinate with coefficient | fourwise
    · change data.fourthCoefficientSourceMap hnormal (left + right) coefficient = _
      rw [map_add]
      rfl
    · change fourthKernelRawSourceMap data hnormal (left + right)
          (Sum.inr fourwise) = _
      rw [map_add]
      rfl
  map_smul' := by
    intro scalar source
    funext coordinate
    rcases coordinate with coefficient | fourwise
    · change data.fourthCoefficientSourceMap hnormal (scalar • source) coefficient = _
      rw [map_smul]
      rfl
    · change fourthKernelRawSourceMap data hnormal (scalar • source)
          (Sum.inr fourwise) = _
      rw [map_smul]
      rfl }

theorem fourthQuotientFourwiseSourceMap_inl
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2)
    (coefficient : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition) :
    fourthQuotientFourwiseSourceMap data hnormal source
        (Sum.inl coefficient) =
      data.fourthCoefficientSourceMap hnormal source coefficient := by
  rfl

theorem fourthQuotientFourwiseSourceMap_inr
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2)
    (fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    fourthQuotientFourwiseSourceMap data hnormal source
        (Sum.inr fourwise) =
      fourthKernelRawSourceMap data hnormal source
        (Sum.inr fourwise) := by
  rfl

/-- On the common-fourwise block, the kernel remainder is the original
ambient coordinate: the embedded quotient coefficient has zero support there. -/
theorem fourthKernelRawSourceMap_fourwise
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2)
    (fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    fourthKernelRawSourceMap data hnormal source (Sum.inr fourwise) =
      paperFourthRawSourceMap data hnormal source (Sum.inr fourwise) := by
  unfold fourthKernelRawSourceMap
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  rw [Finsupp.add_apply]
  rw [add_eq_left]
  unfold Basis26.NormalForm.fourthRawForm18SourceMap
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  rw [← Finsupp.embDomain_eq_mapDomain]
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨coordinate, hcoordinate⟩
  cases hcoordinate

/-- The quotient coefficient and common-fourwise coordinates determine the
original fourth-row source.  The key input is the Section 5.1 theorem that the
first-three quotient is injective on row 4 after removing the common fourwise
intersection. -/
theorem fourthQuotientFourwiseSourceMap_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Function.Injective
      (fourthQuotientFourwiseSourceMap data hnormal) := by
  classical
  intro left right hcarrier
  have hcoefficient :
      data.fourthCoefficientSourceMap hnormal left =
        data.fourthCoefficientSourceMap hnormal right := by
    funext coefficient
    have hcoordinate := congrFun hcarrier (Sum.inl coefficient)
    change data.fourthCoefficientSourceMap hnormal left coefficient =
      data.fourthCoefficientSourceMap hnormal right coefficient at hcoordinate
    exact hcoordinate
  have hfourwise : ∀ fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)),
      paperFourthRawSourceMap data hnormal left (Sum.inr fourwise) =
        paperFourthRawSourceMap data hnormal right (Sum.inr fourwise) := by
    intro fourwise
    have hcoordinate := congrFun hcarrier (Sum.inr fourwise)
    change fourthKernelRawSourceMap data hnormal left
        (Sum.inr fourwise) =
      fourthKernelRawSourceMap data hnormal right
        (Sum.inr fourwise) at hcoordinate
    rw [fourthKernelRawSourceMap_fourwise,
      fourthKernelRawSourceMap_fourwise] at hcoordinate
    exact hcoordinate
  let leftPhysical := data.fourthSourceToPhysical left
  let rightPhysical := data.fourthSourceToPhysical right
  have hphysicalCoefficient :
      Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
          data.hUsup leftPhysical =
        Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
          data.hUsup rightPhysical := by
    apply (Basis26.FourthRow.liveStaticCoefficientBasis
      data.source.sharedA2 data.source.finePartition).equivFun.injective
    simpa [Basis26.NormalForm.fourthCoefficientSourceMap, leftPhysical,
      rightPhysical, LinearMap.comp_apply] using hcoefficient
  have htriple :
      Basis26.toTripleQuotient A 3 leftPhysical =
        Basis26.toTripleQuotient A 3 rightPhysical := by
    apply (Basis26.FourthRow.tripleQuotientEquivCoefficient
      A hnormal data.hPairDis data.hUsup).injective
    simpa [Basis26.FourthRow.physicalToCoefficient,
      LinearMap.comp_apply] using hphysicalCoefficient
  let leftFourwise :
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 :=
    ⟨(NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        leftPhysical.1,
      ⟨leftPhysical.1, leftPhysical.property, rfl⟩⟩
  let rightFourwise :
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 :=
    ⟨(NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        rightPhysical.1,
      ⟨rightPhysical.1, rightPhysical.property, rfl⟩⟩
  have hfirstThree :
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          leftFourwise.1 =
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          rightFourwise.1 := by
    have hvalues := congrArg Subtype.val htriple
    change
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
            leftPhysical.1) =
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
            rightPhysical.1) at hvalues
    simpa [leftFourwise, rightFourwise] using hvalues
  have hfourwiseQuotient : leftFourwise = rightFourwise := by
    apply (NormalForm.Assembly.firstThreeQuotient_coreTail A).2
    exact hfirstThree
  have hquotient :
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
          leftPhysical.1 =
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
          rightPhysical.1 := by
    exact congrArg Subtype.val hfourwiseQuotient
  have hquotient' :
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
          (data.HN.coeffMap 3 left) =
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
          (data.HN.coeffMap 3 right) := by
    simpa [leftPhysical, rightPhysical,
      Basis26.NormalForm.fourthSourceToPhysical] using hquotient
  have hraw :
      paperFourthRawSourceMap data hnormal left =
        paperFourthRawSourceMap data hnormal right := by
    apply Finsupp.ext
    intro coordinate
    rcases coordinate with quotientCoordinate | fourwise
    · unfold paperFourthRawSourceMap
      simp only [LinearMap.comp_apply]
      calc
        _ = (NormalForm.fourwiseBasis A hnormal data.hPairDis data.hUsup).repr
            ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
              (data.HN.coeffMap 3 left)) quotientCoordinate :=
          NormalForm.ambientBasis_repr_inl A hnormal data.hPairDis data.hUsup
            (data.HN.coeffMap 3 left) quotientCoordinate
        _ = (NormalForm.fourwiseBasis A hnormal data.hPairDis data.hUsup).repr
            ((NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
              (data.HN.coeffMap 3 right)) quotientCoordinate := by
          rw [hquotient']
        _ = _ :=
          (NormalForm.ambientBasis_repr_inl A hnormal data.hPairDis data.hUsup
            (data.HN.coeffMap 3 right) quotientCoordinate).symm
    · exact hfourwise fourwise
  have hambient : data.HN.coeffMap 3 left = data.HN.coeffMap 3 right := by
    apply (NormalForm.ambientBasis A hnormal data.hPairDis data.hUsup).repr.injective
    simpa [paperFourthRawSourceMap, LinearMap.comp_apply] using hraw
  exact (data.HN.normalForm.C 3).property hambient

/-- The quotient coefficient block plus the common-fourwise block has exactly
the original row count.  The absent first-three block is not a dimension loss:
the first-three quotient is injective on row 4. -/
theorem fourthQuotientFourwiseSourceMap_finrank_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    Module.finrank F2 (Fin idx.1 → F2) =
      Module.finrank F2
        (fourthQuotientFourwiseIndex data → F2) := by
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_sum, Fintype.card_fin]
  rw [← Module.finrank_eq_card_basis
    (Basis26.FourthRow.liveStaticCoefficientBasis
      data.source.sharedA2 data.source.finePartition)]
  rw [NormalForm.Assembly.generatedFactor_fourthForm18CoefficientSubmodule_finrank_eq_rowspace
    A hnormal data.hPairDis data.hUsup]
  exact (NormalForm.Assembly.firstThreeQuotient_finrank_splits A).2.2.2.symm

/-- The exact scalar source reindex used by the complete Step-1 row-4
carrier. -/
noncomputable def fourthQuotientFourwiseSourceEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → F2) ≃ₗ[F2]
      (fourthQuotientFourwiseIndex data → F2) :=
  (fourthQuotientFourwiseSourceMap data hnormal).linearEquivOfInjective
    (fourthQuotientFourwiseSourceMap_injective data hnormal)
    (fourthQuotientFourwiseSourceMap_finrank_eq data hnormal)

theorem fourthQuotientFourwiseSourceEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2) :
    fourthQuotientFourwiseSourceEquiv data hnormal source =
      fourthQuotientFourwiseSourceMap data hnormal source := by
  rfl

/-- The dual transport of the exact source equivalence.  This is the finite
frequency reindex used inside the complete M4 source sum. -/
noncomputable def fourthQuotientFourwiseFrequencyEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (Fin idx.1 → V) ≃
      (fourthQuotientFourwiseIndex data → V) := by
  classical
  let coordinates := fourthQuotientFourwiseSourceEquiv data hnormal
  refine {
    toFun := dualFrequencyAction coordinates.toLinearMap
    invFun := dualFrequencyAction coordinates.symm.toLinearMap
    left_inv := ?_
    right_inv := ?_ }
  · intro frequency
    rw [dualFrequencyAction_comp]
    have hcomp : coordinates.symm.toLinearMap.comp coordinates.toLinearMap =
        (LinearMap.id : (Fin idx.1 → F2) →ₗ[F2] (Fin idx.1 → F2)) := by
      apply LinearMap.ext
      intro coefficients
      exact coordinates.symm_apply_apply coefficients
    rw [hcomp, dualFrequencyAction_id]
  · intro frequency
    rw [dualFrequencyAction_comp]
    have hcomp : coordinates.toLinearMap.comp coordinates.symm.toLinearMap =
        (LinearMap.id :
          (fourthQuotientFourwiseIndex data → F2) →ₗ[F2]
            (fourthQuotientFourwiseIndex data → F2)) := by
      apply LinearMap.ext
      intro coefficients
      exact coordinates.apply_symm_apply coefficients
    rw [hcomp, dualFrequencyAction_id]

/-- The coefficient projection of the complete frequency reindex is exactly
the genuine complete fourth coefficient frequency. -/
theorem fourthQuotientFourwiseFrequencyEquiv_inl
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → V)
    (coefficient : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition) :
    fourthQuotientFourwiseFrequencyEquiv data hnormal source
        (Sum.inl coefficient) =
      dualFrequencyAction (data.fourthCoefficientSourceMap hnormal)
        source coefficient := by
  classical
  change dualFrequencyAction
      (fourthQuotientFourwiseSourceEquiv data hnormal).toLinearMap
        source (Sum.inl coefficient) = _
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro sourceCoordinate _
  apply congrArg (fun scalar : F2 => scalar • source sourceCoordinate)
  change fourthQuotientFourwiseSourceEquiv data hnormal
      (Pi.single sourceCoordinate 1) (Sum.inl coefficient) = _
  rw [fourthQuotientFourwiseSourceEquiv_apply]
  rw [fourthQuotientFourwiseSourceMap_inl]

/-- The common-fourwise projection of the complete frequency reindex is the
free M4 kernel frequency. -/
theorem fourthQuotientFourwiseFrequencyEquiv_inr
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → V)
    (fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    fourthQuotientFourwiseFrequencyEquiv data hnormal source
        (Sum.inr fourwise) =
      dualFrequencyAction
        (fourthKernelBackgroundSourceMap data hnormal)
        source (Sum.inl fourwise) := by
  classical
  change dualFrequencyAction
      (fourthQuotientFourwiseSourceEquiv data hnormal).toLinearMap
        source (Sum.inr fourwise) = _
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro sourceCoordinate _
  apply congrArg (fun scalar : F2 => scalar • source sourceCoordinate)
  change fourthQuotientFourwiseSourceEquiv data hnormal
      (Pi.single sourceCoordinate 1) (Sum.inr fourwise) = _
  rw [fourthQuotientFourwiseSourceEquiv_apply]
  rw [fourthQuotientFourwiseSourceMap_inr]
  rfl

/-- Reconstruct the complete `g ⊕ rRows` M4 kernel source from the exact
quotient-plus-fourwise carrier.  The `rRows` output is the graph over that
carrier; it is not an additional independent coordinate. -/
noncomputable def fourthKernelBackgroundCarrierMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (fourthQuotientFourwiseIndex data → F2) →ₗ[F2]
      (step1KernelBackgroundIndex data → F2) :=
  (fourthKernelBackgroundSourceMap data hnormal).comp
    (fourthQuotientFourwiseSourceEquiv data hnormal).symm.toLinearMap

/-- The fourwise output of the reconstructed kernel map is the free right
summand of the new carrier. -/
theorem fourthKernelBackgroundCarrierMap_inl
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (carrier : fourthQuotientFourwiseIndex data → F2)
    (fourwise : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    fourthKernelBackgroundCarrierMap data hnormal carrier
        (Sum.inl fourwise) =
      carrier (Sum.inr fourwise) := by
  let source :=
    (fourthQuotientFourwiseSourceEquiv data hnormal).symm carrier
  change fourthKernelRawSourceMap data hnormal source
      (Sum.inr fourwise) = _
  calc
    _ = fourthQuotientFourwiseSourceMap data hnormal source
        (Sum.inr fourwise) :=
      (fourthQuotientFourwiseSourceMap_inr
        data hnormal source fourwise).symm
    _ = fourthQuotientFourwiseSourceEquiv data hnormal source
        (Sum.inr fourwise) := by
      rw [fourthQuotientFourwiseSourceEquiv_apply]
    _ = carrier (Sum.inr fourwise) := by
      rw [show source =
          (fourthQuotientFourwiseSourceEquiv data hnormal).symm carrier
        from rfl]
      rw [(fourthQuotientFourwiseSourceEquiv data hnormal).apply_symm_apply]

/-- The old kernel-background source map factors through the exact new
carrier. -/
theorem fourthKernelBackgroundSourceMap_factorization
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    fourthKernelBackgroundSourceMap data hnormal =
      (fourthKernelBackgroundCarrierMap data hnormal).comp
        (fourthQuotientFourwiseSourceEquiv data hnormal).toLinearMap := by
  apply LinearMap.ext
  intro source
  unfold fourthKernelBackgroundCarrierMap
  simp only [LinearMap.comp_apply]
  apply congrArg (fourthKernelBackgroundSourceMap data hnormal)
  exact ((fourthQuotientFourwiseSourceEquiv data hnormal).symm_apply_apply
    source).symm

/-- After the source-frequency reindex, the complete M4 kernel background
frequency is the dual action of the graph map on the new carrier frequency. -/
theorem dualFrequencyAction_fourthKernelBackground_eq_carrier
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (fourthQuotientFourwiseIndex data)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → V) :
    dualFrequencyAction
        (fourthKernelBackgroundSourceMap data hnormal) source =
      dualFrequencyAction
        (fourthKernelBackgroundCarrierMap data hnormal)
        (fourthQuotientFourwiseFrequencyEquiv data hnormal source) := by
  classical
  rw [fourthKernelBackgroundSourceMap_factorization]
  rw [← dualFrequencyAction_comp]
  rfl

/-- In inverse coordinates, the complete fourth coefficient target is just
the left carrier restriction. -/
theorem dualFrequencyAction_fourthCoefficient_frequencyEquiv_symm
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (carrier : fourthQuotientFourwiseIndex data → V) :
    dualFrequencyAction (data.fourthCoefficientSourceMap hnormal)
        ((fourthQuotientFourwiseFrequencyEquiv data hnormal).symm carrier) =
      fun coefficient => carrier (Sum.inl coefficient) := by
  funext coefficient
  rw [← fourthQuotientFourwiseFrequencyEquiv_inl
    data hnormal
      ((fourthQuotientFourwiseFrequencyEquiv data hnormal).symm carrier)
      coefficient]
  rw [(fourthQuotientFourwiseFrequencyEquiv data hnormal).apply_symm_apply]

/-- The complete dual-frequency support law for the retained M4 kernel.
Every transformed old/full-variable coordinate vanishes, and the two kernel
blocks are precisely the dual action on `g ⊕ rRows`. -/
theorem dualFrequencyAction_fourthKernelSemanticSourceMap_apply_staticLiveEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → V)
    (coordinate :
      (data.source.sharedA2.fullA7SimultaneousCoefficientIndex
          data.source.finePartition ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :
    dualFrequencyAction
        (fourthKernelSemanticSourceMap data hnormal) source
        (data.source.simultaneousStaticLiveEquiv A coordinate) =
      match coordinate with
      | Sum.inl (Sum.inl _) => 0
      | Sum.inl (Sum.inr first) =>
          dualFrequencyAction
            (fourthKernelBackgroundSourceMap data hnormal) source
            (Sum.inr first)
      | Sum.inr fourwise =>
          dualFrequencyAction
            (fourthKernelBackgroundSourceMap data hnormal) source
            (Sum.inl fourwise) := by
  classical
  rcases coordinate with (old | first) | fourwise
  · unfold dualFrequencyAction
    apply Finset.sum_eq_zero
    intro sourceCoordinate _
    rw [fourthKernelSemanticSourceMap_apply_staticLiveEquiv]
    simp
  · unfold dualFrequencyAction
    apply Finset.sum_congr rfl
    intro sourceCoordinate _
    rw [fourthKernelSemanticSourceMap_apply_staticLiveEquiv]
    rfl
  · unfold dualFrequencyAction
    apply Finset.sum_congr rfl
    intro sourceCoordinate _
    rw [fourthKernelSemanticSourceMap_apply_staticLiveEquiv]
    rfl

theorem step1SemanticCoefficientEquivFun_fourthKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2) :
    data.step1SemanticCoefficientEquivFun
        (fourthKernelSemanticSourceMap data hnormal source) =
      fourthKernelSemanticSourceMap data hnormal source := by
  rw [fourthKernelSemanticSourceMap_eq_raw]
  unfold Basis26.NormalForm.step1SemanticCoefficientEquivFun
    Basis26.NormalForm.step1SemanticCoefficientEquiv
  simp only [LinearEquiv.trans_apply]
  rw [(Finsupp.linearEquivFunOnFinite F2 F2
        (data.source.simultaneousSplitIndex A)).symm_apply_apply,
    data.basis26CoordinateChange.symm_apply_apply,
    step1Form18CoefficientEquiv_fourthKernelRaw]

theorem step1PaperFourthSemanticSourceMap_eq_add_kernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → F2) :
    data.step1SemanticCoefficientEquivFun
        (paperFourthSemanticSourceMap data hnormal source) =
      data.step1FourthSemanticSourceMap
          (data.fourthCoefficientSourceMap hnormal source) +
        fourthKernelSemanticSourceMap data hnormal source := by
  rw [paperFourthSemanticSourceMap_eq_add_kernel]
  rw [map_add]
  rw [data.step1FourthSemanticSourceMap_apply]
  rw [step1SemanticCoefficientEquivFun_fourthKernel]

/-- The complete semantic coefficient map of the Step-1-transported fourth
paper row is Step 1 applied to the corresponding canonical paper-row map. -/
theorem step1PaperFourthSemanticSourceMap_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s) :
    (LinearMap.funLeft F2 F2 data.paperSplit.symm).comp
        (MainTheorem.Boundary.commonAmbientCoeffMap
          (MainTheorem.Eq30.step1PaperRows data (data.paperRows hnormal)) 3) =
      data.step1SemanticCoefficientEquivFun.toLinearMap.comp
        (paperFourthSemanticSourceMap data hnormal) := by
  apply LinearMap.ext
  intro source
  funext coordinate
  change data.step1PaperCoordinateEquiv
      ((((data.paperRows hnormal 3 :
          FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
        (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) source))
        (data.paperSplit.symm coordinate) =
    data.step1SemanticCoefficientEquivFun
      (fun splitCoordinate =>
        ((((data.paperRows hnormal 3 :
            FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
          (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) source))
          (data.paperSplit.symm splitCoordinate)) coordinate
  unfold Basis26.NormalForm.step1PaperCoordinateEquiv
  simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  apply congrArg (fun frequency =>
    data.step1SemanticCoefficientEquivFun frequency coordinate)
  funext splitCoordinate
  rfl

/-- The complete semantic dual frequency of the Step-1-transported fourth
paper row splits into the quotient M4 frequency and the retained intersection
kernel frequency. -/
theorem step1PaperFourthSemanticFrequency_eq_add_kernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → V) :
    dualFrequencyAction
        ((LinearMap.funLeft F2 F2 data.paperSplit.symm).comp
          (MainTheorem.Boundary.commonAmbientCoeffMap
            (MainTheorem.Eq30.step1PaperRows data (data.paperRows hnormal)) 3))
        source =
      dualFrequencyAction data.step1FourthSemanticSourceMap
          (dualFrequencyAction
            (data.fourthCoefficientSourceMap hnormal) source) +
        dualFrequencyAction
          (fourthKernelSemanticSourceMap data hnormal) source := by
  have hmap :
      data.step1SemanticCoefficientEquivFun.toLinearMap.comp
          (paperFourthSemanticSourceMap data hnormal) =
        data.step1FourthSemanticSourceMap.comp
            (data.fourthCoefficientSourceMap hnormal) +
          fourthKernelSemanticSourceMap data hnormal := by
    apply LinearMap.ext
    intro coefficient
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
    exact step1PaperFourthSemanticSourceMap_eq_add_kernel
      data hnormal coefficient
  rw [step1PaperFourthSemanticSourceMap_eq data hnormal]
  rw [hmap, dualFrequencyAction_addMap]
  exact congrArg₂ (fun first second => first + second)
    (dualFrequencyAction_comp data.step1FourthSemanticSourceMap
      (data.fourthCoefficientSourceMap hnormal) source).symm rfl

/-- The static part of the transformed fourth paper-row frequency is the
Step-1 quotient frequency plus the retained kernel frequency. -/
theorem step1PaperFourthSourceStaticFrequency_eq_add_kernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (source : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (MainTheorem.Eq30.step1PaperRows data (data.paperRows hnormal)) 3
        source =
      (fun static =>
        dualFrequencyAction data.step1FourthSemanticSourceMap
          (dualFrequencyAction
            (data.fourthCoefficientSourceMap hnormal) source)
          (Sum.inl static)) +
      fun static =>
        dualFrequencyAction
          (fourthKernelSemanticSourceMap data hnormal) source
          (Sum.inl static) := by
  funext static
  have hfrequency := congrFun
    (step1PaperFourthSemanticFrequency_eq_add_kernel
      data hnormal source) (Sum.inl static)
  rw [← dualFrequencyAction_comp,
    dualFrequencyAction_funLeft_apply] at hfrequency
  simpa [MainTheorem.Eq30.paperRowSourceStaticFrequency,
    Pi.add_apply] using hfrequency

/-- One original M4 zoom frequency, retaining exactly the intersection-kernel
character that the quotient source forgets. -/
noncomputable def step1FourthKernelSourceAmplitude
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (source : Fin idx.1 → V) : ℝ :=
  fourierCoeff B (theorem213ZoomLevelTable F idx) source *
    hCharacter B
      (fun staticCoordinate =>
        dualFrequencyAction
          (fourthKernelSemanticSourceMap data hnormal) source
          (Sum.inl staticCoordinate))
      static

/-- The complete M4 coefficient after Step 1, with the quotient target fixed
and the intersection-kernel character still inside the genuine source fiber. -/
noncomputable def step1KernelRefinedFourthCoefficient
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (target : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) : ℝ :=
  ∑ source : Fin idx.1 → V,
    step1FourthKernelSourceAmplitude
        data hnormal B F static source *
      if dualFrequencyAction (data.fourthCoefficientSourceMap hnormal) source =
          target then 1 else 0

/-- The transformed canonical M4 restricted coefficient is exactly one
Step-1 quotient character times the kernel-refined complete source fiber. -/
theorem fourierCoeff_step1Fourth_eq_kernelRefined
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (target : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor data F
          (MainTheorem.Eq30.step1PaperRows data (data.paperRows hnormal) 3)
          (data.fourthCoefficientSourceMap hnormal) static)
        target =
      hCharacter B
          (fun staticCoordinate =>
            dualFrequencyAction data.step1FourthSemanticSourceMap target
              (Sum.inl staticCoordinate))
          static *
        step1KernelRefinedFourthCoefficient
          data hnormal B F static target := by
  rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
    data B hB F
      (MainTheorem.Eq30.step1PaperRows data (data.paperRows hnormal)) 3
      (data.fourthCoefficientSourceMap hnormal) static target]
  unfold deltaFiberValue
    MainTheorem.Eq30.paperRowSourceAmplitude
    step1KernelRefinedFourthCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro source _
  by_cases htarget :
      dualFrequencyAction (data.fourthCoefficientSourceMap hnormal) source =
        target
  · rw [ite_eq_left htarget, ite_eq_left htarget]
    rw [step1PaperFourthSourceStaticFrequency_eq_add_kernel
      data hnormal source]
    rw [htarget]
    rw [show
      ((fun staticCoordinate =>
          dualFrequencyAction data.step1FourthSemanticSourceMap target
            (Sum.inl staticCoordinate)) +
        fun staticCoordinate =>
          dualFrequencyAction
            (fourthKernelSemanticSourceMap data hnormal) source
            (Sum.inl staticCoordinate)) =
        fun staticCoordinate =>
          dualFrequencyAction data.step1FourthSemanticSourceMap target
              (Sum.inl staticCoordinate) +
            dualFrequencyAction
              (fourthKernelSemanticSourceMap data hnormal) source
              (Sum.inl staticCoordinate) by rfl]
    rw [hCharacter_add]
    unfold step1FourthKernelSourceAmplitude
    ring
  · rw [ite_eq_right htarget, ite_eq_right htarget]
    ring

/-- The same M4 factorization for a row family whose fourth row is the
canonical fourth paper row. -/
theorem fourierCoeff_step1Fourth_of_row_eq_kernelRefined
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hfourth : rows 3 = data.paperRows hnormal 3)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (target : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor data F
          (MainTheorem.Eq30.step1PaperRows data rows 3)
          (data.fourthCoefficientSourceMap hnormal) static)
        target =
      hCharacter B
          (fun staticCoordinate =>
            dualFrequencyAction data.step1FourthSemanticSourceMap target
              (Sum.inl staticCoordinate))
          static *
        step1KernelRefinedFourthCoefficient
          data hnormal B F static target := by
  have hrow :
      MainTheorem.Eq30.step1PaperRows data rows 3 =
        MainTheorem.Eq30.step1PaperRows data (data.paperRows hnormal) 3 := by
    unfold MainTheorem.Eq30.step1PaperRows
    rw [hfourth]
  rw [hrow]
  exact fourierCoeff_step1Fourth_eq_kernelRefined
    data hnormal B hB F static target

/-- One complete Step-1 equation-(29) coefficient product.  M1--M3 remain
intact; M4 retains both its complete quotient target and its kernel source
fiber. -/
noncomputable def step1KernelRefinedPaperCoefficientProduct
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) : ℝ :=
  let source := MainTheorem.Eq30.translatedSource
    data hnormal fourthStatic paper
  let target := data.source.completeFourthFrequency source
  hCharacter B
        (fun staticCoordinate =>
          dualFrequencyAction data.step1FourthSemanticSourceMap target
            (Sum.inl staticCoordinate))
        static *
      step1KernelRefinedFourthCoefficient
        data hnormal B F static target *
    fourierCoeff B
        (MainTheorem.Eq30.restrictedPaperRowFactor data F
          (MainTheorem.Eq30.step1PaperRows data rows 2)
          (Basis26.ThirdRow.sourceMap data hnormal) static)
        source.1.2.2.1 *
  fourierCoeff B
      (MainTheorem.Eq30.restrictedPaperRowFactor data F
        (MainTheorem.Eq30.step1PaperRows data rows 1)
        (Basis26.SecondRow.sourceMap data hnormal) static)
      source.1.2.1 *
  fourierCoeff B
    (MainTheorem.Eq30.restrictedPaperRowFactor data F
      (MainTheorem.Eq30.step1PaperRows data rows 0)
      (Basis26.FirstRow.sourceMap data) static)
    source.1.1

/-- The genuine Step-1 restricted coefficient product is exactly its
kernel-refined M4 presentation. -/
theorem paperCoefficientProduct_step1_eq_kernelRefined
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hfourth : rows 3 = data.paperRows hnormal 3)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count)
    (fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V) :
    MainTheorem.Eq30.paperCoefficientProduct data hnormal B F
        (MainTheorem.Eq30.step1PaperRows data rows) static paper fourthStatic =
      step1KernelRefinedPaperCoefficientProduct
        data hnormal B F rows static paper fourthStatic := by
  unfold MainTheorem.Eq30.paperCoefficientProduct
    MainTheorem.Eq30.restrictedSourceProduct
    MainTheorem.Eq30.normalizedCoefficientProduct
    step1KernelRefinedPaperCoefficientProduct
  dsimp only
  rw [fourierCoeff_step1Fourth_of_row_eq_kernelRefined
    data hnormal B hB F rows hfourth static]

/-- The retained `FourthStatic` sum after the M4 kernel factorization. -/
noncomputable def step1KernelRefinedPaperFrequencyAmplitude
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) : ℝ :=
  ∑ fourthStatic : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V,
    step1KernelRefinedPaperCoefficientProduct
      data hnormal B F rows static paper fourthStatic

/-- The retained `FourthStatic` amplitude directly consumes the single-row
kernel factorization. -/
theorem signedPaperFrequencyAmplitude_step1_eq_kernelRefined
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hfourth : rows 3 = data.paperRows hnormal 3)
    (static : HVertex (data.source.simultaneousStaticIndex A) V)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.signedPaperFrequencyAmplitude data hnormal B F
        (MainTheorem.Eq30.step1PaperRows data rows) static paper =
      step1KernelRefinedPaperFrequencyAmplitude
        data hnormal B F rows static paper := by
  unfold MainTheorem.Eq30.signedPaperFrequencyAmplitude
    step1KernelRefinedPaperFrequencyAmplitude
  apply Finset.sum_congr rfl
  intro fourthStatic _
  exact paperCoefficientProduct_step1_eq_kernelRefined
    data hnormal B hB F rows hfourth static paper fourthStatic

/-- The complete five-batch Step-1 signed aggregate with the M4 quotient and
intersection-kernel frequencies both retained. -/
noncomputable def step1KernelRefinedPaperAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension)) :
    ℝ :=
  Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        Probability.avg (fun deltaP : MainTheorem.Eq30.StaticDelta data V =>
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            ∑ paper : Eq29.PaperFrequency.Product V
                data.source.sharedA2.n1 data.source.sharedA2.n2
                data.source.sharedA2.n3 data.source.sharedA2.n4
                data.source.sharedA2.n5 data.source.sharedA2.n6
                data.source.a7Rank data.source.a7ComplementCount
                data.source.delta1Count,
              step1KernelRefinedPaperFrequencyAmplitude
                data hnormal B F rows
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    gammaBarValues psiValues deltaP deltaQ)
                  paper)))))

/-- The kernel-refined aggregate is definitionally the complete signed
Step-1 diagonal after applying the proved M4 source factorization. -/
theorem signedBatchDiagonal_step1_eq_kernelRefinedPaperAggregate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hfourth : rows 3 = data.paperRows hnormal 3) :
    MainTheorem.Eq30.signedBatchDiagonal data hnormal B F
        (MainTheorem.Eq30.step1PaperRows data rows) =
      step1KernelRefinedPaperAggregate
        data hnormal B F rows := by
  unfold MainTheorem.Eq30.signedBatchDiagonal
    step1KernelRefinedPaperAggregate
  apply congrArg Probability.avg
  funext outer
  apply congrArg Probability.avg
  funext gammaBarValues
  apply congrArg Probability.avg
  funext psiValues
  apply congrArg Probability.avg
  funext deltaP
  apply congrArg Probability.avg
  funext deltaQ
  apply Finset.sum_congr rfl
  intro paper _
  exact signedPaperFrequencyAmplitude_step1_eq_kernelRefined
    data hnormal B hB F rows hfourth
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues psiValues deltaP deltaQ)
      paper

end MainTheorem.Eq30

end Grassmann.Pseudorandom
