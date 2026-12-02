import Grassmann.Pseudorandom.Basis26.FirstRow.K1Atoms
import Grassmann.Pseudorandom.Basis26.FirstRow.CommonA7Coordinates
import Grassmann.Pseudorandom.Basis26.Private.StaticCoordinates

/-!
# Static basis vectors of basis (26) in the row space of `M₁`

The three private `P`-static blocks `ΔTail`, `Ω₁` and `Ω₂` of the basis (26) (Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006, §5.5) are
coordinates of the matched `p` axis of `M₁`, indexed by the Lemma A.3 sets
`ΔTail = Δ₂ ∪ … ∪ Δ_m`, `Ω₁`, `Ω₂`. In §7 they are *static* (held fixed rather than
Fourier-expanded) and *private* to the `M₁` factor of `Term₁` in (30) (only that factor reads
them), so their average can be taken inside that factor. This file shows that each of their
basis vectors is the image of a `p`-axis vector under the inverse Step-1 shear and so lies in the
row space of `M₁`. These vectors are the `P`-static part of the `Qt` family (the private static
block of the Lemma 7.2 argument) in the Lemma 7.2 first-row source presentation. The file also
shows that the static basis vectors of the first-three intersection kernel and of the common
interactive-core `v` coordinates are `NormalForm.ambientBasis` vectors lying in the row space of
`M₁`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Every private `P`-static basis vector of basis (26) is the image, under the inverse Step-1
`p`-pivot shear, of the `p`-axis vector of its coordinate in the post-A₇ `P` head
`a7PHeadIndex`. This identity gives both the row-space membership below and the pure-left
vanishing of the selected `Qt` rows. -/
theorem Basis26.Source.privatePStaticBasis_eq_pAxisVector
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount
      source.omega1Count source.omega2Count) :
    (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
            (Basis26.fullPAxisMap A U
              ((source.sharedA2.a7PHeadCoordinateEquiv source.finePartition).symm
                (Finsupp.single (source.privateStaticHeadIndex A slot) 1))))) =
      source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inl (source.privatePStaticIndex A slot)) := by
  let head := source.privateStaticHeadIndex A slot
  let p := (source.sharedA2.a7PHeadCoordinateEquiv source.finePartition).symm
    (Finsupp.single head 1)
  let x := (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr.symm
    (Finsupp.embDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
        (Basis26.fullPAxisMap A U p)))
  show x = _
  apply (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr.injective
  rw [(source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr_self]
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rw [show (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl)
        ((FinePartition.Step1.step1AmbientShear A source.finePartition).symm
          (Basis26.fullPAxisMap A U p)) by
    exact LinearEquiv.apply_symm_apply _ _]
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    FinePartition.SevenBlockData.step1YZPostBasis26CoordinateEquiv_apply_pAxis]
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap,
    LinearMap.comp_apply]
  have hp :
      (source.sharedA2.a7PHeadCoordinateEquiv source.finePartition).toLinearMap p =
        Finsupp.single head 1 := by
    dsimp [p]
    exact LinearEquiv.apply_symm_apply _ _
  rw [hp]
  rw [show
      (Finsupp.lmapDomain F2 F2
          (source.sharedA2.a7PHeadTargetIndex source.finePartition))
          (Finsupp.single head 1) =
        Finsupp.single
          (source.sharedA2.a7PHeadTargetIndex source.finePartition head) 1 by
    simp]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead]
  rw [Finsupp.embDomain_single,
    Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  rw [show (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition head) =
    Sum.inl (Sum.inl
      (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition head)) by
    rfl]
  exact congrArg (fun index => Finsupp.single index 1)
    (source.privateStaticPHead_route A slot)

/-- Every private `P`-static basis vector of basis (26) lies in the row space of `M₁`. -/
theorem Basis26.Source.privatePStaticBasis_mem_firstRowSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount
      source.omega1Count source.omega2Count) :
    source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inl (source.privatePStaticIndex A slot)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rw [← source.privatePStaticBasis_eq_pAxisVector A hnormal hUsup slot,
    FinePartition.Step1.step1AmbientShear_symm_apply,
    Finsupp.embDomain_add, map_add]
  exact Submodule.add_mem _
    (Basis26.fullPAxis_mem_firstRowSpace A hnormal hUsup _)
    (Basis26.fullPureLeftAxis_mem_firstRowSpace A hnormal hUsup _)

/-- Every first-three-intersection static basis vector of basis (26) is the
`NormalForm.ambientBasis` vector of the corresponding kernel coordinate. -/
theorem Basis26.Source.firstKernelStaticBasis_eq_ambientBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (j : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    NormalForm.ambientBasis A hnormal hPairDis hUsup (Sum.inl (Sum.inr j)) =
      source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inl (cleanKStaticRRowsIndex
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          source.deltaTailCount source.omega1Count source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
          (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount j)) := by
  let x := NormalForm.ambientBasis A hnormal hPairDis hUsup
    (Sum.inl (Sum.inr j))
  show x = _
  apply (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr.injective
  rw [(source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr_self]
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rw [show (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x =
      Finsupp.single (Sum.inl (Sum.inr j)) 1 by
    exact (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self _]
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_single]
  rfl

/-- Every first-three-intersection static basis vector of basis (26) lies in the row space of
`M₁`. -/
theorem Basis26.Source.firstKernelStaticBasis_mem_firstRowSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (j : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) :
    source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inl (cleanKStaticRRowsIndex
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          source.deltaTailCount source.omega1Count source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
          (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount j)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rw [← source.firstKernelStaticBasis_eq_ambientBasis A hnormal hUsup j]
  apply Basis26.span_firstRowBlock_le_firstRowSpace A hnormal hPairDis hUsup
  apply Submodule.subset_span
  exact Set.mem_image_of_mem _ trivial

/-- Every common interactive-core `v` static basis vector of basis (26) is the
`NormalForm.ambientBasis` vector of the corresponding `v` variable. -/
theorem Basis26.Source.commonVStaticBasis_eq_ambientBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (vFin : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    NormalForm.ambientBasis A hnormal hPairDis hUsup
        (Sum.inl (Sum.inl (Basis26.FullVIndex A U
          ((Eq29.ResidualSplits.coreIntersectionSplit A
            (NormalForm.BlockCounts.coreIntersectionCount A) rfl).symm vFin)))) =
      source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inl (cleanKStaticVIndex
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          source.deltaTailCount source.omega1Count source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
          (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount vFin)) := by
  let v := (Eq29.ResidualSplits.coreIntersectionSplit A
    (NormalForm.BlockCounts.coreIntersectionCount A) rfl).symm vFin
  let x := NormalForm.ambientBasis A hnormal hPairDis hUsup
    (Sum.inl (Sum.inl (Basis26.FullVIndex A U v)))
  show x = _
  apply (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr.injective
  rw [(source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr_self]
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  rw [show (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr x =
      Finsupp.single (Sum.inl (Sum.inl (Basis26.FullVIndex A U v))) 1 by
    exact (NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self _]
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_single_v]
  rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv_single_v]
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_single]
  have hv : Eq29.ResidualSplits.coreIntersectionSplit A
      (NormalForm.BlockCounts.coreIntersectionCount A) rfl v = vFin := by
    exact (Eq29.ResidualSplits.coreIntersectionSplit A
      (NormalForm.BlockCounts.coreIntersectionCount A) rfl).apply_symm_apply vFin
  rw [show source.simultaneousStaticLiveEquiv A
      (Sum.inl (Sum.inl
        (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) =
      Sum.inl (cleanKStaticVIndex
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        source.deltaTailCount source.omega1Count source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
        (Eq29.ResidualSplits.coreIntersectionSplit A
          (NormalForm.BlockCounts.coreIntersectionCount A) rfl v)) by rfl]
  rw [hv]

/-- Every common interactive-core `v` static basis vector of basis (26) lies in the row space of
`M₁`. -/
theorem Basis26.Source.commonVStaticBasis_mem_firstRowSpace
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    (vFin : Fin (NormalForm.BlockCounts.coreIntersectionCount A)) :
    source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup
        (Sum.inl (cleanKStaticVIndex
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          source.deltaTailCount source.omega1Count source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
          (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount vFin)) ∈
      (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace := by
  rw [← source.commonVStaticBasis_eq_ambientBasis A hnormal hUsup vFin]
  apply Basis26.span_firstRowBlock_le_firstRowSpace A hnormal hPairDis hUsup
  apply Submodule.subset_span
  refine Set.mem_image_of_mem _ ?_
  change True
  trivial

end Grassmann.Pseudorandom
