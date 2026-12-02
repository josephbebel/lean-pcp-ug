import Grassmann.Pseudorandom.Basis26.FirstRowSupport.PsiAtoms

/-!
# First-row axes away from Psi7b

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the basis vectors of the original core-`p` and
`y` axes and of both quotient-kernel blocks have zero Psi7b coefficient after the full
simultaneous basis change.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A basis vector of the original core-`p` axis has zero Psi7b coefficient after the full
simultaneous basis change. -/
theorem Basis26.Source.fullBasis26_single_p_psi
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
    (p : NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A)
    (a : F2)
    (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl (Basis26.FullPIndex A U p))) a))
        (Sum.inl (Sum.inr psi)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullPIndex A U p) a =
      Basis26.fullPAxisMap A U (Finsupp.single p a) by
    ext j
    simp [Basis26.fullPAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_pAxis,
    Finsupp.embDomain_add, map_add, map_add, Finsupp.add_apply,
    Basis26.Source.a7PureLeftFullCoordinateMap_apply_eq_zero source _ _
      (fun u b =>
        source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_psi A u b psi),
    add_zero]
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap]
  simp only [LinearMap.comp_apply]
  generalize source.sharedA2.a7PHeadCoordinateEquiv source.finePartition
      (Finsupp.single p a) = head
  induction head using Finsupp.induction with
  | zero => simp
  | single_add j b head hj hb ih =>
      simp only [map_add, Finsupp.embDomain_add]
      rw [show
        (Finsupp.lmapDomain F2 F2
            (source.sharedA2.a7PHeadTargetIndex source.finePartition))
            (Finsupp.single j b) =
          Finsupp.single
            (source.sharedA2.a7PHeadTargetIndex source.finePartition j) b by
        simp]
      rw [Finsupp.embDomain_single]
      rw [Finsupp.add_apply]
      rw [
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        show
          (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.a7PHeadTargetIndex source.finePartition j) =
            Sum.inl (Sum.inl
              (source.sharedA2.a7PHeadTargetIndex source.finePartition j)) by
          rfl,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
        FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead,
        Finsupp.embDomain_single,
        show
          (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.a7SimultaneousPHeadTargetIndex
                source.finePartition j) =
            Sum.inl (Sum.inl
              (source.sharedA2.a7SimultaneousPHeadTargetIndex
                source.finePartition j)) by
          rfl,
        source.simultaneousStaticLiveCoordinateEquiv_single_pHead_psi A j b psi,
        zero_add]
      rw [← FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
      exact ih

/-- A basis vector of the original `y` axis has zero Psi7b coefficient after the full
simultaneous basis change. -/
theorem Basis26.Source.fullBasis26_single_y_psi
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
    (y : NormalForm.BlockCount.YIndex A) (a : F2)
    (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl (Basis26.FullYIndex A U y))) a))
        (Sum.inl (Sum.inr psi)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show Finsupp.single (Basis26.FullYIndex A U y) a =
      Basis26.fullYAxisMap A U (Finsupp.single y a) by
    ext j
    simp [Basis26.fullYAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_yAxis,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  let pCorrection : NormalForm.BlockCount.CoreP A :=
    FinePartition.Step1.step1YSupportedCorrection source.sharedA2
      source.finePartition
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
        (Basis26.fullYAxisMap A U (Finsupp.single y a)))
  have hshearY :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (Basis26.fullYAxisMap A U (Finsupp.single y a)) =
        Basis26.fullYAxisMap A U (Finsupp.single y a) +
          Basis26.fullPAxisMap A U pCorrection := by
    change
      Basis26.fullYAxisMap A U (Finsupp.single y a) +
          FinePartition.Step1.corePAxisMap A U pCorrection =
        Basis26.fullYAxisMap A U (Finsupp.single y a) +
          Basis26.fullPAxisMap A U pCorrection
    rfl
  have hshear :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition)
            (Basis26.fullYAxisMap A U (Finsupp.single y a))) =
        Basis26.fullYAxisMap A U (Finsupp.single y a) +
          Basis26.fullPAxisMap A U pCorrection := by
    rw [hshearY, map_add,
      FinePartition.Step1.step1ZAmbientShear_apply_yAxis,
      FinePartition.Step1.step1ZAmbientShear_apply_pAxis]
  rw [hshear]
  simp only [map_add, Finsupp.embDomain_add, Finsupp.add_apply]
  have hpCorrection_psi :
      source.simultaneousStaticLiveCoordinateEquiv A
          (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
            source.finePartition
            (Finsupp.embDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.postStep1Basis26CoordinateEquiv
                A hnormal hUsup source.finePartition
                (Basis26.fullPAxisMap A U pCorrection))))
          (Sum.inl (Sum.inr psi)) = 0 := by
    rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pAxis]
    exact source.a7PFullCoordinateMap_psi_eq_zero A pCorrection psi
  rw [hpCorrection_psi, add_zero]
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_yAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_yAxis,
    FinePartition.SevenBlockData.a2YCoordinateMap_eq]
  simp only [LinearMap.comp_apply]
  generalize (source.sharedA2.yCoordinateBasis A hnormal hUsup).repr
      (Finsupp.single y a) = head
  induction head using Finsupp.induction with
  | zero => simp
  | single_add j b head hj hb ih =>
      simp only [map_add, Finsupp.mapDomain_add, Finsupp.embDomain_add]
      rw [show
        (Finsupp.lmapDomain F2 F2 source.sharedA2.a2YTargetIndex)
            (Finsupp.single j b) =
          Finsupp.single (source.sharedA2.a2YTargetIndex j) b by simp]
      rw [Finsupp.mapDomain_single,
        FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_yTarget,
        Finsupp.embDomain_single]
      rw [Finsupp.add_apply]
      rw [
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        show
          (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.a7YTargetIndex source.finePartition j) =
            Sum.inl (Sum.inl
              (source.sharedA2.a7YTargetIndex source.finePartition j)) by
          rfl,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
        FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_yTarget,
        Finsupp.embDomain_single,
        show
          (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.a7SimultaneousYTargetIndex
                source.finePartition j) =
            Sum.inl (Sum.inl
              (source.sharedA2.a7SimultaneousYTargetIndex
                source.finePartition j)) by
          rfl,
        source.simultaneousStaticLiveCoordinateEquiv_single_yTarget_psi A j b psi,
        zero_add]
      rw [← FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
      exact ih

/-- A basis vector of the first-three intersection kernel block has zero Psi7b coefficient after
the full simultaneous basis change. -/
theorem Basis26.Source.fullBasis26_single_firstKernel_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2) (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (Sum.inr psi)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inl (Sum.inr firstKernel)) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  simp [staticKernel]

/-- A basis vector of the fourwise intersection kernel block has zero Psi7b coefficient after the
full simultaneous basis change. -/
theorem Basis26.Source.fullBasis26_single_fourwiseKernel_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2) (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (Sum.inr psi)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inr fourwiseKernel) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  simp [staticKernel]

end Grassmann.Pseudorandom
