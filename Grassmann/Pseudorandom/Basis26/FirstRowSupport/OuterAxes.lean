import Grassmann.Pseudorandom.Basis26.FirstRowSupport.DeltaSupport

/-!
# First-row coordinate axes away from the Lemma 7.2 outer blocks

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), the original core-`p` and `y` axes have zero
coordinate on the two static Q-Omega blocks of the simultaneous basis
(`Basis26.Source.pAxisAtom_qOmega_eq_zero`, `Basis26.Source.yAxisAtom_qOmega_eq_zero`). With
the matched-P and pure-left cases proved here, these are the coordinate-axis cases of the
first-row support theorem used in Lemma 7.2.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The static Q-Omega1 and Q-Omega2 blocks, in paper order, as indices of the static part of
the simultaneous basis. -/
def Basis26.Source.qOmegaStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    (Fin source.omega1Count ⊕ Fin source.omega2Count) →
      source.simultaneousStaticIndex A
  | Sum.inl omega => source.privateQStaticIndex A (Sum.inl (Sum.inr omega))
  | Sum.inr omega => source.privateQStaticIndex A (Sum.inr omega)

/-- A routed P index never lands in either Q-Omega block. -/
theorem Basis26.routedP_ne_qOmega
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (p : Basis26.RoutedPrivateSourceIndex gamma gammaBar psi7a d0Right
      delta1 deltaTail omega1 omega2)
    (omega : Fin omega1 ⊕ Fin omega2) :
    Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
        d0Right delta1 deltaTail omega1 omega2
        (Basis26.routedPrivateSource p) ≠
      Sum.inl
        (match omega with
        | Sum.inl omega =>
            cleanKStaticOmega1QIndex g rRows v deltaTail omega1 omega2
              gamma gammaBar w psi7b omega
        | Sum.inr omega =>
            cleanKStaticOmega2QIndex g rRows v deltaTail omega1 omega2
              gamma gammaBar w psi7b omega) := by
  rcases p with ((p0 | p0pp) |
      (((deltaOne | deltaTail) | omegaOne) | omegaTwo)) | (gamma | gammaBar) <;>
    rcases omega with omega | omega <;>
    simp [Basis26.routedPrivateSource, Eq29.routedResidualAtomEquiv,
      cleanKStaticOmega1QIndex, cleanKStaticOmega2QIndex]

/-- A matched P-head atom has zero coordinate on both static Q-Omega blocks. -/
theorem Basis26.Source.pHead_qOmega_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (j : source.sharedA2.a7PHeadIndex source.finePartition) (a : F2)
    (omega : Fin source.omega1Count ⊕ Fin source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousPHeadTargetIndex
              source.finePartition j))) a)
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
  rw [source.a7PHeadTarget_eq_simultaneousOriginalPIndex A]
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalPIndex]
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualPIndex A source.finePartition
      (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j))
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p] at hroute
  rw [hroute]
  let atom :=
    Eq29.routedResidualAtomEquiv
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
      source.a7Rank source.a7ComplementCount source.delta1Count
      source.deltaTailCount source.omega1Count source.omega2Count
      (Basis26.routedPrivateSource
        (source.simultaneousPRoutingEquiv A
          (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j)))
  have hatom : atom ≠ Sum.inl (source.qOmegaStaticIndex A omega) := by
    rcases omega with omega | omega
    · change atom ≠ Sum.inl
        (cleanKStaticOmega1QIndex _ _ _ _ _ _ _ _ _ _ omega)
      exact Basis26.routedP_ne_qOmega
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        (FinePartition.FourthRowRank.fourthGamma A hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
        source.a7Rank source.a7ComplementCount source.delta1Count
        source.deltaTailCount source.omega1Count source.omega2Count
        (source.simultaneousPRoutingEquiv A
          (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j))
        (Sum.inl omega)
    · change atom ≠ Sum.inl
        (cleanKStaticOmega2QIndex _ _ _ _ _ _ _ _ _ _ omega)
      exact Basis26.routedP_ne_qOmega
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        (FinePartition.FourthRowRank.fourthGamma A hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
        source.a7Rank source.a7ComplementCount source.delta1Count
        source.deltaTailCount source.omega1Count source.omega2Count
        (source.simultaneousPRoutingEquiv A
          (source.sharedA2.a7PHeadSimultaneousPIndex source.finePartition j))
        (Sum.inr omega)
  exact Finsupp.single_eq_of_ne (Ne.symm
    (Eq29.staticPqAyzSwap_inl_ne_static atom
      (source.qOmegaStaticIndex A omega) hatom))

/-- An arbitrary matched-P coordinate vector has zero static Q-Omega
coordinate. -/
theorem Basis26.Source.a7PFullCoordinateMap_qOmega_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : NormalForm.BlockCount.CoreP A)
    (omega : Fin source.omega1Count ⊕ Fin source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
          source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.a7PFullCoordinateMap source.finePartition p)))
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
  rw [FinePartition.SevenBlockData.a7PFullCoordinateMap,
    LinearMap.comp_apply]
  generalize
    source.sharedA2.a7PHeadCoordinateEquiv source.finePartition p = head
  induction head using Finsupp.induction with
  | zero => simp
  | single_add j a head hj ha ih =>
      simp only [map_add, Finsupp.embDomain_add]
      rw [show
        (Finsupp.lmapDomain F2 F2
            (source.sharedA2.a7PHeadTargetIndex source.finePartition))
            (Finsupp.single j a) =
          Finsupp.single
            (source.sharedA2.a7PHeadTargetIndex source.finePartition j) a by
        simp]
      have hatom :
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                source.finePartition
                (Finsupp.embDomain
                  (Function.Embedding.inl.trans Function.Embedding.inl)
                  (Finsupp.single
                    (source.sharedA2.a7PHeadTargetIndex
                      source.finePartition j) a)))
              (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
        rw [Finsupp.embDomain_single]
        change
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
                source.finePartition
                (Finsupp.single (Sum.inl (Sum.inl
                  (source.sharedA2.a7PHeadTargetIndex
                    source.finePartition j))) a))
              (Sum.inl (source.qOmegaStaticIndex A omega)) = 0
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
          FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pHead,
          Finsupp.embDomain_single]
        exact source.pHead_qOmega_eq_zero A j a omega
      simp only [Finsupp.add_apply]
      rw [hatom, ih, zero_add]

/-- A pure-left atom has zero coordinate on both static Q-Omega blocks. -/
theorem Basis26.Source.pureLeftAtom_qOmega_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2) (omega : Fin source.omega1Count ⊕ Fin source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousPRoutingEquiv_apply_pureLeft A u
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalPIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p, hrouted]
  rcases routed with gamma | gammaBar
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr gamma))))) a)
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0
    rcases omega with omega | omega <;>
      simp [Basis26.Source.qOmegaStaticIndex,
        Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
        cleanKStaticOmega1QIndex, cleanKStaticOmega2QIndex]
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0
    rcases omega with omega | omega <;>
      simp [Basis26.Source.qOmegaStaticIndex,
        Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
        cleanKStaticOmega1QIndex, cleanKStaticOmega2QIndex]

/-- An original P-axis atom has no Q-Omega coefficient. -/
theorem Basis26.Source.pAxisAtom_qOmega_eq_zero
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
    (a : F2) (omega : Fin source.omega1Count ⊕ Fin source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullPIndex A U p))) a))
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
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
      (fun u b => source.pureLeftAtom_qOmega_eq_zero A u b omega),
    add_zero,
    FinePartition.SevenBlockData.a7PFullCoordinateMap]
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
      rw [Finsupp.embDomain_single, Finsupp.add_apply]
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
        source.pHead_qOmega_eq_zero A j b omega,
        zero_add]
      rw [← FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
      exact ih

/-- An original Y-axis atom has no Q-Omega coefficient. -/
theorem Basis26.Source.yAxisAtom_qOmega_eq_zero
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
    (omega : Fin source.omega1Count ⊕ Fin source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single (Sum.inl (Sum.inl (Basis26.FullYIndex A U y))) a))
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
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
  have hpCorrection_qOmega :
      source.simultaneousStaticLiveCoordinateEquiv A
          (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
            source.finePartition
            (Finsupp.embDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (source.sharedA2.postStep1Basis26CoordinateEquiv
                A hnormal hUsup source.finePartition
                (Basis26.fullPAxisMap A U pCorrection))))
          (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
    rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pAxis]
    exact source.a7PFullCoordinateMap_qOmega_eq_zero A pCorrection omega
  rw [hpCorrection_qOmega, add_zero]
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
        Finsupp.embDomain_single, Finsupp.add_apply]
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
        Finsupp.embDomain_single]
      rw [show
        (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.a7SimultaneousYTargetIndex
              source.finePartition j) =
          Sum.inl (Sum.inl
            (source.sharedA2.a7SimultaneousYTargetIndex
              source.finePartition j)) by rfl]
      have hy :
          source.simultaneousStaticLiveCoordinateEquiv A
              (Finsupp.single
                (Sum.inl (Sum.inl
                  (source.sharedA2.a7SimultaneousYTargetIndex
                    source.finePartition j))) b)
              (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
        have hroute := source.simultaneousStaticLiveEquiv_apply_yTarget A j
        rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
          Finsupp.domLCongr_single, hroute]
        rcases omega with omega | omega <;>
          simp [Basis26.Source.qOmegaStaticIndex,
            Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
            cleanKStaticOmega1QIndex, cleanKStaticOmega2QIndex]
      rw [hy, zero_add]
      rw [← FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
      exact ih

end Grassmann.Pseudorandom
