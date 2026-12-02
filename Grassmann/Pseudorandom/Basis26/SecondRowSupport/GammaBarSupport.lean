import Grassmann.Pseudorandom.Basis26.GammaBarCoordinates

/-!
# Second-row support away from `GammaBar`

In basis (26) of Khot–Minzer–Safra (*Pseudorandom sets in Grassmann graph have near-perfect
expansion*, Section 5.5), the `GammaBar` coordinates come from the pure-left `P` block. The
second rowspace has no pure-left component, so every vector of it has zero `GammaBar`
coefficient.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Equation (26): every vector of the second rowspace `(fourRowSpaceFactorMap A 1).rowSpace`
has zero coefficient on every simultaneous static `GammaBar` coordinate. -/
theorem Basis26.Source.secondRow_gammaBar_eq_zero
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
    (x : (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace)
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0 := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  have hxspan :
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
        Submodule.span F2
          (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
            (Set.ofPred <| Sum.elim
                (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
                (fun _ => True) :
              Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                  A U ⊕ Fin (Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) :=
    Basis26.secondRowSpace_le_span_secondRowBlock
      A hnormal hPairDis hUsup x.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxspan
  · rintro z ⟨j, hj, rfl⟩
    rw [(NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self]
    rcases j with (j | firstKernel) | fourwiseKernel
    · rcases j with a | ((v | ((p | u) | (q | w))) | (y | z))
      · exact False.elim hj
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inl (Sum.inl v)) = Basis26.FullVIndex A U v by rfl]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_single_v]
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv_single_v]
        exact source.vAtom_gammaBar_eq_zero A v 1 gammaBar
      · exact False.elim hj
      · exact False.elim hj
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl q)))) =
            Basis26.FullQIndex A U q by rfl]
        rw [show Finsupp.single (Basis26.FullQIndex A U q) 1 =
            Basis26.fullQAxisMap A U (Finsupp.single q 1) by
          ext j
          simp [Basis26.fullQAxisMap]]
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          Basis26.extendByKernelBlocks_apply_fullVariables,
          FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_qAxis]
        rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
          LinearMap.comp_apply, Finsupp.lmapDomain_apply,
          Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp]
        let qCoordinates := source.sharedA2.a7QHeadCoordinateEquiv
          source.finePartition (Finsupp.single q 1)
        change source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain
              (fun j => Sum.inl (Sum.inl
                (source.sharedA2.a7QHeadTargetIndex source.finePartition j)))
              qCoordinates)
            (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0
        induction qCoordinates using Finsupp.induction with
        | zero => simp
        | single_add j a qCoordinates hj ha ih =>
            simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
              Finsupp.add_apply]
            rw [source.qHead_gammaBar_eq_zero A j a gammaBar, ih, zero_add]
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show
          Finsupp.single
              (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U w) 1 =
            Basis26.fullPureRightAxisMap A U (Finsupp.single w 1) by
          ext j
          simp [Basis26.fullPureRightAxisMap]]
        rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.Step1.step1AmbientShear_apply_pureRightAxis, LinearEquiv.trans_apply,
          FinePartition.Step1.step1YAmbientShear_apply_pureRightAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureRightAxis,
          FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
          LinearEquiv.trans_apply, Basis26.ambientShear_apply_pureRightAxis,
          FinePartition.SevenBlockData.fullA7CoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_pureRightAxis,
          Finsupp.mapDomain_single,
          FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_pureRight]
        rw [Finsupp.embDomain_single,
          FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
        change source.simultaneousStaticLiveCoordinateEquiv A
            (extendFinsuppLinearEquivByTwoKernelBlocks
              (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition)
              (Finsupp.single
                (Sum.inl (Sum.inl
                  (source.sharedA2.pureRightA7Index source.finePartition w))) 1))
            (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0
        rw [extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
          FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pureRight,
          Finsupp.embDomain_single]
        exact source.pureRightAtom_gammaBar_eq_zero A w 1 gammaBar
      · exact False.elim hj
      · simp only [
          FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
          LinearEquiv.trans_apply,
          FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
        rw [show Sum.inr (Sum.inr (Sum.inr z)) = Basis26.FullZIndex A U z by rfl]
        rw [show Finsupp.single (Basis26.FullZIndex A U z) 1 =
            Basis26.fullZAxisMap A U (Finsupp.single z 1) by
          ext j
          simp [Basis26.fullZAxisMap]]
        rw [FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          Basis26.extendByKernelBlocks_apply_fullVariables,
          FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_zAxis,
          Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_add, map_add,
          Finsupp.add_apply]
        refine Basis26.Source.add_eq_zero_of_eq_zero ?_ ?_
        · rw [FinePartition.SevenBlockData.a7ZFullCoordinateMap,
            LinearMap.comp_apply, Finsupp.lmapDomain_apply,
            ← Finsupp.mapDomain_comp]
          let zCoordinates := source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
            source.finePartition (Finsupp.single z 1)
          change source.simultaneousStaticLiveCoordinateEquiv A
              (Finsupp.mapDomain
                (fun j => Sum.inl (Sum.inl
                  (source.sharedA2.a7ZTargetIndex source.finePartition j)))
                zCoordinates)
              (Sum.inl (source.gammaBarStaticIndex A gammaBar)) = 0
          induction zCoordinates using Finsupp.induction with
          | zero => simp
          | single_add j a zCoordinates hj ha ih =>
              simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
                Finsupp.add_apply]
              rw [source.zAtom_gammaBar_eq_zero A j a gammaBar, ih, zero_add]
        · rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
            LinearMap.comp_apply, Finsupp.lmapDomain_apply,
            ← Finsupp.mapDomain_comp]
          exact source.qHeadCoordinates_gammaBar_eq_zero A _ gammaBar
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.firstKernelAtom_gammaBar_eq_zero
        A firstKernel 1 gammaBar
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.fourwiseKernelAtom_gammaBar_eq_zero
        A fourwiseKernel 1 gammaBar
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
