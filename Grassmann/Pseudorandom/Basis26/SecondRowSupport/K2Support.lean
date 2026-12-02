import Grassmann.Pseudorandom.Basis26.SecondRow.Range
import Grassmann.Pseudorandom.Basis26.SecondRow.Space
import Grassmann.Pseudorandom.Basis26.SecondRow.LiveRouting
import Grassmann.Pseudorandom.Basis26.SecondRow.PureRightLive
import Grassmann.Pseudorandom.Basis26.FirstRow.CommonA7
import Grassmann.Pseudorandom.Basis26.KernelBlockExtension

/-!
# Live coefficients of the second rowspace lie in the range of `K₂`

This file proves one inclusion of the basis-(26) description of the second row of TR18-006
(Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, §5.5):
the live coefficients (those on the variables of the `K_s` of §7) of every vector of
`rowspan(M₂)` are supported on the seven blocks of
`K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})`, so the image of the live coefficient map
lies in the range of the `K₂` map.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- TR18-006 §5.5, equation (26), one inclusion for the second row: the range of the live
coefficient map on the second rowspace is contained in the range of the `K₂` map. -/
theorem Basis26.Source.basis26SecondRowLiveMap_range_le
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
    (source : Basis26.Source A hPairDis) :
    LinearMap.range
        (source.basis26SecondRowLiveMap A hnormal hUsup) ≤
      LinearMap.range
        (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) := by
  rintro y ⟨x, rfl⟩
  rw [mem_range_eq29ClearedK2Map_iff]
  intro c hc
  change
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) (Sum.inr c) = 0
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
        exact source.simultaneousStaticLiveCoordinateEquiv_single_v_live A v 1 c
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
        exact source.qCoordinates_zero_off_K2 A
          (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition
            (Finsupp.single q 1)) c hc
      · exact source.fullBasis26_single_pureRight_live
          A hnormal hUsup w 1 c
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
          exact source.zCoordinates_zero_off_K2 A
            (source.sharedA2.a7ZCoordinateEquiv A hnormal hUsup
              source.finePartition (Finsupp.single z 1)) c hc
        · rw [FinePartition.SevenBlockData.a7QFullCoordinateMap,
            LinearMap.comp_apply, Finsupp.lmapDomain_apply,
            ← Finsupp.mapDomain_comp]
          exact source.qCoordinates_zero_off_K2 A
            (source.sharedA2.a7QHeadCoordinateEquiv source.finePartition
              (FinePartition.Step1.step1ZTailCorrection source.sharedA2
                source.finePartition (Finsupp.single z 1))) c hc
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.simultaneousStaticLiveCoordinateEquiv_single_firstKernel_live
        A firstKernel 1 c
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.simultaneousStaticLiveCoordinateEquiv_single_fourwiseKernel_live
        A fourwiseKernel 1 c
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
