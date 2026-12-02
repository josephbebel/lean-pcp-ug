import Grassmann.Pseudorandom.Basis26.FirstRowSupport.PsiSupport
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.PsiAxes

/-!
# Third-row support away from Psi7b

In the basis-(26) construction of Khot–Minzer–Safra (ECCC TR18-006), every vector of the third
rowspace has zero coefficient on the static `Psi7b` block of basis (26)
(`Basis26.Source.basis26ThirdRowPsi_eq_zero`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- TR18-006 equation (26): every vector of the third rowspace has zero basis-(26) coefficient
on the static `Psi7b` block (indexed by `Fin source.a7KernelCount`). -/
theorem Basis26.Source.basis26ThirdRowPsi_eq_zero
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
    (x : (FullRowRankMap.fourRowSpaceFactorMap A 2).rowSpace)
    (psi : Fin source.a7KernelCount) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (Sum.inr psi)) = 0 := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  have hxspan :
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
        Submodule.span F2
          (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
            (Set.ofPred <| Sum.elim
                (Sum.elim Basis26.isThirdRowVariable (fun _ => True))
                (fun _ => True) :
              Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                  A U ⊕ Fin (Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) :=
    Basis26.thirdRowSpace_le_span_thirdRowBlock
      A hnormal hPairDis hUsup x.property
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hxspan
  · rintro z ⟨j, hj, rfl⟩
    rw [(NormalForm.ambientBasis A hnormal hPairDis hUsup).repr_self]
    rcases j with (j | firstKernel) | fourwiseKernel
    · rcases j with a | ((v | ((p | u) | (q | w))) | (y | z))
      · rw [show
          Finsupp.single (Sum.inl (Sum.inl (Sum.inl a))) 1 =
            Finsupp.embDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.fullAAxisMap A U (Finsupp.single a 1)) by
          ext index
          simp [Basis26.fullAAxisMap, Basis26.FullAIndex]]
        exact source.fullBasis26_aAxis_psi_eq_zero A hnormal hUsup
          (Finsupp.single a 1) psi
      · exact False.elim hj
      · exact source.fullBasis26_single_p_psi A hnormal hUsup p 1 psi
      · exact source.fullBasis26_single_pureLeft_psi
          A hnormal hUsup u 1 psi
      · exact source.fullBasis26_single_q_psi A hnormal hUsup q 1 psi
      · exact source.fullBasis26_single_pureRight_psi
          A hnormal hUsup w 1 psi
      · exact False.elim hj
      · exact False.elim hj
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.fullBasis26_single_firstKernel_psi A firstKernel 1 psi
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.fullBasis26_single_fourwiseKernel_psi A fourwiseKernel 1 psi
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
