import Grassmann.Pseudorandom.Basis26.GammaBarCoordinates
import Grassmann.Pseudorandom.Basis26.StaticReadout

/-!
# GammaBar readout maps

This file is part of the construction of basis (26) in Appendix A of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). It defines
the readout of a `GammaBar` coordinate of basis (26) on the original ambient coordinates
(`ambientGammaBarReadout`), shows that it ignores both quotient-kernel blocks, and restricts it
to the first-three quotient ambient (`thirdQuotientGammaBarReadout`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The `GammaBar` coordinate `gammaBar` of basis (26), as a linear functional on the original
ambient coordinates (the form-(18) variables plus the two quotient-kernel blocks). -/
noncomputable def Basis26.Source.ambientGammaBarReadout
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
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    ((((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) →ₗ[F2] F2) :=
  source.ambientStaticReadout A hnormal hUsup
    (source.gammaBarStaticIndex A gammaBar)

/-- Both quotient-kernel blocks make zero contribution to a `GammaBar` readout: the readout of
`coords` equals the readout of its form-(18) part alone. -/
theorem Basis26.Source.ambientGammaBarReadout_ignoresKernelBlocks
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
    (coords :
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2))
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    source.ambientGammaBarReadout A hnormal hUsup gammaBar coords =
      source.ambientGammaBarReadout A hnormal hUsup gammaBar
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1) := by
  unfold Basis26.Source.ambientGammaBarReadout
  exact source.ambientStaticReadout_ignoresKernelBlocks
    A hnormal hUsup (source.gammaBarStaticIndex A gammaBar)
    (fun firstKernel a =>
      source.firstKernelAtom_gammaBar_eq_zero A firstKernel a gammaBar)
    (fun fourwiseKernel a =>
      source.fourwiseKernelAtom_gammaBar_eq_zero A fourwiseKernel a gammaBar)
    coords

/-- The `GammaBar` coordinate `gammaBar` as a functional on the first-three quotient ambient,
obtained by composing `ambientGammaBarReadout` with the `NormalForm.firstThreeBasis`
coordinates. -/
noncomputable def Basis26.Source.thirdQuotientGammaBarReadout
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
    (gammaBar : Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)) :
    NormalForm.BlockCount.FirstThreeQuotientAmbient A →ₗ[F2] F2 :=
  (source.ambientGammaBarReadout A hnormal hUsup gammaBar).comp
    ((Finsupp.lmapDomain F2 F2
      (Function.Embedding.inl.trans Function.Embedding.inl)).comp
      (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr.toLinearMap)

end Grassmann.Pseudorandom
