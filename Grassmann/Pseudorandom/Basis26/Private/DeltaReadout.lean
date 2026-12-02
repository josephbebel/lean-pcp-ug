import Grassmann.Pseudorandom.Basis26.DeltaCoordinates
import Grassmann.Pseudorandom.Basis26.StaticReadout

/-!
# Private-Delta readout maps

The private-Delta coordinates belong to the full-variable quotient rather
than either quotient-kernel block.  This file records that factorization
and the induced readout on the twice-quotiented ambient.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Read either private Delta coordinate from original ambient coordinates. -/
noncomputable def Basis26.Source.ambientPrivateDeltaReadout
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    ((((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) →ₗ[F2] F2) :=
  source.ambientStaticReadout A hnormal hUsup
    (source.privateDeltaStaticIndex A slot)

/-- The two quotient-kernel blocks do not affect either private Delta
readout. -/
theorem Basis26.Source.ambientPrivateDeltaReadout_ignoresKernelBlocks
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.ambientPrivateDeltaReadout A hnormal hUsup slot coords =
      source.ambientPrivateDeltaReadout A hnormal hUsup slot
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1) := by
  unfold Basis26.Source.ambientPrivateDeltaReadout
  exact source.ambientStaticReadout_ignoresKernelBlocks
    A hnormal hUsup (source.privateDeltaStaticIndex A slot)
    (fun firstKernel a =>
      source.firstKernelAtom_privateDelta_eq_zero A firstKernel a slot)
    (fun fourwiseKernel a =>
      source.fourwiseKernelAtom_privateDelta_eq_zero A fourwiseKernel a slot)
    coords

/-- Read one private Delta coordinate after restricting to the twice-quotiented
ambient. -/
noncomputable def Basis26.Source.thirdQuotientPrivateDeltaReadout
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    NormalForm.BlockCount.FirstThreeQuotientAmbient A →ₗ[F2] F2 :=
  (source.ambientPrivateDeltaReadout A hnormal hUsup slot).comp
    ((Finsupp.lmapDomain F2 F2
      (Function.Embedding.inl.trans Function.Embedding.inl)).comp
      (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr.toLinearMap)

/-- Evaluate a quotient private-Delta readout in the concrete original
ambient coordinates.  Isolating this expensive dependent-type reduction in one lemma
lets the generator proofs elaborate against the coordinate expression directly. -/
theorem Basis26.Source.thirdQuotientPrivateDeltaReadout_apply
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount)
    (x : NormalForm.BlockCount.FirstThreeQuotientAmbient A) :
    source.thirdQuotientPrivateDeltaReadout A hnormal hUsup slot x =
      source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.mapDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            ((NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr x)))
        (Sum.inl (source.privateDeltaStaticIndex A slot)) := by
  rfl

end Grassmann.Pseudorandom
