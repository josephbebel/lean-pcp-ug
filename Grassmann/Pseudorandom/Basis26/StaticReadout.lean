import Grassmann.Pseudorandom.Basis26.KernelBlockExtension
import Grassmann.Pseudorandom.Basis26.StaticLive

/-!
# Static coordinate readouts in basis (26)

Basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006) is built in §5 and split in §7 into static coordinates (held fixed)
and live coordinates (Fourier-expanded). A simultaneous static coordinate (one of the basis
whose Lemma A.3 changes act simultaneously on the matched `p` and `q` copies) is a linear
functional on the coordinate space of the form-(18) variables and the two quotient-kernel
blocks (the `g` and `r` rows of the 4-wise and 3-wise row-space intersections removed in §5.1).
If the static/live coordinate equivalence sends both kernel blocks to zero at that coordinate,
the functional depends only on the form-(18) variable coordinates
(`Basis26.Source.ambientStaticReadout_ignoresKernelBlocks`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The simultaneous static coordinate `static` as a linear functional on the original coordinates
(form-(18) variables and the two quotient-kernel blocks): the full basis-(26) coordinate change,
then the static/live coordinate equivalence, then evaluation at `static`. -/
noncomputable def Basis26.Source.ambientStaticReadout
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
    (static : source.simultaneousStaticIndex A) :
    ((((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2) →ₗ[F2] F2) :=
  (Finsupp.lapply (Sum.inl static)).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
        A hnormal hUsup source.finePartition).toLinearMap)

/-- If the static/live coordinate equivalence gives zero at `static` on every vector of both
quotient-kernel blocks, the readout of `coords` equals the readout of its restriction to the
form-(18) variable coordinates. -/
theorem Basis26.Source.ambientStaticReadout_ignoresKernelBlocks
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
    (static : source.simultaneousStaticIndex A)
    (hfirst : ∀ firstKernel a,
      source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
          (Sum.inl static) = 0)
    (hfourwise : ∀ fourwiseKernel a,
      source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.single (Sum.inr fourwiseKernel) a)
          (Sum.inl static) = 0)
    (coords :
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2)) :
    source.ambientStaticReadout A hnormal hUsup static coords =
      source.ambientStaticReadout A hnormal hUsup static
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coords).1)).1) := by
  classical
  let Old := NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U
  let FirstKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
  let FourwiseKernel := Fin (Module.finrank F2
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
  unfold Basis26.Source.ambientStaticReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  induction coords using Finsupp.induction with
  | zero => simp
  | single_add j a coords hj ha ih =>
      have hatom :
          source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
                A hnormal hUsup source.finePartition (Finsupp.single j a))
              (Sum.inl static) =
            source.simultaneousStaticLiveCoordinateEquiv A
              (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
                A hnormal hUsup source.finePartition
                (Finsupp.embDomain
                  (Function.Embedding.inl.trans Function.Embedding.inl)
                  ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                    ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                      (Finsupp.single j a)).1)).1))
              (Sum.inl static) := by
        rcases j with (j | firstKernel) | fourwiseKernel
        · have hproj :
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                  (Finsupp.single (Sum.inl (Sum.inl j)) a :
                    (((Old ⊕ FirstKernel) ⊕ FourwiseKernel) →₀ F2))).1)).1 =
                Finsupp.single j a := by
            ext k
            simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
              Finsupp.single_apply, Sum.inl.injEq]
          rw [hproj]
          simp only [
            FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
            LinearEquiv.trans_apply,
            FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
            extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
            FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
            Basis26.extendByKernelBlocks_apply_fullVariables]
        · have hproj :
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                  (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a :
                    (((Old ⊕ FirstKernel) ⊕ FourwiseKernel) →₀ F2))).1)).1 = 0 := by
            ext k
            simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
              Finsupp.single_apply, Sum.inl.injEq,
              Sum.inr_ne_inl, Sum.inl_ne_inr, ite_false, Finsupp.zero_apply]
          rw [hproj]
          simp only [map_zero, Finsupp.embDomain_zero]
          simp only [
            FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
            LinearEquiv.trans_apply,
            FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
            FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
            extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
          exact hfirst firstKernel a
        · have hproj :
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
                ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                  (Finsupp.single (Sum.inr fourwiseKernel) a :
                    (((Old ⊕ FirstKernel) ⊕ FourwiseKernel) →₀ F2))).1)).1 = 0 := by
            ext k
            simp only [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
              Finsupp.single_apply, Sum.inr_ne_inl, Sum.inl_ne_inr,
              ite_false, Finsupp.zero_apply]
          rw [hproj]
          simp only [map_zero, Finsupp.embDomain_zero]
          simp only [
            FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
            LinearEquiv.trans_apply,
            FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
            FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
            extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
          exact hfourwise fourwiseKernel a
      simpa only [map_add, Prod.fst_add, Finsupp.embDomain_add,
        Finsupp.add_apply, Finsupp.lapply_apply] using
          congrArg₂ (fun p q : F2 => p + q) hatom ih

end Grassmann.Pseudorandom
