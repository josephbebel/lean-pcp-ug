import Grassmann.Pseudorandom.Basis26.FirstRowSupport.DeltaAxes

/-!
# First-row support away from the static Q-Delta block

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), every vector of M₁'s rowspace (in the generated
ambient, before the §5.1 quotients) has zero coefficient on the Q copy of `Delta_[2:m]` (the
coordinates `q_j`, `j ∈ Δ₂ ∪ … ∪ Δ_m`, Lean's `deltaTail`) in the refined simultaneous basis
(26) (`Basis26.Source.firstRow_qDelta_eq_zero`). This is part of the `M₁` line of display (26)
in §7, which lists no `q` variable. The proof checks this on each vector of the M₁ block of the
form-(18) ambient basis, which spans M₁'s rowspace.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A pure-left atom has zero private-Delta coefficient after the full basis-(26) transform. -/
theorem Basis26.Source.pureLeftAxisAtom_privateDelta_eq_zero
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
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (FinePartition.FourthRowRank.pureLeftVariableIncl A U u))) a))
        (Sum.inl (source.privateDeltaStaticIndex A slot)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show
    Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U
        (Finsupp.single u a) by
    simp [FinePartition.A11.AmbientShear.pureLeftAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let y := source.sharedA2.fullA7CoordinateEquiv
    A hnormal hUsup source.finePartition
    (FinePartition.A11.AmbientShear.fineA11AmbientShear A source.finePartition
      (Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a))
  change source.simultaneousStaticLiveCoordinateEquiv A
      (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
        A source.finePartition
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) y))
      (Sum.inl (source.privateDeltaStaticIndex A slot)) = 0
  have hrefine :
      source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
          A source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) y) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition y) := by
    induction y using Finsupp.induction with
    | zero => simp
    | single_add j b y hj hb ih =>
        simp only [Finsupp.embDomain_add, map_add]
        rw [ih, Finsupp.embDomain_single]
        rw [show
          (Function.Embedding.inl.trans Function.Embedding.inl) j =
            Sum.inl (Sum.inl j) by rfl]
        rw [
          FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [hrefine, Finsupp.embDomain_eq_mapDomain]
  have hs := source.shearedPureLeft_privateDelta_eq_zero
    A hnormal hUsup (Finsupp.single u a) slot
  rw [Basis26.Source.privateDeltaReadout] at hs
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply] at hs
  rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hs
  exact hs

/-- Part of the `M₁` row of equation (26) of TR18-006: every vector of M₁'s rowspace has zero
coefficient, in basis (26), on the static Q copy of `Delta_[2:m]`. -/
theorem Basis26.Source.firstRow_qDelta_eq_zero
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
    (x : (FullRowRankMap.fourRowSpaceFactorMap A 0).rowSpace)
    (delta : Fin source.deltaTailCount) :
    (source.basis26StaticLiveOriginalAmbientBasis A hnormal hUsup).repr
        (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2)
        (Sum.inl (source.qDeltaStaticIndex A delta)) = 0 := by
  rw [source.basis26StaticLiveOriginalAmbientBasis_repr A hnormal hUsup]
  have hxspan :
      (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ∈
        Submodule.span F2
          (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
            (Set.ofPred <| Sum.elim
                (Sum.elim Basis26.isFirstRowVariable (fun _ => True))
                (fun _ => True) :
              Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                  A U ⊕ Fin (Module.finrank F2
                    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) :=
    Basis26.firstRowSpace_le_span_firstRowBlock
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
        exact source.vAtom_qDelta_eq_zero
          A v 1 delta
      · exact source.pAxisAtom_qDelta_eq_zero A hnormal hUsup p 1 delta
      · exact source.pureLeftAxisAtom_privateDelta_eq_zero
          A hnormal hUsup u 1 (Sum.inr delta)
      · exact False.elim hj
      · exact False.elim hj
      · exact source.yAxisAtom_qDelta_eq_zero A hnormal hUsup y 1 delta
      · exact False.elim hj
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_firstKernel]
      exact source.firstKernelAtom_privateDelta_eq_zero
        A firstKernel 1 (Sum.inr delta)
    · simp only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_fourwiseKernel]
      exact source.fourwiseKernelAtom_privateDelta_eq_zero
        A fourwiseKernel 1 (Sum.inr delta)
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro a v _ hv
    simp [map_smul, hv]

end Grassmann.Pseudorandom
