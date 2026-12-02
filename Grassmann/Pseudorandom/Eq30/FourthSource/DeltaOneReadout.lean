import Grassmann.Pseudorandom.Eq30.FourthSource.TailReadout
import Grassmann.Pseudorandom.FinePartition.Descent.TailDetermination

/-!
# The `Delta1` coordinates of the fourth-row live map

This file computes the fourth-row (`M₄`) live map at the `Delta1` pivots of basis (26)
(Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC
TR18-006). Here `Δ₁` is the part of the Lemma A.3 partition of the matched `p`/`q` index that
indexes the family `A₈ = {p_i + σ(q) : i ∈ Δ₁}` of basis (19); `P1` is the live block of
`p_{Δ₁}` coordinates, and `N1` is the frequency role `N` of equation (29) on `Δ₁`. The live
`P1` coordinate is the matching `Delta1` coordinate after the `y`-pivot part of §5.5 Step 1,
which absorbs `(v, p, u)` into the `y` pivots (`Basis26.Source.fourthSourceLiveMap_deltaOneP`),
and on the fourth-row kernel `fourthA2Kernel` (the form-(18) coefficient vectors of `rowspan(M₄)`
with zero Lemma A.2 projection) the `N1` coordinate of the `K4` source is the `A₈` coefficient,
the `p_{Δ₁}` coordinate of the core `p` projection (`fourthK4Source_deltaOne_eq_pDeltaOne`).
Together with the readout of the private `q_{Δ_{[2:m]}}` tail, these give the two vanishing
hypotheses of `FinePartition.a9Coeff_eq_zero_of_a8Coeff_qTail_eq_zero`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The fourth-row live `P1` coordinate of a source frequency `f` is the matching `Delta1`
coordinate of its coefficient after the Step 1 `y`-pivot change of coordinates. -/
theorem Basis26.Source.fourthSourceLiveMap_deltaOneP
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
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (j : source.finePartition.delta1) :
    let coefficient :=
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f
    let step1Coefficient :=
      FinePartition.Step1.step1YAmbientShear A U
        (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
          source.finePartition) coefficient.1
    source.fourthSourceLiveMap A hnormal hUsup f
        (Sum.inr (Fourier.NormalForm.cleanKPQ_P1Index
          (source.deltaOneIndexEquiv j))) =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U step1Coefficient)
        (FinePartition.delta1PIndex source.finePartition j) := by
  dsimp
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f
  change source.fourthCoefficientLiveMap A hnormal hUsup coefficient
      (Sum.inr (Fourier.NormalForm.cleanKPQ_P1Index
        (source.deltaOneIndexEquiv j))) = _
  have hroute :=
    (source.simultaneousStaticLiveEquiv_apply_fourthDeltaOneP A j).2
  have hinverse :
      (source.simultaneousStaticLiveEquiv A).symm
          (Sum.inr (Sum.inr (Fourier.NormalForm.cleanKPQ_P1Index
            (source.deltaOneIndexEquiv j)))) =
        Sum.inl (Sum.inl
          (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex
            source.sharedA2 source.finePartition j)) := by
    apply (source.simultaneousStaticLiveEquiv A).injective
    rw [(source.simultaneousStaticLiveEquiv A).apply_symm_apply]
    exact hroute.symm
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv
              A hnormal hUsup source.finePartition coefficient.1)))
        (Sum.inr (Sum.inr (Fourier.NormalForm.cleanKPQ_P1Index
          (source.deltaOneIndexEquiv j)))) = _
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, hinverse]
  change
    (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv
        source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv
          A hnormal hUsup source.finePartition coefficient.1)))
      ((Function.Embedding.inl.trans Function.Embedding.inl)
        (Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex
          source.sharedA2 source.finePartition j)) = _
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]
  rw [Basis26.FourthRow.fullA7SimultaneousDeltaOnePIndex]
  let fine :
      FinePartition.A7.CoefficientShear.FineNonDeltaIndex
        source.finePartition :=
    Sum.inl (Sum.inl (Sum.inl j))
  change
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullBasis26CoordinateEquiv
        A hnormal hUsup source.finePartition coefficient.1))
      (Sum.inl (Sum.inl (Sum.inl (Sum.inr
        (Sum.inl (Sum.inl fine)))))) = _
  rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaP]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [source.sharedA2.a7MatchedCoordinateEquiv_apply_nonDeltaP]
  let matched :
      FinePartition.MatchedCoreCoordinates.FineMatchedIndex
        source.finePartition :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))
  change
    (source.sharedA2.fullA2FineMatchedCoordinateEquiv
      A hnormal hUsup source.finePartition
      (FinePartition.A11.AmbientShear.fineA11AmbientShear
        A source.finePartition
        (FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition)
            (FinePartition.Step1.step1AmbientShear A source.finePartition
              coefficient.1)))))
      (source.sharedA2.fullA2FineMatchedPIndex
        source.finePartition matched) = _
  rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_pCoordinate]
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_coreP]
  rw [Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1ZAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1YAmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.corePProj_step1AmbientShear,
    Grassmann.Pseudorandom.FinePartition.Step1.a2Projection_step1AmbientShear]
  rfl

/-- If the coefficient of `f` lies in the fourth-row kernel `fourthA2Kernel`, the `N1`
coordinate of `f` in the row-specific `K4` source is the `A₈` coefficient of row `j`: the
`p_{Δ₁}` coordinate `j` of the core `p` projection in the Lemma A.3 basis `pBasis`. -/
theorem Basis26.Source.fourthK4Source_deltaOne_eq_pDeltaOne
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (hkernel :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f ∈
        NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (j : source.finePartition.delta1) :
    let coefficient :=
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f
    f (Sum.inl (Sum.inr (Sum.inr
      (Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j)))) =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis coefficient)
        (FinePartition.delta1PIndex source.finePartition j) := by
  classical
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f
  let kernelCoefficient :
      NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
    ⟨coefficient, hkernel⟩
  let fineIndex : FinePartition.CorePQLift.FineCorePQIndex
      source.finePartition :=
    Sum.inl (Sum.inl (Sum.inl j))
  let kernelIndex :
      Basis26.FourthKernelBasis.FourthKernelBasisIndex
        A source.finePartition :=
    Sum.inl fineIndex
  have hrepr :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).repr coefficient =
        f :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.apply_symm_apply f
  rw [← congrFun hrepr (Sum.inl (Sum.inr (Sum.inr
    (Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j))))]
  have hfull :=
    Basis26.FourthCoefficientBasis.fourthCoefficientBasis_repr_kernel
      A source.sharedA2 source.finePartition kernelCoefficient kernelIndex
  have hfine :=
    Basis26.FourthKernelBasis.fourthKernelBasis_repr_fine
      A source.finePartition kernelCoefficient fineIndex
  have hp :=
    Grassmann.Pseudorandom.FinePartition.a8Coeff_eq_pDeltaOne
      source.finePartition
      (Basis26.FourthKernelBasis.corePQOfFourthA2Kernel
        A kernelCoefficient) j
  have hleft :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).repr coefficient
          (Sum.inl (Sum.inr (Sum.inr
            (Basis26.FourthRow.deltaOneIndexEquiv
              source.finePartition j)))) =
        (Basis26.FourthCoefficientBasis.fourthCoefficientBasis
          A source.sharedA2 source.finePartition).repr coefficient
          (Sum.inr kernelIndex) := by
    unfold Basis26.FourthRow.liveStaticCoefficientBasis
    rw [Module.Basis.repr_reindex]
    rw [Finsupp.equivMapDomain_eq_mapDomain]
    change
      (Finsupp.mapDomain
        (Basis26.FourthRow.basisSplitEquiv source.sharedA2
          source.finePartition)
        (((Basis26.FourthCoefficientBasis.fourthCoefficientBasis
            A source.sharedA2 source.finePartition).repr.trans
          (Basis26.FourthRow.shearedCoordinateEquiv
            source.sharedA2 source.finePartition)) coefficient))
          (Sum.inl (Sum.inr (Sum.inr
            (Basis26.FourthRow.deltaOneIndexEquiv
              source.finePartition j)))) =
        (Basis26.FourthCoefficientBasis.fourthCoefficientBasis
          A source.sharedA2 source.finePartition).repr coefficient
          (Sum.inr kernelIndex)
    rw [LinearEquiv.trans_apply]
    let preimage : Basis26.FourthRow.ShearedCoefficientIndex
        source.sharedA2 source.finePartition :=
      Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))
    have htarget :
        Basis26.FourthRow.basisSplitEquiv source.sharedA2
            source.finePartition preimage =
          Sum.inl (Sum.inr (Sum.inr
            (Basis26.FourthRow.deltaOneIndexEquiv
              source.finePartition j))) := by
      rfl
    rw [← htarget]
    rw [Finsupp.mapDomain_apply_of_injective
      (Basis26.FourthRow.basisSplitEquiv source.sharedA2
        source.finePartition).injective]
    change
      Basis26.FourthRow.shearedCoordinateEquiv source.sharedA2
          source.finePartition
          ((Basis26.FourthCoefficientBasis.fourthCoefficientBasis
            A source.sharedA2 source.finePartition).repr coefficient)
          preimage =
        (Basis26.FourthCoefficientBasis.fourthCoefficientBasis
          A source.sharedA2 source.finePartition).repr coefficient
          (Sum.inr kernelIndex)
    simp [preimage, fineIndex, kernelIndex,
      Basis26.FourthRow.shearedCoordinateEquiv]
  rw [hleft, hfull, hfine, hp]
  rfl

end Grassmann.Pseudorandom
