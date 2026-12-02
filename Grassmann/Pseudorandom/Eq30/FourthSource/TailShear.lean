import Grassmann.Pseudorandom.FinePartition.Descent.TailShear
import Grassmann.Pseudorandom.Eq30.FourthSource.Kernel
import Grassmann.Pseudorandom.Eq30.FourthPsi.SourceReadout

/-!
# Fourth-row private Delta tail shear

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). For a fourth coefficient source,
the private P-tail frequency (on the static `p_{Δ[2:m]}` coordinates)
is the Lemma A.3 tail shear `FinePartition.deltaTailShear` of the private Q-tail frequency (on
`q_{Δ[2:m]}`), provided either the reconstructed coefficient lies in the post-A2 kernel (the span
of the lifts of `A₈ … A₁₃`) and the live readout vanishes, or the `K4` coordinates and the
`Psi7b` readouts (the `z_{Ψ₇b}` coordinates of the rows `A₇b` of §5.5 Step 2) vanish.
This is the geometric input for the translation of the `M₄` private Delta frequencies in
equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- On a post-A2 fourth coefficient whose live readout `fourthSourceLiveMap` vanishes, the
private P-tail frequency is the Lemma A.3 shear of its private Q-tail frequency. -/
theorem Basis26.Source.fourthSourcePrivateDelta_p_eq_tailShear_q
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
    (hkernel :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm f ∈
        NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (hlive : source.fourthSourceLiveMap A hnormal hUsup f = 0) :
    (fun j : source.finePartition.deltaTail =>
      source.fourthSourcePrivateDeltaReadout A hnormal hUsup
        (Sum.inl (source.deltaTailIndexEquiv j)) f) =
      FinePartition.deltaTailShear source.finePartition
        (fun j : source.finePartition.deltaTail =>
          source.fourthSourcePrivateDeltaReadout A hnormal hUsup
            (Sum.inr (source.deltaTailIndexEquiv j)) f) := by
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f
  have hstep1 :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition) coefficient.1 = coefficient.1 := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    exact Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
      A coefficient hkernel
  -- The post-A2 kernel has zero Lemma A.2 projection, so Step 1's `z` clause fixes
  -- it as well: the `q`-tail readout is unchanged by the `z` absorption here.
  have hstep1Z :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition) coefficient.1 = coefficient.1 := by
    apply FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
    exact Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
      A coefficient hkernel
  let kernelCoefficient :
      NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
    ⟨coefficient, hkernel⟩
  let pq : NormalForm.BlockCount.corePQBlock A hPairDis :=
    ⟨FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel
        A hPairDis kernelCoefficient,
      ⟨coefficient, hkernel, rfl⟩⟩
  have hA8 (j : source.finePartition.delta1) :
      source.finePartition.wBasis.repr pq
          (Sum.inl (Sum.inl (Sum.inl j))) = 0 := by
    rw [FinePartition.a8Coeff_eq_pDeltaOne]
    change source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U coefficient.1)
          (FinePartition.delta1PIndex source.finePartition j) = 0
    have hdelta := source.fourthSourceLiveMap_deltaOneP
      A hnormal hUsup f j
    dsimp only at hdelta
    change source.fourthSourceLiveMap A hnormal hUsup f
        (Sum.inr (Fourier.NormalForm.cleanKPQ_P1Index
          (source.deltaOneIndexEquiv j))) =
      source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProj A U
          (FinePartition.Step1.step1YAmbientShear A U
            (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
              source.finePartition) coefficient.1))
        (FinePartition.delta1PIndex source.finePartition j) at hdelta
    rw [hstep1] at hdelta
    rw [← hdelta]
    rw [hlive]
    rfl
  have htail :=
    FinePartition.pDeltaTail_eq_shear_qDeltaTail_of_a8Coeff_eq_zero
      source.finePartition source.terminalQ.2 pq hA8
  funext j
  have hp :=
    source.fourthSourcePrivateDeltaReadout_pDeltaTail
      A hnormal hUsup f j
  dsimp only at hp
  change source.fourthSourcePrivateDeltaReadout A hnormal hUsup
      (Sum.inl (source.deltaTailIndexEquiv j)) f =
    source.finePartition.pBasis.repr
      (NormalForm.BlockCount.corePProj A U
        (FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition) coefficient.1))
      (FinePartition.tailOmegaPIndex source.finePartition (Sum.inl j)) at hp
  rw [hstep1] at hp
  have hq (k : source.finePartition.deltaTail) :=
    source.fourthSourcePrivateDeltaReadout_qDeltaTail
      A hnormal hUsup f k
  rw [hp]
  change source.finePartition.pBasis.repr pq.1.1
      (FinePartition.tailOmegaPIndex source.finePartition (Sum.inl j)) = _
  rw [congrFun htail j]
  apply congrArg
    (fun q => FinePartition.deltaTailShear source.finePartition q j)
  funext k
  rw [hq k]
  rw [hstep1, hstep1Z]
  rfl

/-- For the row-specific `M₄` partial Fourier transform: if the `K4` coordinates of a fourth
source and its `Psi7b` readouts vanish, the private P-tail frequency is the Lemma A.3 shear of
the private Q-tail frequency. The hypothesis is on the `K4` coordinates, not on the live
readout. -/
theorem Basis26.Source.fourthSourcePrivateDelta_p_eq_tailShear_q_of_k4_psi_zero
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
    (hk4 :
      (fun k : Basis26.FourthRow.K4Index source.sharedA2
        source.finePartition => f (Sum.inl k)) = 0)
    (hpsi : ∀ psi : Fin source.a7KernelCount,
      source.fourthSourcePsiReadout A hnormal hUsup psi f = 0) :
    (fun j : source.finePartition.deltaTail =>
      source.fourthSourcePrivateDeltaReadout A hnormal hUsup
        (Sum.inl (source.deltaTailIndexEquiv j)) f) =
      FinePartition.deltaTailShear source.finePartition
        (fun j : source.finePartition.deltaTail =>
          source.fourthSourcePrivateDeltaReadout A hnormal hUsup
            (Sum.inr (source.deltaTailIndexEquiv j)) f) := by
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f
  have hkernel :
      coefficient ∈ NormalForm.BlockCount.fourthA2Kernel A hPairDis := by
    apply Basis26.FourthRow.coefficient_mem_fourthA2Kernel_of_a2Source_zero
    · intro head
      exact congrFun hk4 (Sum.inl head)
    · intro range
      exact congrFun hk4 (Sum.inr (Sum.inl range))
    · intro psi
      rw [← source.fourthSourcePsiReadout_eq_coordinate
        A hnormal hUsup f psi]
      exact hpsi psi
  have hstep1 :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition) coefficient.1 = coefficient.1 := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    exact Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
      A coefficient hkernel
  -- The post-A2 kernel has zero Lemma A.2 projection, so Step 1's `z` clause fixes
  -- it as well: the `q`-tail readout is unchanged by the `z` absorption here.
  have hstep1Z :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition) coefficient.1 = coefficient.1 := by
    apply FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
    exact Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
      A coefficient hkernel
  let kernelCoefficient :
      NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
    ⟨coefficient, hkernel⟩
  let pq : NormalForm.BlockCount.corePQBlock A hPairDis :=
    Basis26.FourthKernelBasis.corePQOfFourthA2Kernel A kernelCoefficient
  have hA8 (j : source.finePartition.delta1) :
      source.finePartition.wBasis.repr pq
          (Sum.inl (Sum.inl (Sum.inl j))) = 0 := by
    rw [FinePartition.a8Coeff_eq_pDeltaOne]
    change source.finePartition.pBasis.repr
        (NormalForm.BlockCount.corePProjOnFourth A hPairDis coefficient)
          (FinePartition.delta1PIndex source.finePartition j) = 0
    rw [← source.fourthK4Source_deltaOne_eq_pDeltaOne
      A f hkernel j]
    exact congrFun hk4
      (Sum.inr (Sum.inr
        (Basis26.FourthRow.deltaOneIndexEquiv source.finePartition j)))
  have htail :=
    FinePartition.pDeltaTail_eq_shear_qDeltaTail_of_a8Coeff_eq_zero
      source.finePartition source.terminalQ.2 pq hA8
  funext j
  have hp :=
    source.fourthSourcePrivateDeltaReadout_pDeltaTail
      A hnormal hUsup f j
  dsimp only at hp
  change source.fourthSourcePrivateDeltaReadout A hnormal hUsup
      (Sum.inl (source.deltaTailIndexEquiv j)) f =
    source.finePartition.pBasis.repr
      (NormalForm.BlockCount.corePProj A U
        (FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition) coefficient.1))
      (FinePartition.tailOmegaPIndex source.finePartition (Sum.inl j)) at hp
  rw [hstep1] at hp
  have hq (k : source.finePartition.deltaTail) :=
    source.fourthSourcePrivateDeltaReadout_qDeltaTail
      A hnormal hUsup f k
  rw [hp]
  change source.finePartition.pBasis.repr pq.1.1
      (FinePartition.tailOmegaPIndex source.finePartition (Sum.inl j)) = _
  rw [congrFun htail j]
  apply congrArg
    (fun q => FinePartition.deltaTailShear source.finePartition q j)
  funext k
  rw [hq k]
  rw [hstep1, hstep1Z]
  rfl

end Grassmann.Pseudorandom
