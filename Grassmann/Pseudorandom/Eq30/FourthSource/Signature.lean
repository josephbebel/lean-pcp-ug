import Grassmann.Pseudorandom.Eq30.FourthSource.HeadRecovery
import Grassmann.Pseudorandom.Eq30.FourthPsi.SourceReadout
import Grassmann.Pseudorandom.Eq30.FourthRange.Recovery
import Grassmann.Pseudorandom.Eq30.FourthSource.TailShear

/-!
# Fourth-source live and private signature

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). If the live readout
`fourthSourceLiveMap` (the basis-(26) live coordinates) and all `Psi7b` readouts (the
`z_{Ψ₇b}` coordinates of the rows `A₇b` of the §5.5 Step 2 split of `A₇`) of a fourth source
vanish, the reconstructed fourth coefficient lies in the post-A2 kernel
`NormalForm.BlockCount.fourthA2Kernel` (the span of the lifts of `A₈ … A₁₃`). The Lemma A.3 tail
shear `FinePartition.deltaTailShear` then determines its private P-tail (the static
`p_{Δ[2:m]}` coordinates) from its private Q-tail (`q_{Δ[2:m]}`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A fourth source whose live readout `fourthSourceLiveMap` and `Psi7b` readouts vanish
reconstructs to a coefficient in the post-A2 kernel. -/
theorem Basis26.Source.fourthSourceCoefficient_mem_fourthA2Kernel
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
    (hlive : source.fourthSourceLiveMap A hnormal hUsup f = 0)
    (hpsi : ∀ psi : Fin source.a7KernelCount,
      source.fourthSourcePsiReadout A hnormal hUsup psi f = 0) :
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm f ∈
      NormalForm.BlockCount.fourthA2Kernel A hPairDis := by
  apply Basis26.FourthRow.coefficient_mem_fourthA2Kernel_of_a2Source_zero
  · intro head
    rw [← source.fourthSourceLiveMap_apply_headLivePivot
      A hnormal hUsup f head, hlive]
    rfl
  · intro range
    rw [← source.fourthSourceLiveMap_apply_a7RangeZ
      A hnormal hUsup f range, hlive]
    rfl
  · intro psi
    rw [← source.fourthSourcePsiReadout_eq_coordinate
      A hnormal hUsup f psi]
    exact hpsi psi

/-- The complete scalar fourth-source signature: if the live readout `fourthSourceLiveMap` and
the `Psi7b` readouts vanish, the private P-tail is the Lemma A.3 shear `deltaTailShear`
of the private Q-tail. -/
theorem Basis26.Source.fourthSourcePrivateDelta_p_eq_tailShear_q_of_live_psi_zero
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
    (hlive : source.fourthSourceLiveMap A hnormal hUsup f = 0)
    (hpsi : ∀ psi : Fin source.a7KernelCount,
      source.fourthSourcePsiReadout A hnormal hUsup psi f = 0) :
    (fun j : source.finePartition.deltaTail =>
      source.fourthSourcePrivateDeltaReadout A hnormal hUsup
        (Sum.inl (source.deltaTailIndexEquiv j)) f) =
      FinePartition.deltaTailShear source.finePartition
        (fun j : source.finePartition.deltaTail =>
          source.fourthSourcePrivateDeltaReadout A hnormal hUsup
            (Sum.inr (source.deltaTailIndexEquiv j)) f) := by
  apply source.fourthSourcePrivateDelta_p_eq_tailShear_q
    A hnormal hUsup f
  · exact source.fourthSourceCoefficient_mem_fourthA2Kernel
      A hnormal hUsup f hlive hpsi
  · exact hlive

end Grassmann.Pseudorandom
