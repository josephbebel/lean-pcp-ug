import Grassmann.Pseudorandom.Eq30.FourthSource.FrequencyReadout
import Grassmann.Pseudorandom.Eq30.FourthSource.Signature
import Grassmann.Pseudorandom.Eq29.CoefficientMaps.FourthFactorInjectiveMap

/-!
# The fourth-frequency signature for `V`-valued frequencies

This file belongs to the treatment of `M₄` in equation (30) of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). There `Psi7b` is the static
batch `z_{Ψ₇b}` of `A₇b`, the kernel part of the family `A₇` of basis (19) after §5.5 Step 2,
and the private `P`-tail and `Q`-tail are the two static batches of `p` and `q` coordinates
indexed by `Δ_{[2:m]} = Δ₂ ∪ … ∪ Δ_m` from the Lemma A.3 partition; the live frequency is the
frequency on the coordinates Fourier-expanded in (29).

The scalar statement `Basis26.Source.fourthSourcePrivateDelta_p_eq_tailShear_q_of_live_psi_zero`
is lifted to `V`-valued frequencies coordinatewise, through a finite basis of `V`. So a complete
`V`-valued fourth source frequency with vanishing live and `Psi7b` frequencies has private
`P`-tail frequency equal to the Lemma A.3 tail shear of its private `Q`-tail frequency
(`fourthPrivateDeltaFrequency_p_eq_tailShear_q`); the same holds when the `K4` part of the
frequency, rather than the full live frequency, vanishes
(`fourthPrivateDeltaFrequency_p_eq_tailShear_q_of_k4_psi_zero`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v w u

/-- Taking one module-basis coordinate commutes with a dual frequency action. -/
theorem repr_dualFrequencyAction
    {κ : Type w} {ι : Type u} {β : Type*}
    {V : Type v} [Fintype κ] [DecidableEq κ]
    [AddCommMonoid V] [Module F2 V]
    (basis : Module.Basis β F2 V)
    (map : (κ → F2) →ₗ[F2] (ι → F2))
    (target : κ → V) (coordinate : β) (output : ι) :
    basis.repr (dualFrequencyAction map target output) coordinate =
      dualFrequencyAction map
        (fun input => basis.repr (target input) coordinate) output := by
  classical
  unfold dualFrequencyAction
  rw [map_sum]
  simp_rw [map_smul]
  change (Finsupp.lapply coordinate :
      (β →₀ F2) →ₗ[F2] F2)
      (∑ input, map (Pi.single input 1) output • basis.repr (target input)) =
    ∑ input, map (Pi.single input 1) output •
      (basis.repr (target input)) coordinate
  rw [map_sum]
  rfl

/-- The live frequency of a complete fourth coefficient-source frequency: the dual action of the
fourth source live map `fourthSourceLiveMap` on `target`. -/
noncomputable def Basis26.Source.fourthLiveFrequency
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
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (target : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → V) :
    source.simultaneousLiveIndex → V := by
  classical
  exact dualFrequencyAction
    (source.fourthSourceLiveMap A hnormal hUsup) target

/-- The Lemma A.3 tail shear `FinePartition.deltaTailShear`, acting by its dual action on
`V`-valued private-`Q` tail frequencies. -/
noncomputable def Basis26.Source.fourthTailShearFrequency
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (frequency : source.finePartition.deltaTail → V) :
    source.finePartition.deltaTail → V := by
  classical
  exact dualFrequencyAction
    (FinePartition.deltaTailShear source.finePartition) frequency

/-- **The fourth-frequency signature.** If the live frequency and the `Psi7b` frequency of a
`V`-valued fourth source frequency `target` vanish, its private `P`-tail frequency is the
Lemma A.3 tail shear of its private `Q`-tail frequency. -/
theorem Basis26.Source.fourthPrivateDeltaFrequency_p_eq_tailShear_q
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
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (target : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → V)
    (hlive :
      source.fourthLiveFrequency A hnormal hUsup target = 0)
    (hpsi : source.fourthPsiFrequency A hnormal hUsup target = 0) :
    (fun j : source.finePartition.deltaTail =>
      source.fourthPrivateDeltaFrequency A hnormal hUsup target
        (Sum.inl (source.deltaTailIndexEquiv j))) =
      source.fourthTailShearFrequency
        (fun j : source.finePartition.deltaTail =>
          source.fourthPrivateDeltaFrequency A hnormal hUsup target
            (Sum.inr (source.deltaTailIndexEquiv j))) := by
  classical
  let basis := Module.finBasis F2 V
  funext tail
  apply basis.repr.injective
  ext coordinate
  let scalarTarget :
      Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition → F2 :=
    fun input => basis.repr (target input) coordinate
  have hliveScalar :
      source.fourthSourceLiveMap A hnormal hUsup scalarTarget = 0 := by
    rw [← dualFrequencyAction_eq_linearMap_apply]
    funext output
    rw [← repr_dualFrequencyAction basis
      (source.fourthSourceLiveMap A hnormal hUsup) target coordinate output]
    change basis.repr
      (source.fourthLiveFrequency A hnormal hUsup target output)
        coordinate = 0
    rw [hlive]
    simp
  have hpsiCoordinate (psi : Fin source.a7KernelCount) :
      basis.repr
          (source.fourthPsiFrequency A hnormal hUsup target psi)
          coordinate =
        source.fourthSourcePsiReadout A hnormal hUsup psi scalarTarget := by
    unfold Basis26.Source.fourthPsiFrequency
    rw [repr_dualFrequencyAction basis]
    rw [dualFrequencyAction_eq_linearMap_apply]
    rfl
  have hpsiScalar (psi : Fin source.a7KernelCount) :
      source.fourthSourcePsiReadout A hnormal hUsup psi scalarTarget = 0 := by
    rw [← hpsiCoordinate psi, hpsi]
    simp
  have hprivateCoordinate
      (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
      basis.repr
          (source.fourthPrivateDeltaFrequency A hnormal hUsup target slot)
          coordinate =
        source.fourthSourcePrivateDeltaReadout
          A hnormal hUsup slot scalarTarget := by
    unfold Basis26.Source.fourthPrivateDeltaFrequency
    rw [repr_dualFrequencyAction basis]
    rw [dualFrequencyAction_eq_linearMap_apply]
    rfl
  have hscalar :=
    source.fourthSourcePrivateDelta_p_eq_tailShear_q_of_live_psi_zero
      A hnormal hUsup scalarTarget hliveScalar hpsiScalar
  rw [hprivateCoordinate]
  unfold Basis26.Source.fourthTailShearFrequency
  rw [repr_dualFrequencyAction basis]
  simp_rw [hprivateCoordinate]
  rw [dualFrequencyAction_eq_linearMap_apply]
  exact congrFun hscalar tail

/-- The fourth-frequency signature with the `K4` hypothesis: if the `K4` part of `target` and its
`Psi7b` frequency vanish, its private `P`-tail frequency is the Lemma A.3 tail shear of its
private `Q`-tail frequency. No hypothesis on the full live frequency is needed. -/
theorem Basis26.Source.fourthPrivateDeltaFrequency_p_eq_tailShear_q_of_k4_psi_zero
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
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (target : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → V)
    (hk4 :
      (fun k : Basis26.FourthRow.K4Index source.sharedA2
        source.finePartition => target (Sum.inl k)) = 0)
    (hpsi : source.fourthPsiFrequency A hnormal hUsup target = 0) :
    (fun j : source.finePartition.deltaTail =>
      source.fourthPrivateDeltaFrequency A hnormal hUsup target
        (Sum.inl (source.deltaTailIndexEquiv j))) =
      source.fourthTailShearFrequency
        (fun j : source.finePartition.deltaTail =>
          source.fourthPrivateDeltaFrequency A hnormal hUsup target
            (Sum.inr (source.deltaTailIndexEquiv j))) := by
  classical
  let basis := Module.finBasis F2 V
  funext tail
  apply basis.repr.injective
  ext coordinate
  let scalarTarget :
      Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition → F2 :=
    fun input => basis.repr (target input) coordinate
  have hk4Scalar :
      (fun k : Basis26.FourthRow.K4Index source.sharedA2
        source.finePartition => scalarTarget (Sum.inl k)) = 0 := by
    funext k
    change basis.repr (target (Sum.inl k)) coordinate = 0
    rw [congrFun hk4 k]
    simp
  have hpsiCoordinate (psi : Fin source.a7KernelCount) :
      basis.repr
          (source.fourthPsiFrequency A hnormal hUsup target psi)
          coordinate =
        source.fourthSourcePsiReadout A hnormal hUsup psi scalarTarget := by
    unfold Basis26.Source.fourthPsiFrequency
    rw [repr_dualFrequencyAction basis]
    rw [dualFrequencyAction_eq_linearMap_apply]
    rfl
  have hpsiScalar (psi : Fin source.a7KernelCount) :
      source.fourthSourcePsiReadout A hnormal hUsup psi scalarTarget = 0 := by
    rw [← hpsiCoordinate psi, hpsi]
    simp
  have hprivateCoordinate
      (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
      basis.repr
          (source.fourthPrivateDeltaFrequency A hnormal hUsup target slot)
          coordinate =
        source.fourthSourcePrivateDeltaReadout
          A hnormal hUsup slot scalarTarget := by
    unfold Basis26.Source.fourthPrivateDeltaFrequency
    rw [repr_dualFrequencyAction basis]
    rw [dualFrequencyAction_eq_linearMap_apply]
    rfl
  have hscalar :=
    source.fourthSourcePrivateDelta_p_eq_tailShear_q_of_k4_psi_zero
      A hnormal hUsup scalarTarget hk4Scalar hpsiScalar
  rw [hprivateCoordinate]
  unfold Basis26.Source.fourthTailShearFrequency
  rw [repr_dualFrequencyAction basis]
  simp_rw [hprivateCoordinate]
  rw [dualFrequencyAction_eq_linearMap_apply]
  exact congrFun hscalar tail

end Grassmann.Pseudorandom
