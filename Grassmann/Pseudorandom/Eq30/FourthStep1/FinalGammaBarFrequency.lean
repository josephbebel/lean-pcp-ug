import Grassmann.Pseudorandom.Eq30.FourthStep1.GammaBarVanishing
import Grassmann.Pseudorandom.Eq30.FourthSource.FrequencySignature
import Grassmann.Pseudorandom.Eq30.Psi.Orthogonality
import Grassmann.Pseudorandom.Eq30.StaticBatch.DeltaCharacter

/-!
# The Step-1-normalised final GammaBar frequency of M₄

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). Step 1 of §5.5 performs the simultaneous pivot
substitution (absorbing `u` into the `p` pivots, `p_i ↦ p_i + σ_i(u)`) before the final
pure-left (`u`) coordinates are read.  This file applies that substitution to the complete `M₄`
coefficient source (an `M₄` coefficient vector written as its `K₄` part and its static part).

The map `Basis26.Source.step1FinalGammaBarSourceMap` reconstructs the fourth coefficient from
its complete source, embeds it in the ambient form-(18) coefficient space, applies
`FinePartition.Step1.step1AmbientShear`, projects to the pure-left summand, and reads the final
`GammaBar` basis coordinates (the `u_{Γ̄}` coordinates after Step 3 of §5.5, `Γ̄` being the `u`
variables outside the `A₁₂` pivots `Γ`).  The resulting frequency `step1FinalGammaBarFrequency`
is the dual frequency in the coordinates used after Step 1, not the unsheared static frequency
of the original ambient basis. The main results are that it vanishes when the `K4`, `Psi7b`
(the `z_{Ψ₇b}` coordinates of `A₇b`) and private-Q (the static `q_{Δ_{[2:m]}}` batch)
frequencies vanish, and the corresponding equality statement for pairs of fourth-row
frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The complete fourth-source readout after the paper's Step-1 pivot shear: reconstruct the
coefficient, apply `step1AmbientShear`, project to the pure-left block and read its coordinates
at the final `GammaBar` indices `FinalGammaBarIndex` (before relabelling them by `Fin`). -/
noncomputable def Basis26.Source.step1FinalGammaBarSourceMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition → F2) →ₗ[F2]
      (FinePartition.A11.FinalPureLeftBasis.FinalGammaBarIndex A
        (hPairDis := hPairDis) source.finePartition → F2) :=
  LinearMap.pi fun gammaBar =>
    (Finsupp.lapply
        (Sum.inr gammaBar :
          FinePartition.A11.FinalPureLeftBasis.FinalGammaIndex A
              (hPairDis := hPairDis) source.finePartition ⊕
            FinePartition.A11.FinalPureLeftBasis.FinalGammaBarIndex A
              (hPairDis := hPairDis) source.finePartition)).comp
      ((FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis A
          source.finePartition).repr.toLinearMap.comp
        ((FinePartition.FourthRowRank.pureLeftProj A U).comp
          ((FinePartition.Step1.step1AmbientShear A
              source.finePartition).toLinearMap.comp
            ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A hPairDis).subtype.comp
              (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
                source.finePartition).equivFun.symm.toLinearMap))))

/-- The complete Step-1 source map agrees with the normalised kernel readout
`FinePartition.Step1.step1GammaBarKernelReadout` when the reconstructed coefficient lies in the
post-A.2 kernel `NormalForm.BlockCount.fourthA2Kernel` (the fourth-row coefficient vectors left
after the seven Lemma A.2 blocks `A₁ … A₇` are removed). -/
theorem Basis26.Source.step1FinalGammaBarSourceMap_eq_kernelReadout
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
    (gammaBar : FinePartition.A11.FinalPureLeftBasis.FinalGammaBarIndex A
      (hPairDis := hPairDis) source.finePartition) :
    source.step1FinalGammaBarSourceMap A f gammaBar =
      FinePartition.Step1.step1GammaBarKernelReadout A source.finePartition
        gammaBar
        (⟨(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
              source.finePartition).equivFun.symm f, hkernel⟩ :
          NormalForm.BlockCount.fourthA2Kernel A hPairDis) := by
  unfold Basis26.Source.step1FinalGammaBarSourceMap
    FinePartition.Step1.step1GammaBarKernelReadout
    FinePartition.Step1.step1PureLeftProjOnFourthA2Kernel
    FinePartition.Step1.corePProjOnFourthA2Kernel
    FinePartition.FourthRowRank.pureLeftProjOnFourthA2Kernel
  simp only [LinearMap.pi_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.add_apply]
  rw [FinePartition.Step1.pureLeftProj_step1AmbientShear]
  rfl

/-- The `V`-valued final `GammaBar` frequency of a complete fourth source: the dual frequency of
`step1FinalGammaBarSourceMap`, with the final `GammaBar` indices relabelled by
`Fin (finalGammaBarCount …)`. -/
noncomputable def Basis26.Source.step1FinalGammaBarFrequency
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (target : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → V) :
    Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A
      source.finePartition) → V := by
  classical
  exact dualFrequencyAction
    ((LinearMap.funLeft F2 F2
      (FinePartition.A11.FinalPureLeftBasis.finalGammaBarEquivFin A
        source.finePartition).symm).comp
      (source.step1FinalGammaBarSourceMap A)) target

/-- The Step-1-normalised final `GammaBar` frequency of a complete fourth source vanishes if its
`K4` coordinates, its `Psi7b` frequency and its private-Q frequency all vanish. -/
theorem Basis26.Source.step1FinalGammaBarFrequency_eq_zero_of_k4_psi_qDelta_zero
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
    (hpsi : source.fourthPsiFrequency A hnormal hUsup target = 0)
    (hqDelta : ∀ t : source.finePartition.deltaTail,
      source.fourthPrivateDeltaFrequency A hnormal hUsup target
        (Sum.inr (source.deltaTailIndexEquiv t)) = 0) :
    source.step1FinalGammaBarFrequency A target = 0 := by
  classical
  let basis := Module.finBasis F2 V
  funext gammaBar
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
      basis.repr (source.fourthPsiFrequency A hnormal hUsup target psi)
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
  have hkernel :
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm scalarTarget ∈
        NormalForm.BlockCount.fourthA2Kernel A hPairDis := by
    apply Basis26.FourthRow.coefficient_mem_fourthA2Kernel_of_a2Source_zero
    · intro head
      exact congrFun hk4Scalar (Sum.inl head)
    · intro range
      exact congrFun hk4Scalar (Sum.inr (Sum.inl range))
    · intro psi
      rw [← source.fourthSourcePsiReadout_eq_coordinate
        A hnormal hUsup scalarTarget psi]
      exact hpsiScalar psi
  have hqDeltaCoordinate (t : source.finePartition.deltaTail) :
      basis.repr
          (source.fourthPrivateDeltaFrequency A hnormal hUsup target
            (Sum.inr (source.deltaTailIndexEquiv t))) coordinate =
        source.fourthSourcePrivateDeltaReadout A hnormal hUsup
          (Sum.inr (source.deltaTailIndexEquiv t)) scalarTarget := by
    unfold Basis26.Source.fourthPrivateDeltaFrequency
    rw [repr_dualFrequencyAction basis]
    rw [dualFrequencyAction_eq_linearMap_apply]
    rfl
  have hqDeltaScalar (t : source.finePartition.deltaTail) :
      source.fourthSourcePrivateDeltaReadout A hnormal hUsup
          (Sum.inr (source.deltaTailIndexEquiv t)) scalarTarget = 0 := by
    rw [← hqDeltaCoordinate t, hqDelta]
    simp
  have hscalar (gammaBar :
      FinePartition.A11.FinalPureLeftBasis.FinalGammaBarIndex A
        (hPairDis := hPairDis) source.finePartition) :
      source.step1FinalGammaBarSourceMap A scalarTarget gammaBar = 0 := by
    rw [source.step1FinalGammaBarSourceMap_eq_kernelReadout A scalarTarget
      hkernel gammaBar]
    exact source.step1GammaBarKernelReadout_eq_zero_of_k4_psi_qDelta_zero
      A hnormal hUsup scalarTarget hkernel hk4Scalar hqDeltaScalar gammaBar
  simp only [Pi.zero_apply, map_zero]
  unfold Basis26.Source.step1FinalGammaBarFrequency
  rw [repr_dualFrequencyAction basis]
  rw [dualFrequencyAction_eq_linearMap_apply]
  simp only [LinearMap.comp_apply]
  exact hscalar
    ((FinePartition.A11.FinalPureLeftBasis.finalGammaBarEquivFin A
      source.finePartition).symm gammaBar)

/-- Two fourth-row frequencies with equal `K4` source frequencies, equal `Psi7b` frequencies
and equal private-Q frequencies have canonical fourth sources with equal Step-1-normalised final
`GammaBar` frequencies. -/
theorem MainTheorem.Eq30.step1FinalGammaBarFrequency_eq_of_k4_psi_qDelta_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : Fin idx.1 → V)
    (hk4 :
      dualFrequencyAction (data.fourthK4SourceMap hnormal) first =
        dualFrequencyAction (data.fourthK4SourceMap hnormal) second)
    (hpsi :
      MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second))
    (hqDelta :
      MainTheorem.Eq30.staticQDeltaFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 first) =
        MainTheorem.Eq30.staticQDeltaFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 second)) :
    data.source.step1FinalGammaBarFrequency A
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal first) =
      data.source.step1FinalGammaBarFrequency A
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal second) := by
  classical
  let firstSource :=
    MainTheorem.Eq30.Canonical.fourthSource data hnormal first
  let secondSource :=
    MainTheorem.Eq30.Canonical.fourthSource data hnormal second
  have hk4Source :
      (fun k : Basis26.FourthRow.K4Index data.source.sharedA2
        data.source.finePartition => firstSource (Sum.inl k)) =
        fun k => secondSource (Sum.inl k) := by
    funext k
    have hk := congrFun hk4 k
    change
      dualFrequencyAction
          ((LinearMap.funLeft F2 F2 Sum.inl).comp
            (data.fourthCoefficientSourceMap hnormal)) first k =
        dualFrequencyAction
          ((LinearMap.funLeft F2 F2 Sum.inl).comp
            (data.fourthCoefficientSourceMap hnormal)) second k at hk
    rw [← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply] at hk
    exact hk
  have hk4Zero :
      (fun k : Basis26.FourthRow.K4Index data.source.sharedA2
        data.source.finePartition =>
          (firstSource + secondSource) (Sum.inl k)) = 0 := by
    funext k
    change firstSource (Sum.inl k) + secondSource (Sum.inl k) = 0
    rw [congrFun hk4Source k]
    exact add_self_eq_zero_of_f2 _
  have hpsiSource :
      data.source.fourthPsiFrequency A hnormal data.hUsup
          (firstSource + secondSource) = 0 := by
    unfold Basis26.Source.fourthPsiFrequency
    funext psi
    change
      dualFrequencyAction
          (LinearMap.pi (fun _ : Unit =>
            data.source.fourthSourcePsiReadout
              A hnormal data.hUsup psi))
          (fun input => firstSource input + secondSource input) () = 0
    rw [dualFrequencyAction_add]
    change
      data.source.fourthPsiFrequency A hnormal data.hUsup firstSource psi +
        data.source.fourthPsiFrequency A hnormal data.hUsup secondSource psi = 0
    unfold firstSource secondSource
    rw [← data.fourthSourceStaticFrequency_psi hnormal first psi]
    rw [← data.fourthSourceStaticFrequency_psi hnormal second psi]
    have hpsiAt := congrFun hpsi psi
    change
      MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 first (Sum.inr psi) =
        MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 second (Sum.inr psi) at hpsiAt
    rw [hpsiAt]
    exact add_self_eq_zero_of_f2 _
  have hsourceQ (delta : Fin data.source.deltaTailCount) :
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          firstSource (Sum.inr delta) =
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          secondSource (Sum.inr delta) := by
    unfold firstSource secondSource
    rw [← data.fourthSourceStaticFrequency_privateDelta
      hnormal first (Sum.inr delta)]
    rw [← data.fourthSourceStaticFrequency_privateDelta
      hnormal second (Sum.inr delta)]
    exact congrFun hqDelta delta
  have hqDeltaSource (tail : data.source.finePartition.deltaTail) :
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup
          (firstSource + secondSource)
          (Sum.inr (data.source.deltaTailIndexEquiv tail)) = 0 := by
    unfold Basis26.Source.fourthPrivateDeltaFrequency
    change
      dualFrequencyAction
          (LinearMap.pi (fun _ : Unit =>
            data.source.fourthSourcePrivateDeltaReadout A hnormal data.hUsup
              (Sum.inr (data.source.deltaTailIndexEquiv tail))))
          (fun input => firstSource input + secondSource input) () = 0
    rw [dualFrequencyAction_add]
    change
      data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup firstSource
          (Sum.inr (data.source.deltaTailIndexEquiv tail)) +
        data.source.fourthPrivateDeltaFrequency A hnormal data.hUsup secondSource
          (Sum.inr (data.source.deltaTailIndexEquiv tail)) = 0
    rw [hsourceQ]
    exact add_self_eq_zero_of_f2 _
  have hzero :=
    data.source.step1FinalGammaBarFrequency_eq_zero_of_k4_psi_qDelta_zero
      A hnormal data.hUsup (firstSource + secondSource) hk4Zero hpsiSource
        hqDeltaSource
  unfold Basis26.Source.step1FinalGammaBarFrequency at hzero ⊢
  change dualFrequencyAction _
      (fun input => firstSource input + secondSource input) =
    (fun _ => 0) at hzero
  change dualFrequencyAction _ firstSource = dualFrequencyAction _ secondSource
  exact (dualFrequencyAction_add_eq_zero_iff_eq_of_f2 _
    firstSource secondSource).mp hzero

end Grassmann.Pseudorandom
