import Grassmann.Pseudorandom.Eq30.Diagonal.Step1PartialFourierCovariance
import Grassmann.Pseudorandom.Eq30.FourthStep1.FinalGammaBarFrequency
import Grassmann.Pseudorandom.Eq30.Final.GammaBarStaticFrequency
import Grassmann.Pseudorandom.Eq30.FourthSource.FrequencyReadout
import Grassmann.Pseudorandom.Eq30.FourthSource.TailReadout

/-!
# The fourth-row frequency in basis (26) and the Step-1 shear

This file is part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006). The fourth matrix `M₄` of
Theorem 2.15 contributes a coefficient vector indexed by
`Basis26.FourthRow.CoefficientSplitIndex` (its `K4` coordinates followed by its static
coordinates). Step 1 of §5.5 is a shear of the form-(18) coefficient space (absorbing `u` into
the `p` pivots, `p_i ↦ p_i + σ_i(u)`); equation (30) then splits the basis-(26) coordinates into
static coordinates and live coordinates (the `K` variables of §7 with the `σ(·)` terms
removed).

The file writes the `M₄` coefficient vector in basis-(26) coordinates, with and without the
Step-1 shear, and computes the dual frequencies (`dualFrequencyAction`) of these maps on the
`Psi7b` (the `z_{Ψ₇b}` coordinates of `A₇b`), private-`Δ` (the two static batches
`p_{Δ_{[2:m]}}`, `q_{Δ_{[2:m]}}`) and final `Γ̄` (`GammaBar`: the `u` variables outside the
`A₁₂` pivots `Γ`, after Step 3 of §5.5) coordinates. The `Psi7b` and private-`Δ` components
are the same with and without the shear.

The main result, `MainTheorem.Eq30.finalGammaBarStaticFrequency_fourthSemantic`, says that the
final `Γ̄` component of the basis-(26) dual frequency is
`Basis26.Source.step1FinalGammaBarFrequency`, the frequency obtained by applying the Step-1 shear
in the original ambient coordinates and reading off the final `Γ̄` coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The linear map sending an `M₄` coefficient vector to the corresponding vector on the
form-(18) ambient basis index, with zero entries on both intersection-kernel blocks. -/
noncomputable def Basis26.NormalForm.fourthRawForm18SourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
        data.source.finePartition → F2) →ₗ[F2]
      (data.form18BasisIndex →₀ F2) :=
  (Finsupp.lmapDomain F2 F2
      (Function.Embedding.inl.trans Function.Embedding.inl)).comp
    ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A data.hPairDis).subtype.comp
      (Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
        data.source.finePartition).equivFun.symm.toLinearMap)

/-- The `M₄` coefficient vector written in basis-(26) coordinates
(`basis26CoordinateChange` after `fourthRawForm18SourceMap`), without the Step-1 shear. -/
noncomputable def Basis26.NormalForm.fourthSemanticSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
        data.source.finePartition → F2) →ₗ[F2]
      (data.source.simultaneousSplitIndex A → F2) :=
  (Finsupp.linearEquivFunOnFinite F2 F2
      (data.source.simultaneousSplitIndex A)).toLinearMap.comp
    (data.basis26CoordinateChange.toLinearMap.comp
      data.fourthRawForm18SourceMap)

/-- The `M₄` coefficient vector written in basis-(26) coordinates after first applying the
Step-1 shear `step1Form18CoefficientEquiv`. -/
noncomputable def Basis26.NormalForm.step1FourthSemanticSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
        data.source.finePartition → F2) →ₗ[F2]
      (data.source.simultaneousSplitIndex A → F2) :=
  (Finsupp.linearEquivFunOnFinite F2 F2
      (data.source.simultaneousSplitIndex A)).toLinearMap.comp
    (data.basis26CoordinateChange.toLinearMap.comp
      (data.step1Form18CoefficientEquiv.toLinearMap.comp
        data.fourthRawForm18SourceMap))

/-- `step1FourthSemanticSourceMap` is `step1SemanticCoefficientEquivFun` applied after
`fourthSemanticSourceMap`. -/
theorem Basis26.NormalForm.step1FourthSemanticSourceMap_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (source : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → F2) :
    data.step1FourthSemanticSourceMap source =
      data.step1SemanticCoefficientEquivFun
        (data.fourthSemanticSourceMap source) := by
  unfold Basis26.NormalForm.step1FourthSemanticSourceMap
    Basis26.NormalForm.fourthSemanticSourceMap
    Basis26.NormalForm.step1SemanticCoefficientEquivFun
    Basis26.NormalForm.step1SemanticCoefficientEquiv
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply]
  rw [(Finsupp.linearEquivFunOnFinite F2 F2
      (data.source.simultaneousSplitIndex A)).symm_apply_apply,
    data.basis26CoordinateChange.symm_apply_apply]

/-- Without the Step-1 shear, the `Psi7b` coordinate of the basis-(26) image of an `M₄`
coefficient vector is `fourthSourcePsiReadout`. -/
theorem Basis26.NormalForm.fourthSemanticSourceMap_psi
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (sourceFrequency : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → F2)
    (psi : Fin data.source.a7KernelCount) :
    data.fourthSemanticSourceMap sourceFrequency
        (Sum.inl (Sum.inr psi)) =
      data.source.fourthSourcePsiReadout A data.hnormal data.hUsup psi
        sourceFrequency := by
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
      data.source.finePartition).equivFun.symm sourceFrequency
  unfold Basis26.NormalForm.fourthSemanticSourceMap
    Basis26.NormalForm.fourthRawForm18SourceMap
    Basis26.Source.fourthSourcePsiReadout
    Basis26.Source.thirdQuotientPsiReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [Finsupp.linearEquivFunOnFinite_apply]
  rw [Basis26.NormalForm.basis26CoordinateChange, LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    ← Finsupp.embDomain_eq_mapDomain,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  rw [Finsupp.embDomain_eq_mapDomain]
  change data.source.a7PsiCoordinate A data.hnormal data.hUsup psi
      (FinePartition.A11.AmbientShear.fineA11AmbientShear
        A data.source.finePartition
        (FinePartition.Step1.step1ZAmbientShear A data.U
          (FinePartition.Step1.step1ZSupportedCorrection
            data.source.sharedA2 data.source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A data.U
            (FinePartition.Step1.step1YSupportedCorrection
              data.source.sharedA2 data.source.finePartition)
            (FinePartition.Step1.step1AmbientShear A data.source.finePartition
              ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A data.hPairDis).subtype coefficient))))) =
    data.source.a7PsiCoordinate A data.hnormal data.hUsup psi
      ((NormalForm.firstThreeBasis A data.hnormal data.hPairDis data.hUsup).repr
        ((Basis26.FourthRow.tripleQuotientEquivCoefficient A data.hnormal
          data.hPairDis data.hUsup).symm coefficient).1)
  rw [data.source.a7PsiCoordinate_ambientShear,
    data.source.a7PsiCoordinate_step1ZAmbientShear,
    data.source.a7PsiCoordinate_step1YAmbientShear,
    data.source.a7PsiCoordinate_step1AmbientShear]
  congr 1
  exact (Basis26.FourthRow.tripleQuotientEquivCoefficient_repr
    A data.hnormal data.hUsup coefficient).symm

/-- Without the Step-1 shear, each of the two private-`Δ` coordinates of the basis-(26) image of an
`M₄` coefficient vector is `fourthSourcePrivateDeltaReadout`. -/
theorem Basis26.NormalForm.fourthSemanticSourceMap_privateDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (sourceFrequency : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → F2)
    (slot : Fin data.source.deltaTailCount ⊕
      Fin data.source.deltaTailCount) :
    data.fourthSemanticSourceMap sourceFrequency
        (Sum.inl (data.source.privateDeltaStaticIndex A slot)) =
      data.source.fourthSourcePrivateDeltaReadout A data.hnormal data.hUsup slot
        sourceFrequency := by
  let coefficient :=
    (Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
      data.source.finePartition).equivFun.symm sourceFrequency
  unfold Basis26.NormalForm.fourthSemanticSourceMap
    Basis26.NormalForm.fourthRawForm18SourceMap
    Basis26.Source.fourthSourcePrivateDeltaReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [Finsupp.linearEquivFunOnFinite_apply]
  rw [Basis26.NormalForm.basis26CoordinateChange, LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    ← Finsupp.embDomain_eq_mapDomain,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  rw [Finsupp.embDomain_eq_mapDomain]
  change data.source.privateDeltaReadout A data.hnormal data.hUsup slot
      (FinePartition.A11.AmbientShear.fineA11AmbientShear
        A data.source.finePartition
        (FinePartition.Step1.step1ZAmbientShear A data.U
          (FinePartition.Step1.step1ZSupportedCorrection
            data.source.sharedA2 data.source.finePartition)
          (FinePartition.Step1.step1YAmbientShear A data.U
            (FinePartition.Step1.step1YSupportedCorrection
              data.source.sharedA2 data.source.finePartition)
            (FinePartition.Step1.step1AmbientShear A data.source.finePartition
              ((NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                A data.hPairDis).subtype coefficient))))) =
    data.source.thirdQuotientPrivateDeltaReadout A data.hnormal data.hUsup slot
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient A data.hnormal
        data.hPairDis data.hUsup).symm coefficient).1
  rw [← data.source.ambientPrivateDeltaReadout_embedded]
  rw [data.source.thirdQuotientPrivateDeltaReadout_eq_embedded]
  rw [Basis26.FourthRow.tripleQuotientEquivCoefficient_repr]
  rfl

/-- With the Step-1 shear, the `Psi7b` coordinate of the basis-(26) image of an `M₄` coefficient
vector is still `fourthSourcePsiReadout`. -/
theorem Basis26.NormalForm.step1FourthSemanticSourceMap_psi_readout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (sourceFrequency : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → F2)
    (psi : Fin data.source.a7KernelCount) :
    data.step1FourthSemanticSourceMap sourceFrequency
        (Sum.inl (Sum.inr psi)) =
      data.source.fourthSourcePsiReadout A data.hnormal data.hUsup psi
        sourceFrequency := by
  rw [data.step1FourthSemanticSourceMap_apply,
    data.step1SemanticCoefficientEquivFun_psi]
  exact data.fourthSemanticSourceMap_psi sourceFrequency psi

/-- With the Step-1 shear, both private-`Δ` coordinates of the basis-(26) image of an `M₄`
coefficient vector are still `fourthSourcePrivateDeltaReadout`. -/
theorem Basis26.NormalForm.step1FourthSemanticSourceMap_privateDelta_readout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (sourceFrequency : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → F2)
    (slot : Fin data.source.deltaTailCount ⊕
      Fin data.source.deltaTailCount) :
    data.step1FourthSemanticSourceMap sourceFrequency
        (Sum.inl (data.source.privateDeltaStaticIndex A slot)) =
      data.source.fourthSourcePrivateDeltaReadout A data.hnormal data.hUsup slot
        sourceFrequency := by
  rw [data.step1FourthSemanticSourceMap_apply,
    data.step1SemanticCoefficientEquivFun_privateDelta]
  exact data.fourthSemanticSourceMap_privateDelta sourceFrequency slot

/-- The `Fin`-indexed `GammaBar` coordinate of `finalPureLeftNumericCoordinateEquiv` is the
corresponding coordinate of `finalPureLeftBasis`, transported along `finalGammaBarEquivFin`. -/
theorem FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv_gammaBar_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H : Basis26.FinePartition A hPairDis)
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (gammaBar : Fin
      (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount A H)) :
    (Finsupp.linearEquivFunOnFinite F2 F2 _)
          (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
            A H x)
          (Sum.inr gammaBar) =
      (FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis A H).repr x
        (Sum.inr
          ((FinePartition.A11.FinalPureLeftBasis.finalGammaBarEquivFin
            A H).symm gammaBar)) := by
  let e := Equiv.sumCongr
    (FinePartition.A11.FinalPureLeftBasis.finalGammaEquivFin A H)
    (FinePartition.A11.FinalPureLeftBasis.finalGammaBarEquivFin A H)
  change (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
      A H).repr x (Sum.inr gammaBar) = _
  rw [FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis,
    Module.Basis.repr_reindex]
  rw [Finsupp.equivMapDomain_eq_mapDomain]
  change (Finsupp.mapDomain e
      ((FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis A H).repr x))
        (Sum.inr gammaBar) = _
  have htarget :
      Sum.inr gammaBar =
        e (Sum.inr
          ((FinePartition.A11.FinalPureLeftBasis.finalGammaBarEquivFin
            A H).symm gammaBar)) := by
    simp [e]
  rw [htarget, Finsupp.mapDomain_apply_of_injective e.injective]

/-- The final `Γ̄` coordinates of the basis-(26) image of an `M₄` coefficient vector (via
`fourthSemanticSourceMap`, with no Step-1 shear composed) are given by
`Basis26.Source.step1FinalGammaBarSourceMap`, which applies the Step-1 shear in the ambient space.

No extra shear is needed: the basis-(26) chart applies the §5.5 Step-1 substitution `Φ_P` first,
before the L/J/K split, and so does the `Γ`/`Γ̄` readout. Composing `step1Form18CoefficientEquiv`
as well would apply the shear, an involution, twice and undo it. -/
theorem Basis26.NormalForm.fourthSemantic_finalGammaBar_readout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (sourceFrequency : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → F2)
    (gammaBar : Fin
      (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
        A data.source.finePartition)) :
    data.finalToSemanticPureLeftCoordinateEquiv.symm
          (semanticPureLeftStaticRestriction data
            (fun static => data.fourthSemanticSourceMap
              sourceFrequency (Sum.inl static)))
          (Sum.inr gammaBar) =
      data.source.step1FinalGammaBarSourceMap A sourceFrequency
        ((FinePartition.A11.FinalPureLeftBasis.finalGammaBarEquivFin
          A data.source.finePartition).symm gammaBar) := by
  let raw := data.fourthRawForm18SourceMap sourceFrequency
  let physical :=
    (NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr.symm
      raw
  have hambient :
      (NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup).repr
          physical =
        raw := by
    exact (NormalForm.ambientBasis A data.hnormal data.hPairDis
      data.hUsup).repr.apply_symm_apply raw
  let fullSource :=
    (NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A data.hPairDis).subtype
      ((Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
        data.source.finePartition).equivFun.symm sourceFrequency)
  have hraw :
      raw = Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl) fullSource := by
    unfold raw Basis26.NormalForm.fourthRawForm18SourceMap fullSource
    simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.embDomain_eq_mapDomain]
    rfl
  have hrawFull :
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2 raw).1)).1) =
        fullSource := by
    rw [hraw]
    ext coordinate
    rw [Finsupp.fst_sumFinsuppLEquivProdFinsupp,
      Finsupp.fst_sumFinsuppLEquivProdFinsupp,
      Finsupp.embDomain_eq_mapDomain]
    change (Finsupp.mapDomain
      (Function.Embedding.inl.trans Function.Embedding.inl) fullSource)
        ((Function.Embedding.inl.trans Function.Embedding.inl) coordinate) =
      fullSource coordinate
    rw [Finsupp.mapDomain_apply_of_injective
      (Function.Embedding.inl.trans Function.Embedding.inl).injective]
  -- On the form-(18) block the Step-1 normalised basis acts by
  -- `FinePartition.Step1.step1AmbientShear`
  -- (`NormalForm.lcomapDomain_step1FullAmbientCoefficientEquiv`), so the `Γ̄` readout of the
  -- ambient vector is the Step-1 readout of its coefficient.
  have hfull :
      (Finsupp.lcomapDomain (R := F2) (M := F2)
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (Function.Embedding.inl.trans Function.Embedding.inl).injective)
          ((NormalForm.step1PAmbientBasis A data.hnormal data.hUsup
            data.source.finePartition).repr physical) =
        FinePartition.Step1.step1AmbientShear A data.source.finePartition
          fullSource := by
    rw [NormalForm.step1PAmbientBasis_repr,
      NormalForm.lcomapDomain_step1FullAmbientCoefficientEquiv, hambient, hraw,
      Finsupp.embDomain_eq_mapDomain,
      Finsupp.leftInverse_lcomapDomain_mapDomain]
  have hsemantic :
      data.fourthSemanticSourceMap sourceFrequency =
        fun coordinate =>
          (data.basis26Basis data.hnormal).repr physical coordinate := by
    funext coordinate
    change data.basis26CoordinateChange raw coordinate = _
    rw [Basis26.NormalForm.basis26Basis,
      data.source.basis26StaticLiveOriginalAmbientBasis_repr
        A data.hnormal data.hUsup, hambient]
    rfl
  have hpure := basis26PureLeftStaticRestriction data data.hnormal physical
  have hpure' :
      semanticPureLeftStaticRestriction data
          (fun static => data.fourthSemanticSourceMap
            sourceFrequency (Sum.inl static)) =
        data.finalToSemanticPureLeftCoordinateEquiv
          (Basis26.finalPureLeftAmbientReadout A data.hnormal data.hUsup
            data.source.finePartition physical) := by
    simpa only [hsemantic] using hpure
  rw [hpure', data.finalToSemanticPureLeftCoordinateEquiv.symm_apply_apply]
  unfold Basis26.finalPureLeftAmbientReadout
    Basis26.physicalPureLeftReadout
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [hfull,
    FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv_gammaBar_apply]
  unfold Basis26.Source.step1FinalGammaBarSourceMap fullSource
  rfl

/-- The linear map sending an `M₄` coefficient vector to the final `Γ̄` coordinates (indexed by
`Fin`) of its basis-(26) image under `fourthSemanticSourceMap`. The basis-(26) chart already
includes the Step-1 shear, so none is composed here. -/
noncomputable def Basis26.NormalForm.fourthFinalGammaBarSourceMap
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Basis26.FourthRow.CoefficientSplitIndex data.source.sharedA2
        data.source.finePartition → F2) →ₗ[F2]
      (Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
        A data.source.finePartition) → F2) :=
  (LinearMap.funLeft F2 F2 Sum.inr).comp
    (data.finalToSemanticPureLeftCoordinateEquiv.symm.toLinearMap.comp
      ((semanticPureLeftStaticRestriction data).comp
        ((LinearMap.funLeft F2 F2 Sum.inl).comp
          data.fourthSemanticSourceMap)))

/-- `fourthFinalGammaBarSourceMap` equals `Basis26.Source.step1FinalGammaBarSourceMap`
reindexed along `finalGammaBarEquivFin`. -/
theorem Basis26.NormalForm.fourthFinalGammaBarSourceMap_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    data.fourthFinalGammaBarSourceMap =
      (LinearMap.funLeft F2 F2
        (FinePartition.A11.FinalPureLeftBasis.finalGammaBarEquivFin
          A data.source.finePartition).symm).comp
        (data.source.step1FinalGammaBarSourceMap A) := by
  apply LinearMap.ext
  intro sourceFrequency
  funext gammaBar
  unfold Basis26.NormalForm.fourthFinalGammaBarSourceMap
  simp only [LinearMap.comp_apply, LinearMap.funLeft_apply,
    LinearEquiv.coe_toLinearMap]
  exact data.fourthSemantic_finalGammaBar_readout
    sourceFrequency gammaBar

/-- The dual frequency of `fourthSemanticSourceMap`: the `M₄` frequency `target`, written on the
basis-(26) index without the Step-1 shear. `step1FourthSemanticFrequency` is the sheared
version. -/
noncomputable def Basis26.NormalForm.fourthSemanticFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    data.source.simultaneousSplitIndex A → V := by
  classical
  exact dualFrequencyAction data.fourthSemanticSourceMap target

/-- The dual frequency of `step1FourthSemanticSourceMap`: the `M₄` frequency `target`, written on
the basis-(26) index after the Step-1 shear. -/
noncomputable def Basis26.NormalForm.step1FourthSemanticFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    data.source.simultaneousSplitIndex A → V := by
  classical
  exact dualFrequencyAction data.step1FourthSemanticSourceMap target

/-- The `Psi7b` component of `step1FourthSemanticFrequency` is the fourth-row frequency
`fourthPsiFrequency`. -/
theorem MainTheorem.Eq30.staticPsiFrequency_step1FourthSemantic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    MainTheorem.Eq30.staticPsiFrequency data
        (fun static => data.step1FourthSemanticFrequency target
          (Sum.inl static)) =
      data.source.fourthPsiFrequency A data.hnormal data.hUsup target := by
  classical
  funext psi
  unfold MainTheorem.Eq30.staticPsiFrequency
    Basis26.NormalForm.step1FourthSemanticFrequency
    Basis26.Source.fourthPsiFrequency
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro sourceCoordinate _
  rw [LinearMap.pi_apply]
  exact congrArg (fun coefficient : F2 => coefficient • target sourceCoordinate)
    (data.step1FourthSemanticSourceMap_psi_readout
      (Pi.single sourceCoordinate 1) psi)

/-- Each private-`Δ` component of `step1FourthSemanticFrequency` is the fourth-row frequency
`fourthPrivateDeltaFrequency`. -/
theorem Basis26.NormalForm.step1FourthSemanticFrequency_privateDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (slot : Fin data.source.deltaTailCount ⊕
      Fin data.source.deltaTailCount) :
    data.step1FourthSemanticFrequency target
        (Sum.inl (data.source.privateDeltaStaticIndex A slot)) =
      data.source.fourthPrivateDeltaFrequency A data.hnormal data.hUsup
        target slot := by
  classical
  unfold Basis26.NormalForm.step1FourthSemanticFrequency
    Basis26.Source.fourthPrivateDeltaFrequency
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro sourceCoordinate _
  rw [LinearMap.pi_apply]
  exact congrArg (fun coefficient : F2 => coefficient • target sourceCoordinate)
    (data.step1FourthSemanticSourceMap_privateDelta_readout
      (Pi.single sourceCoordinate 1) slot)

/-- The private-`Q` component (in the batch split of equation (30)) of
`step1FourthSemanticFrequency` is the `Sum.inr` part of `fourthPrivateDeltaFrequency`. -/
theorem MainTheorem.Eq30.staticQDeltaFrequency_step1FourthSemantic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    MainTheorem.Eq30.staticQDeltaFrequency data
        (fun static => data.step1FourthSemanticFrequency target
          (Sum.inl static)) =
      fun delta => data.source.fourthPrivateDeltaFrequency
        A data.hnormal data.hUsup target (Sum.inr delta) := by
  funext delta
  exact data.step1FourthSemanticFrequency_privateDelta target (Sum.inr delta)

/-- The `Psi7b` component of `fourthSemanticFrequency` is the fourth-row frequency
`fourthPsiFrequency`. This is the unsheared version of
`MainTheorem.Eq30.staticPsiFrequency_step1FourthSemantic`; since the basis-(26) chart already
includes the Step-1 shear, it is the frequency read by the fourth-row batch of the paper. -/
theorem MainTheorem.Eq30.staticPsiFrequency_fourthSemantic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    MainTheorem.Eq30.staticPsiFrequency data
        (fun static => data.fourthSemanticFrequency target
          (Sum.inl static)) =
      data.source.fourthPsiFrequency A data.hnormal data.hUsup target := by
  classical
  funext psi
  unfold MainTheorem.Eq30.staticPsiFrequency
    Basis26.NormalForm.fourthSemanticFrequency
    Basis26.Source.fourthPsiFrequency
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro sourceCoordinate _
  rw [LinearMap.pi_apply]
  exact congrArg (fun coefficient : F2 => coefficient • target sourceCoordinate)
    (data.fourthSemanticSourceMap_psi (Pi.single sourceCoordinate 1) psi)

/-- Each private-`Δ` component of `fourthSemanticFrequency` is the fourth-row frequency
`fourthPrivateDeltaFrequency`. -/
theorem Basis26.NormalForm.fourthSemanticFrequency_privateDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (slot : Fin data.source.deltaTailCount ⊕
      Fin data.source.deltaTailCount) :
    data.fourthSemanticFrequency target
        (Sum.inl (data.source.privateDeltaStaticIndex A slot)) =
      data.source.fourthPrivateDeltaFrequency A data.hnormal data.hUsup
        target slot := by
  classical
  unfold Basis26.NormalForm.fourthSemanticFrequency
    Basis26.Source.fourthPrivateDeltaFrequency
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro sourceCoordinate _
  rw [LinearMap.pi_apply]
  exact congrArg (fun coefficient : F2 => coefficient • target sourceCoordinate)
    (data.fourthSemanticSourceMap_privateDelta (Pi.single sourceCoordinate 1)
      slot)

/-- The private-`Q` component (in the batch split of equation (30)) of `fourthSemanticFrequency`
is the `Sum.inr` part of `fourthPrivateDeltaFrequency`. -/
theorem MainTheorem.Eq30.staticQDeltaFrequency_fourthSemantic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    MainTheorem.Eq30.staticQDeltaFrequency data
        (fun static => data.fourthSemanticFrequency target
          (Sum.inl static)) =
      fun delta => data.source.fourthPrivateDeltaFrequency
        A data.hnormal data.hUsup target (Sum.inr delta) := by
  funext delta
  exact data.fourthSemanticFrequency_privateDelta target (Sum.inr delta)

/-- The final `Γ̄` component of the basis-(26) dual frequency `fourthSemanticFrequency` of `M₄`
is `Basis26.Source.step1FinalGammaBarFrequency`.

The basis-(26) chart and the `Γ`/`Γ̄` readout both include the §5.5 Step-1 `p`-pivot
substitution, so it is the frequency without an extra Step-1 shear that matches. -/
theorem MainTheorem.Eq30.finalGammaBarStaticFrequency_fourthSemantic
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V) :
    MainTheorem.Eq30.finalGammaBarStaticFrequency data
        (fun static => data.fourthSemanticFrequency target
          (Sum.inl static)) =
      data.source.step1FinalGammaBarFrequency A target := by
  classical
  unfold Basis26.NormalForm.fourthSemanticFrequency
  unfold Basis26.Source.step1FinalGammaBarFrequency
  rw [← data.fourthFinalGammaBarSourceMap_eq]
  funext gammaBar
  unfold MainTheorem.Eq30.finalGammaBarStaticFrequency
    MainTheorem.Eq30.finalPureLeftStaticFrequency
    MainTheorem.Eq30.semanticPureLeftStaticFrequency
  have hpure :=
    MainTheorem.Eq30.dualFrequencyAction_semanticPureLeftStaticRestriction
      data
      (fun static =>
        dualFrequencyAction data.fourthSemanticSourceMap
          target (Sum.inl static))
  have hpure' :
      (fun i =>
          (fun static =>
            dualFrequencyAction data.fourthSemanticSourceMap
              target (Sum.inl static))
            (semanticPureLeftStaticIndex data i)) =
        dualFrequencyAction (semanticPureLeftStaticRestriction data)
          (fun static =>
            dualFrequencyAction data.fourthSemanticSourceMap
              target (Sum.inl static)) := by
    funext i
    exact congrFun hpure.symm i
  rw [hpure']
  have hstatic :
      (fun static =>
          dualFrequencyAction data.fourthSemanticSourceMap
            target (Sum.inl static)) =
        dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inl)
          (dualFrequencyAction data.fourthSemanticSourceMap target) := by
    funext static
    rw [dualFrequencyAction_funLeft_apply]
  rw [hstatic]
  unfold Basis26.NormalForm.fourthFinalGammaBarSourceMap
  rw [← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply,
    ← dualFrequencyAction_comp, ← dualFrequencyAction_comp,
    ← dualFrequencyAction_comp]

end Grassmann.Pseudorandom
