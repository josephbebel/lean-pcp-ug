import Grassmann.Pseudorandom.Basis26.GammaBarReadout
import Grassmann.Pseudorandom.Eq30.FourthSource.FrequencyReadout

/-!
# The M4 `GammaBar` readout

This file defines the linear functional that reads a `GammaBar` coordinate from a complete fourth
coefficient source (`Basis26.Source.fourthSourceGammaBarReadout`) and shows that it agrees with
the `GammaBar` coordinate of basis (26) on the fourth paper row
(`fourthSourceGammaBarReadout_apply`). Hence the M4 `GammaBar` static frequency of equation (30)
is the dual action of these readouts on the complete coefficient-source frequency
(`fourthSourceStaticFrequency_gammaBar`). The notation is that of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The `GammaBar` coordinate of a complete fourth coefficient source, as a linear functional:
map the coefficient vector back to the fourth triple-quotient row space and apply the third
quotient `GammaBar` readout. -/
noncomputable def Basis26.Source.fourthSourceGammaBarReadout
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
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition → F2) →ₗ[F2] F2 :=
  (source.thirdQuotientGammaBarReadout A hnormal hUsup gammaBar).comp
    ((Basis26.TripleQuotientRowSpace A 3).subtype.comp
      ((Basis26.FourthRow.tripleQuotientEquivCoefficient
        A hnormal hPairDis hUsup).symm.toLinearMap.comp
        (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm.toLinearMap))

/-- For every source vector `x`, the `GammaBar` readout of its fourth coefficient source equals
the corresponding `GammaBar` coordinate of the fourth paper row applied to `x`. -/
theorem Basis26.NormalForm.fourthSourceGammaBarReadout_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : Fin idx.1 → F2)
    (gammaBar : Fin
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) :
    data.source.fourthSourceGammaBarReadout A hnormal data.hUsup gammaBar
        (data.fourthCoefficientSourceMap hnormal x) =
      (data.paperRows hnormal 3 :
        (Fin idx.1 → F2) →ₗ[F2] (Fin data.paperDimension → F2)) x
          (data.paperSplit.symm
            (Sum.inl (data.source.gammaBarStaticIndex A gammaBar))) := by
  calc
    _ = data.source.thirdQuotientGammaBarReadout A hnormal data.hUsup gammaBar
          (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)) := by
      unfold Basis26.Source.fourthSourceGammaBarReadout
        Basis26.NormalForm.fourthCoefficientSourceMap
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [(Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
        data.source.finePartition).equivFun.symm_apply_apply]
      unfold Basis26.FourthRow.physicalToCoefficient
      rw [LinearMap.comp_apply]
      exact congrArg
        (fun q : Basis26.TripleQuotientRowSpace A 3 =>
          data.source.thirdQuotientGammaBarReadout
            A hnormal data.hUsup gammaBar q.1)
        ((Basis26.FourthRow.tripleQuotientEquivCoefficient A hnormal
          data.hPairDis data.hUsup).symm_apply_apply
            (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)))
    _ = _ := by
      change data.source.thirdQuotientGammaBarReadout
          A hnormal data.hUsup gammaBar
          (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)) =
        data.paperCoordinateEquiv hnormal (data.fourthSourceToPhysical x).1
          (data.paperSplit.symm
            (Sum.inl (data.source.gammaBarStaticIndex A gammaBar)))
      rw [data.paperCoordinateEquiv_apply_static]
      change data.source.thirdQuotientGammaBarReadout
          A hnormal data.hUsup gammaBar
          (Basis26.toTripleQuotient A 3 (data.fourthSourceToPhysical x)).1 =
        data.source.ambientGammaBarReadout A hnormal data.hUsup gammaBar
          ((NormalForm.ambientBasis A hnormal data.hPairDis data.hUsup).repr
            (data.fourthSourceToPhysical x).1)
      rw [data.source.ambientGammaBarReadout_ignoresKernelBlocks]
      rw [Basis26.physical_fullVariableCoordinates A hnormal data.hUsup 3
        (data.fourthSourceToPhysical x)]
      unfold Basis26.Source.thirdQuotientGammaBarReadout
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply]
      rw [Finsupp.embDomain_eq_mapDomain]

/-- The `GammaBar` frequency of a complete fourth coefficient-source frequency: the dual action
of the readouts `fourthSourceGammaBarReadout` on it. -/
noncomputable def Basis26.Source.fourthGammaBarFrequency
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
    Fin (FinePartition.FourthRowRank.fourthGammaBar A hPairDis) → V := by
  classical
  exact fun gammaBar => dualFrequencyAction
    (LinearMap.pi (fun _ : Unit =>
      source.fourthSourceGammaBarReadout A hnormal hUsup gammaBar)) target ()

/-- The M4 `GammaBar` static frequency of a source frequency is `fourthGammaBarFrequency` of its
complete coefficient-source frequency. -/
theorem Basis26.NormalForm.fourthSourceStaticFrequency_gammaBar
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V)
    (gammaBar : Fin
      (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 frequency
        (data.source.gammaBarStaticIndex A gammaBar) =
      data.source.fourthGammaBarFrequency A hnormal data.hUsup
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency)
        gammaBar := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency
    MainTheorem.Eq30.Canonical.fourthSource
    Basis26.Source.fourthGammaBarFrequency
  rw [dualFrequencyAction_comp]
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  simp only [LinearMap.comp_apply]
  rw [LinearMap.pi_apply]
  exact congrArg (fun coefficient : F2 => coefficient • frequency k)
    (data.fourthSourceGammaBarReadout_apply
      hnormal (Pi.single k 1) gammaBar).symm

end Grassmann.Pseudorandom
