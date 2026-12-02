import Grassmann.Pseudorandom.Eq30.FourthStep1.SourcePairs
import Grassmann.Pseudorandom.Eq30.FourthSource.FrequencyReadout

/-!
# The row-4 paper source frequency reads the Step-1 normalised `Γ̄` block

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The basis-(26) chart
`FinePartition.SevenBlockData.fullBasis26CoordinateEquiv` has the §5.5 Step-1 `p`-pivot
substitution as its innermost factor, and `Basis26.finalPureLeftAmbientReadout` is built on the
matching sheared ambient basis `NormalForm.step1PAmbientBasis`.  Consequently the paper's row-4
static coordinates `MainTheorem.Eq30.paperRowSourceStaticFrequency data (data.paperRows hnormal) 3`
read the Step-1 normalised `Γ̄` block, i.e. `Basis26.Source.step1FinalGammaBarFrequency`
(`MainTheorem.Eq30.finalGammaBarStaticFrequency_paperRowFourth`), whose vanishing under the
`K4`, `Psi7b` and private-Q hypotheses is
`Basis26.Source.step1GammaBarKernelReadout_eq_zero_of_k4_psi_qDelta_zero`.

This is why `MainTheorem.Eq30.finalGammaBarStaticFrequency_eq_of_k4_psi_qDelta_eq` holds.  In
unsheared coordinates it is false for a generic `A`; see the module
`Grassmann.Pseudorandom.Eq30.FourthStep1.GammaBarResidue`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- **The pure-left static restriction sees only the form-(18) block.**  Both
the paper's row-4 coordinates and the complete semantic M4 source read the same
`Γ ⊕ Γ̄` values, because the `Γ`/`Γ̄` static readout is blind to the two
intersection-kernel blocks in which the two coefficient vectors differ. -/
theorem MainTheorem.Eq30.fourthSemanticSourceMap_pureLeft_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : Fin idx.1 → F2)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.fourthSemanticSourceMap (data.fourthCoefficientSourceMap hnormal x)
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u))) =
      (data.basis26Basis hnormal).repr (data.fourthSourceToPhysical x).1
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u))) := by
  classical
  -- The two coefficient vectors: the raw ambient `repr` of the row `fourthSourceToPhysical x`,
  -- and the embedded complete fourth coefficient.
  set y : Fin (FullRowRankMap.fourRowSpaceDim A) → F2 :=
    (data.fourthSourceToPhysical x).1 with hy
  have hleft :
      data.fourthSemanticSourceMap (data.fourthCoefficientSourceMap hnormal x)
          (Sum.inl (semanticPureLeftStaticIndex data
            (FinePartition.FourthRowRank.fourthGammaSplitEquiv
              A data.hPairDis u))) =
        FinePartition.FourthRowRank.pureLeftProj A data.U
          (FinePartition.Step1.step1AmbientShear A data.source.finePartition
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                (data.fourthRawForm18SourceMap
                  (data.fourthCoefficientSourceMap hnormal x))).1)).1) u := by
    exact fullBasis26PureLeftStaticReadout_coordinates data hnormal
      (data.fourthRawForm18SourceMap
        (data.fourthCoefficientSourceMap hnormal x)) u
  have hright :
      (data.basis26Basis hnormal).repr y
          (Sum.inl (semanticPureLeftStaticIndex data
            (FinePartition.FourthRowRank.fourthGammaSplitEquiv
              A data.hPairDis u))) =
        FinePartition.FourthRowRank.pureLeftProj A data.U
          (FinePartition.Step1.step1AmbientShear A data.source.finePartition
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2
                ((NormalForm.ambientBasis A hnormal data.hPairDis
                  data.hUsup).repr y)).1)).1) u := by
    rw [Basis26.NormalForm.basis26Basis,
      data.source.basis26StaticLiveOriginalAmbientBasis_repr
        A hnormal data.hUsup]
    exact fullBasis26PureLeftStaticReadout_coordinates data hnormal
      ((NormalForm.ambientBasis A hnormal data.hPairDis data.hUsup).repr y) u
  -- The two form-(18) restrictions agree: both are the complete fourth
  -- coefficient of the row `fourthSourceToPhysical x`.
  have hcoeff :
      ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2
            (data.fourthRawForm18SourceMap
              (data.fourthCoefficientSourceMap hnormal x))).1)).1 =
        ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2
            ((NormalForm.ambientBasis A hnormal data.hPairDis
              data.hUsup).repr y)).1)).1 := by
    rw [NormalForm.fst_fst_sumFinsupp_eq_lcomapDomain,
      NormalForm.fst_fst_sumFinsupp_eq_lcomapDomain]
    have hraw :
        data.fourthRawForm18SourceMap
            (data.fourthCoefficientSourceMap hnormal x) =
          Finsupp.mapDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            ((Basis26.FourthRow.physicalToCoefficient A hnormal data.hPairDis
              data.hUsup (data.fourthSourceToPhysical x) :
                NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
                  A data.hPairDis) :
              NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                A data.U →₀ F2) := by
      unfold Basis26.NormalForm.fourthRawForm18SourceMap
        Basis26.NormalForm.fourthCoefficientSourceMap
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply]
      rw [(Basis26.FourthRow.liveStaticCoefficientBasis data.source.sharedA2
        data.source.finePartition).equivFun.symm_apply_apply]
      rfl
    rw [hraw, Finsupp.leftInverse_lcomapDomain_mapDomain]
    ext j
    exact (Basis26.FourthRow.physical_coefficientCoordinate A hnormal
      data.hUsup (data.fourthSourceToPhysical x) j).symm
  rw [hleft, hright, hcoeff]

/-- The paper's row-4 static frequency agrees with the complete semantic M4 frequency
`fourthSemanticFrequency` of the canonical fourth source at every pure-left static index. -/
theorem MainTheorem.Eq30.paperRowSourceStaticFrequency_fourth_pureLeft
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 frequency
        (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u)) =
      data.fourthSemanticFrequency
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency)
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u))) := by
  classical
  unfold MainTheorem.Eq30.paperRowSourceStaticFrequency
    MainTheorem.Eq30.Canonical.fourthSource
    Basis26.NormalForm.fourthSemanticFrequency
  rw [dualFrequencyAction_comp]
  unfold dualFrequencyAction
  apply Finset.sum_congr rfl
  intro k _
  rw [MainTheorem.Boundary.commonAmbientCoeffMap]
  simp only [LinearMap.comp_apply]
  refine congrArg (fun coefficient : F2 => coefficient • frequency k) ?_
  refine Eq.symm ?_
  rw [MainTheorem.Eq30.fourthSemanticSourceMap_pureLeft_apply data hnormal
    (Pi.single k 1) u]
  change (data.basis26Basis hnormal).repr
      (data.fourthSourceToPhysical (Pi.single k 1)).1
      (Sum.inl (semanticPureLeftStaticIndex data
        (FinePartition.FourthRowRank.fourthGammaSplitEquiv
          A data.hPairDis u))) =
    data.paperCoordinateEquiv hnormal
      (data.fourthSourceToPhysical (Pi.single k 1)).1
      (data.paperSplit.symm (Sum.inl (semanticPureLeftStaticIndex data
        (FinePartition.FourthRowRank.fourthGammaSplitEquiv
          A data.hPairDis u))))
  rw [data.paperCoordinateEquiv_apply_static]

/-- **The final `Γ̄` block of the paper's row-4 static frequency.**  It is the
Step-1 normalised `Γ̄` frequency of the canonical complete fourth source. -/
theorem MainTheorem.Eq30.finalGammaBarStaticFrequency_paperRowFourth
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.finalGammaBarStaticFrequency data
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 frequency) =
      data.source.step1FinalGammaBarFrequency A
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency) := by
  classical
  have hrestrict :
      MainTheorem.Eq30.semanticPureLeftStaticFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 frequency) =
        MainTheorem.Eq30.semanticPureLeftStaticFrequency data
          (fun static => data.fourthSemanticFrequency
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency)
            (Sum.inl static)) := by
    funext i
    have hi :
        FinePartition.FourthRowRank.fourthGammaSplitEquiv A data.hPairDis
            ((FinePartition.FourthRowRank.fourthGammaSplitEquiv
              A data.hPairDis).symm i) = i :=
      (FinePartition.FourthRowRank.fourthGammaSplitEquiv
        A data.hPairDis).apply_symm_apply i
    unfold MainTheorem.Eq30.semanticPureLeftStaticFrequency
    rw [← hi]
    exact MainTheorem.Eq30.paperRowSourceStaticFrequency_fourth_pureLeft data
      hnormal frequency _
  rw [← MainTheorem.Eq30.finalGammaBarStaticFrequency_fourthSemantic data
    (MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency)]
  unfold MainTheorem.Eq30.finalGammaBarStaticFrequency
    MainTheorem.Eq30.finalPureLeftStaticFrequency
  rw [hrestrict]

end Grassmann.Pseudorandom
