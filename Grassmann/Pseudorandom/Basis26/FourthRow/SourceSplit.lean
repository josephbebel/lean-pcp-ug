import Grassmann.Pseudorandom.Basis26.FourthRow.Coordinates
import Grassmann.Pseudorandom.Basis26.FourthRow.LinearCombination
import Grassmann.Pseudorandom.Eq29.Fourier.FirstThreeSection

/-!
# Fourth-row source split in basis (26)

For equation (29) of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have near-perfect
expansion" (ECCC TR18-006), factor `λ₄` (§7): the fourth-row coefficient space is written in the
coefficient basis `Basis26.FourthRow.liveStaticCoefficientBasis`, indexed by `K4 ⊕ Static`,
where `K4` indexes the generators of `rowspan(M₄)` displayed in the live block `K₄` of (29) and
`Static` the remaining generators. On this index the live map of the fourth row (reading the
coordinates on the live variables `CleanKVariableIndex`) is the clean `K4` map of equation (29)
(the map with the `σ(·)` shifts removed) on the `K4` summand plus a `σ` map
`Basis26.Source.fourthSigmaMap` on the whole index; the `σ` map includes the live contributions
of the static coefficient directions. The file also states the identity for the action on
Fourier frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The fourth-row live map `fourthCoefficientLiveMap`, with its domain written in the
`K4 ⊕ Static` coefficient basis. -/
noncomputable def Basis26.Source.fourthSourceLiveMap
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
    (source : Basis26.Source A hPairDis) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (source.fourthCoefficientLiveMap A hnormal hUsup).comp
    (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).equivFun.symm.toLinearMap

/-- The clean `K4` map `clearedFourthMap`, applied to the `K4` summand of the `K4 ⊕ Static`
index. -/
noncomputable def Basis26.Source.fourthCleanSourceMap
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (source.clearedFourthMap A).comp
    (LinearMap.funLeft F2 F2
      (fun k =>
        (Sum.inl k : Basis26.FourthRow.CoefficientSplitIndex
          source.sharedA2 source.finePartition)))

/-- The `σ` part of the fourth-row live map, defined as
`fourthSourceLiveMap - fourthCleanSourceMap`. Its domain is the whole `K4 ⊕ Static` index, so it
contains both the `σ` terms of the `K4` generators and the live contributions of the static
generators. -/
noncomputable def Basis26.Source.fourthSigmaMap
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
    (source : Basis26.Source A hPairDis) :
    (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
          source.finePartition → F2) →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  source.fourthSourceLiveMap A hnormal hUsup -
    source.fourthCleanSourceMap A

/-- Equation (29) of TR18-006 for the fourth row: the live map is the clean `K4` map on the `K4`
summand plus `fourthSigmaMap` (immediate from the definition of `fourthSigmaMap`). -/
theorem Basis26.Source.fourthSourceLiveMap_eq_clean_add_sigma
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
    (source : Basis26.Source A hPairDis) :
    source.fourthSourceLiveMap A hnormal hUsup =
      source.fourthCleanSourceMap A +
        source.fourthSigmaMap A hnormal hUsup := by
  apply LinearMap.ext
  intro frequency
  funext live
  change source.fourthSourceLiveMap A hnormal hUsup frequency live =
    source.clearedFourthMap A (fun k => frequency (Sum.inl k)) live +
      (source.fourthSourceLiveMap A hnormal hUsup frequency live -
        source.clearedFourthMap A (fun k => frequency (Sum.inl k)) live)
  abel

/-- Equation (29) on Fourier frequencies: the dual action of the fourth-row live map on a
frequency is the dual action of the clean `K4` map on its `K4` part plus the dual action of
`fourthSigmaMap` on the whole frequency, static part included. -/
theorem Basis26.Source.dualFrequencyAction_fourthSourceLiveMap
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
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition)]
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (frequency :
      Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition → V) :
    dualFrequencyAction (source.fourthSourceLiveMap A hnormal hUsup) frequency =
      dualFrequencyAction (source.clearedFourthMap A)
          (fun k => frequency (Sum.inl k)) +
        dualFrequencyAction (source.fourthSigmaMap A hnormal hUsup) frequency := by
  classical
  rw [source.fourthSourceLiveMap_eq_clean_add_sigma A hnormal hUsup]
  unfold Basis26.Source.fourthCleanSourceMap
  rw [dualFrequencyAction_addMap, ← dualFrequencyAction_comp]
  have hprojection :
      dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inl) frequency =
        fun k => frequency (Sum.inl k) := by
    funext k
    rw [dualFrequencyAction_funLeft_apply]
  rw [hprojection]

end Grassmann.Pseudorandom
