import Grassmann.Pseudorandom.Basis26.FirstRowSupport.DeltaSupport
import Grassmann.Pseudorandom.Basis26.Private.DeltaReadout
import Grassmann.Pseudorandom.Basis26.SecondRowSupport.DeltaSupport
import Grassmann.Pseudorandom.Basis26.ThirdRow.PhysicalSurjectivity
import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.DeltaAxes
import Grassmann.Pseudorandom.Basis26.ThirdRow.PrivateDiagonal

/-!
# Private-Delta readout on the third-row generators

In the basis-(26) construction of Khot–Minzer–Safra (ECCC TR18-006), each of the four classes of
Section 5.2 generators of the third rowspace (A, mixed, pure-left, pure-right; the family
`generatedFactorFirstThreeForm18ThirdRowFamily`) has equal readouts on the P and Q copies of
each private Delta coordinate after the complete basis-(26) transform
(`Basis26.Source.thirdQuotientPrivateDeltaReadout`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open Grassmann.Pseudorandom.NormalForm.Assembly Boolean

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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
  (delta : Fin source.deltaTailCount)

/-- The A generators of the third rowspace have zero, hence equal, private-Delta
readouts on the P and Q copies. -/
theorem Basis26.Source.thirdRowA_pDelta_eq_qDelta
    (a : NormalForm.BlockCount.AIndex U) :
    source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inl delta)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inl a)) =
      source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inr delta)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inl a)) := by
  let basis := NormalForm.firstThreeBasis A hnormal hPairDis hUsup
  have hrepr :
      basis.repr
          (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
            A U (Sum.inl a)) =
        Finsupp.single (Basis26.FullAIndex A U a) 1 := by
    rw [show
      NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inl a) =
        NormalForm.firstThreeBasis A hnormal hPairDis hUsup
          (Basis26.FullAIndex A U a) by
      rw [NormalForm.firstThreeBasis_apply]
      rfl]
    exact basis.repr_self _
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_apply]
  rw [hrepr]
  rw [← Finsupp.embDomain_eq_mapDomain]
  have hp := source.fullBasis26_aAxis_static_eq_zero A hnormal hUsup
    (Finsupp.single a 1) (source.pDeltaStaticIndex A delta)
  have hq := source.fullBasis26_aAxis_static_eq_zero A hnormal hUsup
    (Finsupp.single a 1) (source.qDeltaStaticIndex A delta)
  rw [show Basis26.fullAAxisMap A U (Finsupp.single a 1) =
      Finsupp.single (Basis26.FullAIndex A U a) 1 by
    simp [Basis26.fullAAxisMap]] at hp hq
  simp only [Basis26.Source.privateDeltaStaticIndex]
  rw [hp, hq]

/-- The mixed third-row generators, which are the matched `p+q` diagonals, have equal
private-Delta readouts on the P and Q copies. -/
theorem Basis26.Source.thirdRowMixed_pDelta_eq_qDelta
    (mixed : NormalForm.Assembly.GeneratedFactorFirstThreeMixedIndex A) :
    source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inl delta)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inl mixed))) =
      source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inr delta)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inl mixed))) := by
  rw [
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_apply]
  simp only [map_add, (NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self]
  have haxis :
    Finsupp.single
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable
            A U mixed) 1 +
        Finsupp.single
          (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable
            A U mixed) 1 =
      Basis26.fullPAxisMap A U (Finsupp.single mixed 1) +
        Basis26.fullQAxisMap A U (Finsupp.single mixed 1) := by
    simp [Basis26.fullPAxisMap, Basis26.FullPIndex,
      NormalForm.BlockCount.generatedFactorFirstThreeForm18CorePIndexIncl.eq_def,
      Basis26.fullQAxisMap, Basis26.FullQIndex]
  rw [haxis]
  rw [← Finsupp.embDomain_eq_mapDomain]
  have hdiag := source.mixedDiagonal_privateStatic_eq A hnormal hUsup
    (Finsupp.single mixed 1) (Sum.inl (Sum.inl delta))
  rw [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    Basis26.extendByKernelBlocks_apply_fullVariables,
    Finsupp.embDomain_eq_mapDomain]
  simp only [Basis26.Source.privateDeltaStaticIndex]
  exact hdiag

/-- The pure-left third-row generators have equal readouts on the P and Q copies of each private
Delta coordinate (both copies avoid them). -/
theorem Basis26.Source.thirdRowPureLeft_pDelta_eq_qDelta
    (pureLeft : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inl delta)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inl pureLeft)))) =
      source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inr delta)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inl pureLeft)))) := by
  rw [
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureLeft_eq_fullVariable,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_apply]
  simp only [(NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self]
  rw [← Finsupp.embDomain_eq_mapDomain]
  rw [Finsupp.embDomain_single]
  rw [show
    (Function.Embedding.inl.trans Function.Embedding.inl)
        (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable
          A U pureLeft) =
      Sum.inl (Sum.inl
        (FinePartition.FourthRowRank.pureLeftVariableIncl A U pureLeft)) by
    rfl]
  have hp := source.pureLeftAxisAtom_privateDelta_eq_zero
    A hnormal hUsup pureLeft 1 (Sum.inl delta)
  have hq := source.pureLeftAxisAtom_privateDelta_eq_zero
    A hnormal hUsup pureLeft 1 (Sum.inr delta)
  simp only [Basis26.Source.privateDeltaStaticIndex] at hp hq ⊢
  rw [hp, hq]

/-- The pure-right third-row generators have equal readouts on the P and Q copies of each private
Delta coordinate (both copies avoid them). -/
theorem Basis26.Source.thirdRowPureRight_pDelta_eq_qDelta
    (pureRight : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inl delta)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inr pureRight)))) =
      source.thirdQuotientPrivateDeltaReadout A hnormal hUsup (Sum.inr delta)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily
          A U (Sum.inr (Sum.inr (Sum.inr pureRight)))) := by
  rw [
    NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureRight_eq_fullVariable,
    ← NormalForm.firstThreeBasis_apply A hnormal hPairDis hUsup]
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_apply]
  rw [Basis26.Source.thirdQuotientPrivateDeltaReadout_apply]
  simp only [(NormalForm.firstThreeBasis A hnormal hPairDis hUsup).repr_self]
  rw [← Finsupp.embDomain_eq_mapDomain]
  rw [Finsupp.embDomain_single]
  rw [show
    (Function.Embedding.inl.trans Function.Embedding.inl)
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
          A U pureRight) =
      Sum.inl (Sum.inl
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
          A U pureRight)) by
    rfl]
  have hp := source.pureRightAxisAtom_privateDelta_eq_zero
    A hnormal hUsup pureRight 1 (Sum.inl delta)
  have hq := source.pureRightAxisAtom_privateDelta_eq_zero
    A hnormal hUsup pureRight 1 (Sum.inr delta)
  simp only [Basis26.Source.privateDeltaStaticIndex] at hp hq ⊢
  rw [hp, hq]

end Grassmann.Pseudorandom
