import Grassmann.Pseudorandom.Eq30.StaticBatch.IndexTransport
import Grassmann.Pseudorandom.Eq30.Diagonal.RestrictedRowPullback
import Grassmann.Pseudorandom.Lemma72.QtSeparation
import Grassmann.Pseudorandom.Basis26.FirstRow.FinalPureLeft
import Grassmann.Pseudorandom.Basis26.Migrated.GammaBarCorrection
import Grassmann.Pseudorandom.Basis26.StaticReadout
import Grassmann.Pseudorandom.FinePartition.A7.RestCoordinates

/-!
# Readout of the final GammaBar batch on the selected M1 source rows

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), §7, in the bound of `Term₁` (Lemma 7.2). Here
GammaBar is the pure-left block `u_{Γ̄}` (the `u` variables that are not pivots of the family `A₁₂`
of basis (19)), *final* coordinates are those after Step 3 of §5.5, `Qt` is the block of
coordinates private to the `M₁` factor (the `t`-block of Lemma 3.20), and the first paper row is
`M₁`. This file studies the static assignment
`semanticStaticOfFinalBatches data V 0 gammaBar 0 0 0`, in which every final batch except
GammaBar is zero, and its readout on the selected `Qt` source rows of the first paper row. It
proves that this assignment is the inverse Step-3 action on `Sum.elim 0 gammaBar`, placed in the
pre-Step-3 pure-left static coordinates (`semanticStaticOfFinalBatches_zero_eq_pureLeftAction`),
that its pairing with any
vector factors through the final pure-left readout
(`finalGammaBarStaticPairing_eq_pureLeftReadout`), and that its readout is zero on the
non-GammaBar selected rows (`finalGammaBarSourceReadout_nonGamma`) and equals `gammaBar` on the
GammaBar selected rows (`finalGammaBarSourceReadout`, under the hypothesis
`hb : data.form18Basis = data.migratedForm18Basis` that the form-(18) basis is basis (26) on
the form-(18) index). These give the GammaBar column of the
block-triangular readout in `Grassmann.Pseudorandom.Eq30.Final.M1PrivatePresentation`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The final-to-semantic pure-left coefficient change and its contravariant action on
assignments are dual: pairing the acted-on assignment with a coefficient equals pairing the
assignment with the transformed coefficient. In particular, a final GammaBar unit coefficient
reads the corresponding final GammaBar value. -/
theorem finalPureLeftGammaBarCovariance
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (g : Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
      A data.source.finePartition)) :
    frequencyCombination
        ((data.semanticPureLeftAssignmentEquivFinal V).symm
          (Sum.elim 0 gammaBar))
        (data.finalToSemanticPureLeftCoordinateEquiv
          (Pi.single (Sum.inr g) 1)) =
      gammaBar g := by
  change frequencyCombination
      (tupleLinearMapAction
        data.finalToSemanticPureLeftCoordinateEquiv.symm.toLinearMap
        (Sum.elim 0 gammaBar))
      (data.finalToSemanticPureLeftCoordinateEquiv
        (Pi.single (Sum.inr g) 1)) = _
  rw [frequencyCombination_tupleLinearMapAction]
  simp [frequencyCombination]

/-- The embedding of the semantic (pre-Step-3) `Gamma ⊕ GammaBar` index into the static
coordinates. -/
def semanticPureLeftStaticIndex
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) ⊕
        Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) →
      data.source.simultaneousStaticIndex A
  | Sum.inl gamma =>
      Sum.inl (Sum.inl (Sum.inl (Sum.inr gamma)))
  | Sum.inr gammaBar =>
      Sum.inl (Sum.inl (Sum.inr gammaBar))

/-- The restriction of a static coefficient vector to its pre-Step-3 `Gamma ⊕ GammaBar`
coordinates, along `semanticPureLeftStaticIndex`. -/
def semanticPureLeftStaticRestriction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (data.source.simultaneousStaticIndex A → F2) →ₗ[F2]
      ((Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis) ⊕
          Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) →
        F2) :=
  LinearMap.funLeft F2 F2 (semanticPureLeftStaticIndex data)

theorem semanticPureLeftStaticIndex_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective (semanticPureLeftStaticIndex data) := by
  intro x y hxy
  rcases x with x | x <;> rcases y with y | y <;>
    simp [semanticPureLeftStaticIndex] at hxy ⊢
  all_goals assumption

theorem simultaneousStaticLiveCoordinateEquiv_pureLeft
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (coordinates :
      (((data.source.sharedA2.fullA7SimultaneousCoefficientIndex
          data.source.finePartition ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2))
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.source.simultaneousStaticLiveCoordinateEquiv A coordinates
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u))) =
      coordinates
        (data.source.simultaneousOriginalPIndex A (Sum.inr u)) := by
  have hpure :
      data.source.simultaneousPRoutingEquiv A (Sum.inr u) =
        Sum.inr
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u) := by
    unfold Basis26.Source.simultaneousPRoutingEquiv
    rw [Equiv.sumCongr_apply, Sum.map_inr]
    rfl
  have hroute :
      data.source.simultaneousStaticLiveEquiv A
          (data.source.simultaneousOriginalPIndex A (Sum.inr u)) =
        Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u)) := by
    have hresidual :=
      data.source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
        (data.source.sharedA2.simultaneousResidualPIndex A
          data.source.finePartition (Sum.inr u))
    rw [Basis26.Source.simultaneousRoutedResidualIndex,
      Basis26.Source.simultaneousResidualRoutingEquiv_apply_p,
      hpure] at hresidual
    rw [Basis26.Source.simultaneousOriginalPIndex]
    rw [hresidual]
    rcases hsplit : FinePartition.FourthRowRank.fourthGammaSplitEquiv
        A data.hPairDis u with gamma | gammaBar
    · simp [Basis26.routedPrivateSource, Eq29.routedResidualAtomEquiv,
        Eq29.staticPqAyzSwap, semanticPureLeftStaticIndex]
    · simp [Basis26.routedPrivateSource, Eq29.routedResidualAtomEquiv,
        Eq29.staticPqAyzSwap, semanticPureLeftStaticIndex]
  change coordinates
      ((data.source.simultaneousStaticLiveEquiv A).symm
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u)))) = _
  rw [← hroute, Equiv.symm_apply_apply]

theorem fullA2FineMatchedCoordinateEquiv_pureLeft
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
      A data.U →₀ F2)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.source.sharedA2.fullA2FineMatchedCoordinateEquiv
        A hnormal data.hUsup data.source.finePartition x
        (Basis26.PureLeft.matchedA2Index data.source.sharedA2
          data.source.finePartition u) =
      x (FinePartition.FourthRowRank.pureLeftVariableIncl A data.U u) := by
  simp [FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv,
    FinePartition.SevenBlockData.fullA2DisplayedCoordinateEquiv,
    FinePartition.FullA2Coordinates.fullVariableCoreThreeWayEquiv,
    Basis26.PureLeft.matchedA2Index, Basis26.PureLeft.matchedCoreIndex,
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinateEquiv_apply,
    FinePartition.MatchedCoreCoordinates.fineMatchedCoreCoordinates,
    FinePartition.MatchedCoreCoordinates.changeCoreBases,
    Basis26.reassociateCoreThreeWayFinsuppEquiv,
    FinePartition.FourthRowRank.pureLeftVariableIncl]

theorem fullA7CoordinateEquiv_pureLeft
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
      A data.U →₀ F2)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.source.sharedA2.fullA7CoordinateEquiv
        A hnormal data.hUsup data.source.finePartition x
        (Basis26.PureLeft.a7Index data.source.sharedA2
          data.source.finePartition u) =
      x (FinePartition.FourthRowRank.pureLeftVariableIncl A data.U u) := by
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply]
  unfold Basis26.PureLeft.a7Index
  rw [data.source.sharedA2.a7MatchedCoordinateEquiv_apply_rest]
  change data.source.sharedA2.fullA2FineMatchedCoordinateEquiv
      A hnormal data.hUsup data.source.finePartition x
      (Basis26.PureLeft.matchedA2Index data.source.sharedA2
        data.source.finePartition u) = _
  exact fullA2FineMatchedCoordinateEquiv_pureLeft
    data hnormal x u

theorem fullA7SimultaneousCoordinateEquiv_pureLeft
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (x : data.source.sharedA2.fullA7CoefficientIndex
      data.source.finePartition →₀ F2)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.source.sharedA2.fullA7SimultaneousCoordinateEquiv
        data.source.finePartition x
        (Basis26.PureLeft.simultaneousIndex data.source.sharedA2
          data.source.finePartition u) =
      x (Basis26.PureLeft.a7Index data.source.sharedA2
        data.source.finePartition u) := by
  simp [FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv,
    FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv,
    Basis26.refineLeftFinsuppEquiv,
    Basis26.isolateAndRefineRightFinsuppEquiv,
    Basis26.PureLeft.simultaneousIndex, Basis26.PureLeft.a7Index,
    FinePartition.SevenBlockData.separateQDelta0Equiv]

theorem extendFinsuppLinearEquivByTwoKernelBlocks_embDomain
    {oldIndex newIndex firstKernel fourwiseKernel : Type}
    (e : (oldIndex →₀ F2) ≃ₗ[F2] (newIndex →₀ F2))
    (x : oldIndex →₀ F2) :
    extendFinsuppLinearEquivByTwoKernelBlocks
        (firstKernel := firstKernel) (fourwiseKernel := fourwiseKernel) e
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) x) =
      Finsupp.embDomain
        (Function.Embedding.inl.trans Function.Embedding.inl) (e x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j a x hj ha ih =>
      simp only [Finsupp.embDomain_add, map_add]
      rw [ih, Finsupp.embDomain_single]
      change extendFinsuppLinearEquivByTwoKernelBlocks e
          (Finsupp.single (Sum.inl (Sum.inl j)) a) + _ = _
      rw [
        extendFinsuppLinearEquivByTwoKernelBlocks_single_old]

theorem fullBasis26PureLeftStaticReadout_fullVariable
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
      A data.U →₀ F2)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.source.simultaneousStaticLiveCoordinateEquiv A
        (data.source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal data.hUsup data.source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) x))
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u))) =
      FinePartition.FourthRowRank.pureLeftProj A data.U
        (FinePartition.Step1.step1AmbientShear A data.source.finePartition x)
        u := by
  rw [simultaneousStaticLiveCoordinateEquiv_pureLeft]
  rw [FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_embDomain,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_embDomain]
  have horiginal :
      data.source.simultaneousOriginalPIndex A (Sum.inr u) =
        Sum.inl (Sum.inl
          (Basis26.PureLeft.simultaneousIndex data.source.sharedA2
            data.source.finePartition u)) := by
    rfl
  rw [horiginal]
  change
    (Finsupp.embDomain
      (Function.Embedding.inl.trans Function.Embedding.inl)
      (data.source.sharedA2.fullA7SimultaneousCoordinateEquiv
        data.source.finePartition
        (data.source.sharedA2.fullBasis26CoordinateEquiv
          A hnormal data.hUsup data.source.finePartition x)))
      ((Function.Embedding.inl.trans Function.Embedding.inl)
        (Basis26.PureLeft.simultaneousIndex data.source.sharedA2
          data.source.finePartition u)) = _
  rw [Finsupp.embDomain_apply_self,
    fullA7SimultaneousCoordinateEquiv_pureLeft,
    FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    fullA7CoordinateEquiv_pureLeft]
  have hpureA11 := congrArg (fun y => y u)
    (FinePartition.A11.AmbientShear.pureLeftProj_fineA11AmbientShear
      A data.source.finePartition
      (FinePartition.Step1.step1ZAmbientShear A data.U
        (FinePartition.Step1.step1ZSupportedCorrection data.source.sharedA2
          data.source.finePartition)
        (FinePartition.Step1.step1YAmbientShear A data.U
          (FinePartition.Step1.step1YSupportedCorrection data.source.sharedA2
            data.source.finePartition)
          (FinePartition.Step1.step1AmbientShear A data.source.finePartition
            x))))
  have hpureStep1Z := congrArg (fun y => y u)
    (FinePartition.Step1.pureLeftProj_step1ZAmbientShear A data.U
        (FinePartition.Step1.step1ZSupportedCorrection data.source.sharedA2
          data.source.finePartition)
        (FinePartition.Step1.step1YAmbientShear A data.U
          (FinePartition.Step1.step1YSupportedCorrection data.source.sharedA2
            data.source.finePartition)
          (FinePartition.Step1.step1AmbientShear A data.source.finePartition
            x)))
  have hpureStep1 := congrArg (fun y => y u)
    (FinePartition.Step1.pureLeftProj_step1YAmbientShear A data.U
        (FinePartition.Step1.step1YSupportedCorrection data.source.sharedA2
          data.source.finePartition)
        (FinePartition.Step1.step1AmbientShear A data.source.finePartition x))
  have hpure := (hpureA11.trans hpureStep1Z).trans hpureStep1
  simpa [FinePartition.FourthRowRank.pureLeftProj,
    Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply] using hpure

theorem fullBasis26PureLeftStaticReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.source.simultaneousStaticLiveCoordinateEquiv A
        (data.source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal data.hUsup data.source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (FinePartition.A11.AmbientShear.pureLeftAxisMap A data.U x)))
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u))) =
      x u := by
  rw [fullBasis26PureLeftStaticReadout_fullVariable,
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis]
  exact congrArg (fun y => y u)
    (FinePartition.A11.AmbientShear.pureLeftProj_axisMap A data.U x)

theorem finalToSemanticPureLeftCoordinateEquiv_apply_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (index :
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
          A data.source.finePartition))
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.finalToSemanticPureLeftCoordinateEquiv (Pi.single index 1)
        (FinePartition.FourthRowRank.fourthGammaSplitEquiv
          A data.hPairDis u) =
      FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
        A data.source.finePartition index u := by
  have hvector :
      (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
          A data.source.finePartition).symm (Finsupp.single index 1) =
        FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
          A data.source.finePartition index := by
    apply (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv
      A data.source.finePartition).injective
    rw [LinearEquiv.apply_symm_apply,
      FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericCoordinateEquiv_basis]
  simp [Basis26.NormalForm.finalToSemanticPureLeftCoordinateEquiv,
    hvector]

theorem fullBasis26PureLeftStaticRestriction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (index :
      Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
          A data.source.finePartition) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
          A data.source.finePartition)) :
    semanticPureLeftStaticRestriction data
        (fun static =>
          data.source.simultaneousStaticLiveCoordinateEquiv A
            (data.source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
              A hnormal data.hUsup data.source.finePartition
              (Finsupp.embDomain
                (Function.Embedding.inl.trans Function.Embedding.inl)
                (FinePartition.A11.AmbientShear.pureLeftAxisMap A data.U
                  (FinePartition.A11.FinalPureLeftBasis.finalPureLeftNumericBasis
                    A data.source.finePartition index))))
            (Sum.inl static)) =
      data.finalToSemanticPureLeftCoordinateEquiv
        (Pi.single index 1) := by
  funext oldIndex
  let u := (FinePartition.FourthRowRank.fourthGammaSplitEquiv
    A data.hPairDis).symm oldIndex
  have hu : FinePartition.FourthRowRank.fourthGammaSplitEquiv
      A data.hPairDis u = oldIndex := by
    exact (FinePartition.FourthRowRank.fourthGammaSplitEquiv
      A data.hPairDis).apply_symm_apply oldIndex
  rw [← hu]
  unfold semanticPureLeftStaticRestriction
  rw [LinearMap.funLeft_apply,
    fullBasis26PureLeftStaticReadout]
  exact (finalToSemanticPureLeftCoordinateEquiv_apply_split
    data index u).symm

/-- The first quotient-kernel block has zero component in every pre-Step-3 pure-left static
coordinate. -/
theorem firstKernel_pureLeftStaticReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u))) = 0 := by
  let staticKernel : data.source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  have hroute :
      data.source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inr firstKernel)) = Sum.inl staticKernel := by
    rfl
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_single, hroute]
  rcases hsplit : FinePartition.FourthRowRank.fourthGammaSplitEquiv
      A data.hPairDis u with gamma | gammaBar <;>
    simp [semanticPureLeftStaticIndex, staticKernel]

/-- The fourwise quotient-kernel block has zero component in every pre-Step-3 pure-left static
coordinate. -/
theorem fourwiseKernel_pureLeftStaticReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u))) = 0 := by
  let staticKernel : data.source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  have hroute :
      data.source.simultaneousStaticLiveEquiv A
          (Sum.inr fourwiseKernel) = Sum.inl staticKernel := by
    rfl
  unfold Basis26.Source.simultaneousStaticLiveCoordinateEquiv
  rw [Finsupp.domLCongr_single, hroute]
  rcases hsplit : FinePartition.FourthRowRank.fourthGammaSplitEquiv
      A data.hPairDis u with gamma | gammaBar <;>
    simp [semanticPureLeftStaticIndex, staticKernel]

/-- The basis-(26) pre-Step-3 pure-left readout depends only on the full-variable part, where it
is the original pure-left projection. -/
theorem fullBasis26PureLeftStaticReadout_coordinates
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (coordinates :
      (((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
              A data.U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) →₀ F2))
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    data.source.simultaneousStaticLiveCoordinateEquiv A
        (data.source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal data.hUsup data.source.finePartition coordinates)
        (Sum.inl (semanticPureLeftStaticIndex data
          (FinePartition.FourthRowRank.fourthGammaSplitEquiv
            A data.hPairDis u))) =
      FinePartition.FourthRowRank.pureLeftProj A data.U
        (FinePartition.Step1.step1AmbientShear A data.source.finePartition
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
            ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coordinates).1)).1) u := by
  let static := semanticPureLeftStaticIndex data
    (FinePartition.FourthRowRank.fourthGammaSplitEquiv A data.hPairDis u)
  let full := ((Finsupp.sumFinsuppLEquivProdFinsupp F2)
    ((Finsupp.sumFinsuppLEquivProdFinsupp F2 coordinates).1)).1
  change data.source.ambientStaticReadout A hnormal data.hUsup static
      coordinates = FinePartition.FourthRowRank.pureLeftProj A data.U
        (FinePartition.Step1.step1AmbientShear A data.source.finePartition
          full) u
  rw [data.source.ambientStaticReadout_ignoresKernelBlocks
    A hnormal data.hUsup static
    (fun firstKernel a => firstKernel_pureLeftStaticReadout
      data firstKernel a u)
    (fun fourwiseKernel a => fourwiseKernel_pureLeftStaticReadout
      data fourwiseKernel a u)]
  exact fullBasis26PureLeftStaticReadout_fullVariable data hnormal full u

/-- The pre-Step-3 pure-left part of a basis-(26) representation is the contravariant image of
the final pure-left readout `Basis26.finalPureLeftAmbientReadout`. -/
theorem basis26PureLeftStaticRestriction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    semanticPureLeftStaticRestriction data
        (fun static =>
          (data.basis26Basis hnormal).repr x (Sum.inl static)) =
      data.finalToSemanticPureLeftCoordinateEquiv
        (Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
          data.source.finePartition x) := by
  funext oldIndex
  let u := (FinePartition.FourthRowRank.fourthGammaSplitEquiv
    A data.hPairDis).symm oldIndex
  have hu : FinePartition.FourthRowRank.fourthGammaSplitEquiv
      A data.hPairDis u = oldIndex := by
    exact (FinePartition.FourthRowRank.fourthGammaSplitEquiv
      A data.hPairDis).apply_symm_apply oldIndex
  rw [← hu]
  unfold semanticPureLeftStaticRestriction
  rw [LinearMap.funLeft_apply]
  simp_rw [Basis26.NormalForm.basis26Basis,
    data.source.basis26StaticLiveOriginalAmbientBasis_repr
      A hnormal data.hUsup]
  -- The `p`-flip step: the sheared restriction of the raw ambient
  -- coordinates is the restriction of the sheared ambient coordinates
  -- (`NormalForm.lcomapDomain_step1FullAmbientCoefficientEquiv`), which is what
  -- `Basis26.finalPureLeftAmbientReadout` reads.
  rw [fullBasis26PureLeftStaticReadout_coordinates,
    NormalForm.fst_fst_sumFinsupp_eq_lcomapDomain,
    ← NormalForm.lcomapDomain_step1FullAmbientCoefficientEquiv,
    ← NormalForm.step1PAmbientBasis_repr]
  simp [Basis26.NormalForm.finalToSemanticPureLeftCoordinateEquiv,
    Basis26.finalPureLeftAmbientReadout,
    Basis26.physicalPureLeftReadout,
    LinearMap.comp_apply, LinearEquiv.trans_apply,
    FinePartition.FourthRowRank.pureLeftProj,
    Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply,
    u]

theorem tupleLinearMapAction_funLeft_apply_of_injective
    {α β : Type*} {V : Type v}
    [Fintype α] [DecidableEq α] [DecidableEq β]
    [AddCommGroup V] [Module F2 V]
    (e : α → β) (he : Function.Injective e)
    (x : α → V) (a : α) :
    tupleLinearMapAction (LinearMap.funLeft F2 F2 e) x (e a) = x a := by
  classical
  simp only [tupleLinearMapAction, LinearMap.funLeft_apply,
    frequencyCombination, Fintype.linearCombination_apply, Pi.single_apply]
  change (∑ k : α, (if e k = e a then (1 : F2) else 0) • x k) = x a
  rw [Finset.sum_eq_single a]
  · simp
  · intro k _ hka
    have hne : e k ≠ e a := fun h => hka (he h)
    simp [hne]
  · simp

theorem tupleLinearMapAction_funLeft_eq_zero_of_not_range
    {α β : Type*} {V : Type v}
    [Fintype α] [DecidableEq α] [DecidableEq β]
    [AddCommGroup V] [Module F2 V]
    (e : α → β) (x : α → V) (b : β)
    (hb : b ∉ Set.range e) :
    tupleLinearMapAction (LinearMap.funLeft F2 F2 e) x b = 0 := by
  classical
  simp only [tupleLinearMapAction, LinearMap.funLeft_apply,
    frequencyCombination, Fintype.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro a _
  have hne : e a ≠ b := by
    intro hab
    exact hb ⟨a, hab⟩
  rw [Pi.single_eq_of_ne hne, zero_smul]

theorem semanticStaticOfFinalBatches_zero_gamma
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (gamma : Fin (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar 0 0 0
        (semanticPureLeftStaticIndex data (Sum.inl gamma)) =
      (data.semanticPureLeftAssignmentEquivFinal V).symm
        (Sum.elim 0 gammaBar) (Sum.inl gamma) := by
  rfl

theorem semanticStaticOfFinalBatches_zero_gammaBar
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (g : Fin (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar 0 0 0
        (semanticPureLeftStaticIndex data (Sum.inr g)) =
      (data.semanticPureLeftAssignmentEquivFinal V).symm
        (Sum.elim 0 gammaBar) (Sum.inr g) := by
  rfl

theorem semanticStaticOfFinalBatches_zero_eq_semanticBatches
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar 0 0 0 =
      MainTheorem.Eq30.staticAssignmentOfBatches data V
        ((data.semanticOuterGammaBarEquivFinal V).symm (0, gammaBar)).1
        ((data.semanticOuterGammaBarEquivFinal V).symm (0, gammaBar)).2
        0 0 0 := by
  simp [MainTheorem.Eq30.semanticStaticOfFinalBatches,
    MainTheorem.Eq30.staticAssignmentOfBatches,
    MainTheorem.Eq30.finalStaticAssignmentOfBatches,
    Basis26.NormalForm.semanticStaticAssignmentEquivFinal,
    Basis26.NormalForm.semanticStaticBatchEquivFinal]

theorem semanticOuterGammaBarEquivFinal_symm_zero_separate
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    cleanKStaticOuterGammaBarSeparateEquiv
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        data.source.omega1Count data.source.omega2Count
        (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) V
        ((data.semanticOuterGammaBarEquivFinal V).symm (0, gammaBar)) =
      (0, (data.semanticPureLeftPairEquivFinal V).symm (0, gammaBar)) := by
  have hfinal :
      cleanKStaticOuterGammaBarSeparateEquiv
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.omega1Count data.source.omega2Count
          (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition)
          (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
            A data.source.finePartition)
          (NormalForm.BlockCounts.pureRightCount A) V
          (0, gammaBar) = (0, (0, gammaBar)) := by
    rfl
  simp [Basis26.NormalForm.semanticOuterGammaBarEquivFinal, hfinal]

theorem semanticStaticOfFinalBatches_zero_of_not_pureLeft
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (static : data.source.simultaneousStaticIndex A)
    (hstatic : static ∉ Set.range (semanticPureLeftStaticIndex data)) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar 0 0 0
        static = 0 := by
  rw [semanticStaticOfFinalBatches_zero_eq_semanticBatches]
  let oldPair :=
    (data.semanticOuterGammaBarEquivFinal V).symm (0, gammaBar)
  let purePair :=
    (data.semanticPureLeftPairEquivFinal V).symm (0, gammaBar)
  let separate := cleanKStaticOuterGammaBarSeparateEquiv
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (NormalForm.BlockCounts.coreIntersectionCount A)
    data.source.omega1Count data.source.omega2Count
    (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
    (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
    (NormalForm.BlockCounts.pureRightCount A) V
  have hseparate : separate oldPair = (0, purePair) := by
    exact semanticOuterGammaBarEquivFinal_symm_zero_separate
      data gammaBar
  have hold : oldPair = separate.symm (0, purePair) := by
    apply separate.injective
    rw [separate.apply_symm_apply, hseparate]
  change MainTheorem.Eq30.staticAssignmentOfBatches data V
      oldPair.1 oldPair.2 0 0 0 static = 0
  rw [hold]
  unfold MainTheorem.Eq30.staticAssignmentOfBatches
  rcases static with rest | psi
  · rcases rest with rest | w
    · rcases rest with rest | gammaBarIndex
      · rcases rest with rest | gammaIndex
        · rcases rest with rest | omega2
          · rcases rest with rest | omega1
            · rcases rest with rest | delta
              · rcases rest with rest | vIndex
                · rcases rest with gIndex | rowIndex
                  all_goals rfl
                · rfl
              · rcases delta with deltaP | deltaQ <;> rfl
            · rcases omega1 with omegaP | omegaQ <;> rfl
          · rcases omega2 with omegaP | omegaQ <;> rfl
        · exact False.elim (hstatic ⟨Sum.inl gammaIndex, rfl⟩)
      · exact False.elim (hstatic ⟨Sum.inr gammaBarIndex, rfl⟩)
    · rfl
  · rfl

/-- With every final batch except GammaBar zero, the assembled static assignment is the inverse
Step-3 action on `Sum.elim 0 gammaBar`, embedded in the pre-Step-3 pure-left static
coordinates. -/
theorem semanticStaticOfFinalBatches_zero_eq_pureLeftAction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V) :
    MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar 0 0 0 =
      tupleLinearMapAction (semanticPureLeftStaticRestriction data)
        ((data.semanticPureLeftAssignmentEquivFinal V).symm
          (Sum.elim 0 gammaBar)) := by
  funext static
  unfold semanticPureLeftStaticRestriction
  by_cases hstatic : static ∈ Set.range
      (semanticPureLeftStaticIndex data)
  · obtain ⟨pureLeft, rfl⟩ := hstatic
    rcases pureLeft with gamma | gammaBarIndex
    · rw [semanticStaticOfFinalBatches_zero_gamma,
        tupleLinearMapAction_funLeft_apply_of_injective _
          (semanticPureLeftStaticIndex_injective data)]
    · rw [semanticStaticOfFinalBatches_zero_gammaBar,
        tupleLinearMapAction_funLeft_apply_of_injective _
          (semanticPureLeftStaticIndex_injective data)]
  · rw [semanticStaticOfFinalBatches_zero_of_not_pureLeft
        data gammaBar static hstatic,
      tupleLinearMapAction_funLeft_eq_zero_of_not_range _ _ _ hstatic]

/-- Pairing the inverse Step-3 assignment action with a coefficient transported
to final pure-left coordinates is the corresponding final-coordinate pairing. -/
theorem finalPureLeftCovariance
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (coefficient :
      (Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaCount
            A data.source.finePartition) ⊕
        Fin (FinePartition.A11.FinalPureLeftBasis.finalGammaBarCount
            A data.source.finePartition)) → F2) :
    frequencyCombination
        ((data.semanticPureLeftAssignmentEquivFinal V).symm
          (Sum.elim 0 gammaBar))
        (data.finalToSemanticPureLeftCoordinateEquiv coefficient) =
      frequencyCombination (Sum.elim 0 gammaBar) coefficient := by
  change frequencyCombination
      (tupleLinearMapAction
        data.finalToSemanticPureLeftCoordinateEquiv.symm.toLinearMap
        (Sum.elim 0 gammaBar))
      (data.finalToSemanticPureLeftCoordinateEquiv coefficient) = _
  rw [frequencyCombination_tupleLinearMapAction]
  exact congrArg (frequencyCombination (Sum.elim 0 gammaBar))
    (data.finalToSemanticPureLeftCoordinateEquiv.symm_apply_apply coefficient)

/-- The final-GammaBar static pairing factors through the final pure-left readout: pairing the
static assignment carrying only the final GammaBar batch with the basis-(26) static coordinates of
an arbitrary vector `x` depends on `x` only through `Basis26.finalPureLeftAmbientReadout … x`.
As a statement about linear functionals of `x`, it can be combined with `map_selectedCorrection`
to treat the `GammaBar` correction of the construction. -/
theorem finalGammaBarStaticPairing_eq_pureLeftReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (x : Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :
    frequencyCombination
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar 0 0 0)
        (fun static =>
          (data.basis26Basis hnormal).repr x (Sum.inl static)) =
      frequencyCombination (Sum.elim 0 gammaBar)
        (Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
          data.source.finePartition x) := by
  rw [semanticStaticOfFinalBatches_zero_eq_pureLeftAction,
    frequencyCombination_tupleLinearMapAction,
    basis26PureLeftStaticRestriction,
    finalPureLeftCovariance]

theorem m1FirstRowPhysicalQtSourceRow_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    Function.Injective data.m1FirstRowPhysicalQtSourceRow := by
  intro q q' hrow
  apply firstInputQtOffset_injective
  have hval := congrArg Fin.val hrow
  rw [data.m1FirstRowPhysicalQtSourceRow_val,
    data.m1FirstRowPhysicalQtSourceRow_val] at hval
  exact Nat.add_left_cancel hval

/-- The static assignment carrying only the final GammaBar batch has zero readout on every
non-GammaBar selected `Qt` source row. -/
theorem finalGammaBarSourceReadout_nonGamma
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (q : ((((Fin data.HN.carriers.n2 ⊕
        Fin data.HN.carriers.deltaTail) ⊕
      Fin data.HN.carriers.omega1) ⊕
      Fin data.HN.carriers.omega2) ⊕ Fin data.HN.carriers.v)) :
    tupleLinearMapAction
        (data.paperStaticMap (data.paperRows hnormal 0))
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0
          gammaBar 0 0 0)
        (data.m1FirstRowPhysicalQtSourceRow (Sum.inl q)) = 0 := by
  -- The `GammaBar` readout is taken with respect to the ambient basis, not
  -- `data.form18Basis`.
  have hgammaBarReadout : ∀ g : Fin data.HN.carriers.gammaBar,
      Basis26.physicalPureLeftReadout
          (NormalForm.step1PAmbientBasis A data.hnormal data.hUsup
            data.source.finePartition)
          data.source.finePartition
          (data.form18Basis
            (m1QtSourceCoord data.blockSplitEquiv (Sum.inl q)))
          (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq g)) = 0 := by
    intro g
    have hrowNe :
        data.m1FirstRowPhysicalQtSourceRow (Sum.inl q) ≠
          data.m1FirstRowPhysicalQtSourceRow (Sum.inr g) := by
      intro hrow
      exact Sum.inl_ne_inr
        (m1FirstRowPhysicalQtSourceRow_injective data hrow)
    have hread :
        data.m1PhysicalQtSourceMap
            (Pi.single
              (data.m1FirstRowPhysicalQtSourceRow (Sum.inl q)) 1)
            (Sum.inr g) = 0 := by
      rw [data.m1PhysicalQtSourceMap_eq_funLeft,
        LinearMap.funLeft_apply]
      simp [hrowNe]
    simp only [Basis26.NormalForm.m1PhysicalQtSourceMap,
      LinearMap.pi_apply, LinearMap.comp_apply] at hread
    rw [data.coeffMap_zero_single_m1FirstRowPhysicalQtSourceRow] at hread
    exact hread
  unfold tupleLinearMapAction
  have hpaperCoeff :
      (data.paperStaticMap (data.paperRows hnormal 0))
          (Pi.single (data.m1FirstRowPhysicalQtSourceRow (Sum.inl q)) 1) =
        fun static =>
          (data.basis26Basis hnormal).repr
            (data.HN.coeffMap 0
              (Pi.single
                (data.m1FirstRowPhysicalQtSourceRow (Sum.inl q)) 1))
            (Sum.inl static) := by
    funext static
    unfold Basis26.NormalForm.paperStaticMap Basis26.NormalForm.paperRows
      Basis26.NormalForm.paperRow
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply,
      FullRowRankMap.coe_codomainLinEquivAction]
    exact data.paperCoordinateEquiv_apply_split hnormal
      (data.HN.coeffMap 0
        (Pi.single (data.m1FirstRowPhysicalQtSourceRow (Sum.inl q)) 1))
      (Sum.inl static)
  rw [hpaperCoeff]
  rw [data.coeffMap_zero_single_m1FirstRowPhysicalQtSourceRow]
  -- The selected row is `form18Basis (m1QtSourceCoord …)` itself, so no rewrite
  -- through `hb` is needed here.
  change frequencyCombination
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar
        0 0 0)
      (fun static =>
        (data.basis26Basis hnormal).repr
          (data.form18Basis
            (m1QtSourceCoord data.blockSplitEquiv (Sum.inl q)))
          (Sum.inl static)) = 0
  rw [semanticStaticOfFinalBatches_zero_eq_pureLeftAction,
    frequencyCombination_tupleLinearMapAction,
    basis26PureLeftStaticRestriction,
    finalPureLeftCovariance]
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro finalIndex _
  rcases finalIndex with gamma | g
  · simp
  · let raw := Fin.cast data.countsMatch.gammaBar_eq.symm g
    have hread := hgammaBarReadout raw
    have hcoefficient :
        Basis26.finalPureLeftAmbientReadout A hnormal data.hUsup
            data.source.finePartition
            (data.form18Basis
              (m1QtSourceCoord data.blockSplitEquiv (Sum.inl q)))
            (Sum.inr g) = 0 := by
      simpa [Basis26.finalPureLeftAmbientReadout, raw] using hread
    rw [hcoefficient, zero_smul]

/-- Under `hb`, the static assignment carrying only the final GammaBar batch reads the value
`gammaBar (Fin.cast _ g)` on the selected GammaBar `Qt` source row `g`.

Together with `finalGammaBarSourceReadout_nonGamma`, this is the GammaBar input column `(0; I)`
of the block-triangular private readout `R(x, g) = (A x, g + C x)` of
`Grassmann.Pseudorandom.Eq30.Final.M1PrivatePresentation`: zero on the five non-GammaBar output
blocks, identity on the GammaBar output block. The non-GammaBar block `A` is bijective
(`MainTheorem.Eq30.m1FinalNonGammaPrivateReadout_bijective`); the correction `C` is not
constrained. -/
theorem finalGammaBarSourceReadout
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hb : data.form18Basis = data.migratedForm18Basis)
    (gammaBar : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (g : Fin data.HN.carriers.gammaBar) :
    tupleLinearMapAction
        (data.paperStaticMap (data.paperRows hnormal 0))
        (MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0
          gammaBar 0 0 0)
        (data.m1FirstRowPhysicalQtSourceRow (Sum.inr g)) =
      gammaBar (Fin.cast data.countsMatch.gammaBar_eq g) := by
  unfold tupleLinearMapAction
  have hpaperCoeff :
      (data.paperStaticMap (data.paperRows hnormal 0))
          (Pi.single (data.m1FirstRowPhysicalQtSourceRow (Sum.inr g)) 1) =
        fun static =>
          (data.basis26Basis hnormal).repr
            (data.HN.coeffMap 0
              (Pi.single
                (data.m1FirstRowPhysicalQtSourceRow (Sum.inr g)) 1))
            (Sum.inl static) := by
    funext static
    unfold Basis26.NormalForm.paperStaticMap Basis26.NormalForm.paperRows
      Basis26.NormalForm.paperRow
    simp only [LinearMap.comp_apply, LinearMap.funLeft_apply,
      FullRowRankMap.coe_codomainLinEquivAction]
    exact data.paperCoordinateEquiv_apply_split hnormal
      (data.HN.coeffMap 0
        (Pi.single (data.m1FirstRowPhysicalQtSourceRow (Sum.inr g)) 1))
      (Sum.inl static)
  rw [hpaperCoeff]
  rw [data.coeffMap_zero_single_m1FirstRowPhysicalQtSourceRow]
  -- The selected `GammaBar` row is the paper's final pure-left
  -- vector corrected against the eleven non-`GammaBar` selected basis-(26)
  -- vectors (`m1GammaBarInstalledRow`). The correction is invisible to the
  -- final pure-left pairing, as shown below.
  change frequencyCombination
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar
        0 0 0)
      (fun static =>
        (data.basis26Basis hnormal).repr
          (m1GammaBarInstalledRow data.form18Basis data.blockSplitEquiv
            (Basis26.physicalPureLeftVector
              (NormalForm.ambientBasis A data.hnormal data.hPairDis data.hUsup)
              data.source.finePartition
              (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq g))))
          (Sum.inl static)) =
    gammaBar (Fin.cast data.countsMatch.gammaBar_eq g)
  have hcorr :
      frequencyCombination
          (MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar
            0 0 0)
          (fun static =>
            (data.basis26Basis hnormal).repr
              (m1GammaBarInstalledRow data.form18Basis data.blockSplitEquiv
                (Basis26.physicalPureLeftVector
                  (NormalForm.ambientBasis A data.hnormal data.hPairDis
                    data.hUsup)
                  data.source.finePartition
                  (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq g))))
              (Sum.inl static)) =
        frequencyCombination
          (MainTheorem.Eq30.semanticStaticOfFinalBatches data V 0 gammaBar
            0 0 0)
          (fun static =>
            (data.basis26Basis hnormal).repr
              (Basis26.finalPureLeftAmbientVector A hnormal data.hUsup
                data.source.finePartition
                (Sum.inr (Fin.cast data.countsMatch.gammaBar_eq g)))
              (Sum.inl static)) := by
    -- The pairing on both sides factors through
    -- `Basis26.finalPureLeftAmbientReadout`
    -- (`finalGammaBarStaticPairing_eq_pureLeftReadout`), and
    -- `selectedCorrection`'s subtracted terms are basis-(26) atoms, each of
    -- which has zero final pure-left readout, so `map_selectedCorrection`
    -- applies; that is
    -- `Basis26.NormalForm.finalPureLeftAmbientReadout_m1GammaBarInstalledRow`.
    rw [finalGammaBarStaticPairing_eq_pureLeftReadout,
      finalGammaBarStaticPairing_eq_pureLeftReadout]
    refine congrArg (frequencyCombination (Sum.elim 0 gammaBar)) ?_
    rw [hb]
    exact data.finalPureLeftAmbientReadout_m1GammaBarInstalledRow hnormal _
  rw [hcorr]
  simp_rw [Basis26.NormalForm.basis26Basis,
    data.source.basis26StaticLiveOriginalAmbientBasis_repr
      A hnormal data.hUsup]
  simp_rw [Basis26.finalPureLeftAmbientVector,
    Basis26.physicalPureLeftVector, LinearEquiv.apply_symm_apply]
  rw [semanticStaticOfFinalBatches_zero_eq_pureLeftAction,
    frequencyCombination_tupleLinearMapAction,
    fullBasis26PureLeftStaticRestriction]
  exact finalPureLeftGammaBarCovariance data gammaBar
    (Fin.cast data.countsMatch.gammaBar_eq g)

end Grassmann.Pseudorandom
