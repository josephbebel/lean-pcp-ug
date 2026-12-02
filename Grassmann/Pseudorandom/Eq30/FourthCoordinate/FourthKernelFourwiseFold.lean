import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.FourthCoordinate.FourthKernelBackgroundSplit

/-!
# Folding the free fourwise M4 fiber

After the M4 background graph has split into its free fourwise and fixed
common-`R` components, finite Fourier inversion folds only the free
fourwise frequency.  The result is a genuine partial M4 coefficient and the
single signed R character consumed by the first-three diagonal.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

namespace MainTheorem.Eq30

/-- Right-block form of fixed-static Fourier inversion.  Summing the right
frequency block against its character evaluates that source block and leaves
the Fourier coefficient over the left block. -/
theorem fourierCoeff_restrict_fixedRight_sum
    {L S : Type*} {V : Type*}
    [Fintype L] [DecidableEq L] [Fintype S] [DecidableEq S]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (G : HVertex (L ⊕ S) V → ℝ) (s : HVertex S V)
    (leftFrequency : L → V) :
    fourierCoeff B (fun x : HVertex L V => G (Sum.elim x s))
        leftFrequency =
      ∑ rightFrequency : S → V,
        fourierCoeff B G (Sum.elim leftFrequency rightFrequency) *
          hCharacter B rightFrequency s := by
  classical
  let swapped : HVertex (S ⊕ L) V → ℝ := fun assignment =>
    G (fun coordinate => assignment ((Equiv.sumComm L S) coordinate))
  calc
    fourierCoeff B (fun x : HVertex L V => G (Sum.elim x s))
        leftFrequency =
        fourierCoeff B
          (fun x : HVertex L V => swapped (Sum.elim s x))
          leftFrequency := by
      apply congrArg (fun H => fourierCoeff B H leftFrequency)
      funext x
      unfold swapped
      apply congrArg G
      funext coordinate
      rcases coordinate with left | right <;> rfl
    _ = ∑ rightFrequency : S → V,
          fourierCoeff B swapped
              (Sum.elim rightFrequency leftFrequency) *
            hCharacter B rightFrequency s := by
      exact fourierCoeff_restrict_fixedStatic_sum
        B hB swapped s leftFrequency
    _ = ∑ rightFrequency : S → V,
          fourierCoeff B G
              (Sum.elim leftFrequency rightFrequency) *
            hCharacter B rightFrequency s := by
      apply Finset.sum_congr rfl
      intro rightFrequency _
      apply congrArg (fun c : ℝ => c * hCharacter B rightFrequency s)
      calc
        fourierCoeff B swapped
            (Sum.elim rightFrequency leftFrequency) =
            fourierCoeff B G
              (fun coordinate =>
                Sum.elim rightFrequency leftFrequency
                  ((Equiv.sumComm L S) coordinate)) := by
          exact fourierCoeff_comp_indexEquiv B G (Equiv.sumComm L S)
            (Sum.elim rightFrequency leftFrequency)
        _ = fourierCoeff B G
              (Sum.elim leftFrequency rightFrequency) := by
          apply congrArg (fourierCoeff B G)
          funext coordinate
          rcases coordinate with left | right <;> rfl

/-- The fourth zoom table expressed on W.28's exact quotient-plus-fourwise
source carrier. -/
noncomputable def fourthQuotientFourwiseZoom
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (F : HVertex (Fin l) V → ℝ)
    (assignment : HVertex (fourthQuotientFourwiseIndex data) V) : ℝ :=
  theorem213ZoomLevelTable F idx
    (tupleLinearMapAction
      (fourthQuotientFourwiseSourceEquiv data hnormal).toLinearMap
      assignment)

/-- Exact coefficient covariance for the heterogeneous source equivalence
used by W.28. -/
theorem fourierCoeff_fourthQuotientFourwiseZoom
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (carrier : fourthQuotientFourwiseIndex data → V) :
    fourierCoeff B
        (fourthQuotientFourwiseZoom data hnormal F) carrier =
      fourierCoeff B (theorem213ZoomLevelTable F idx)
        ((fourthQuotientFourwiseFrequencyEquiv data hnormal).symm carrier) := by
  classical
  let coordinates := fourthQuotientFourwiseSourceEquiv data hnormal
  let oldFrequency :=
    (fourthQuotientFourwiseFrequencyEquiv data hnormal).symm carrier
  have hfrequency :
      dualFrequencyAction coordinates.toLinearMap oldFrequency = carrier := by
    change fourthQuotientFourwiseFrequencyEquiv data hnormal
        ((fourthQuotientFourwiseFrequencyEquiv data hnormal).symm carrier) =
      carrier
    exact (fourthQuotientFourwiseFrequencyEquiv data hnormal).apply_symm_apply
      carrier
  unfold fourierCoeff fourthQuotientFourwiseZoom
  calc
    Probability.avg (fun assignment : HVertex (fourthQuotientFourwiseIndex data) V =>
        theorem213ZoomLevelTable F idx
            (tupleLinearMapAction coordinates.toLinearMap assignment) *
          hCharacter B carrier assignment) =
        Probability.avg (fun assignment :
            HVertex (fourthQuotientFourwiseIndex data) V =>
          theorem213ZoomLevelTable F idx
              (tupleLinearMapAction coordinates.toLinearMap assignment) *
            hCharacter B oldFrequency
              (tupleLinearMapAction coordinates.toLinearMap assignment)) := by
      apply Probability.avg_eq_of_const
      intro assignment
      rw [hCharacter_tupleLinearMapAction, hfrequency]
    _ = Probability.avg (fun assignment : HVertex (Fin idx.1) V =>
          theorem213ZoomLevelTable F idx assignment *
            hCharacter B oldFrequency assignment) := by
      exact avg_tupleLinEquivAction coordinates
        (fun assignment : HVertex (Fin idx.1) V =>
          theorem213ZoomLevelTable F idx assignment *
            hCharacter B oldFrequency assignment)

/-- After the cross-map vanishes, the free fourwise M4 fiber folds without
shearing the physical fourwise background. -/
theorem sum_fourwise_fourthCoefficient_mul_kernelCharacter_eq_partial
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (target : Basis26.FourthRow.CoefficientSplitIndex
      data.source.sharedA2 data.source.finePartition → V)
    (g : HVertex
      (Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) V)
    (rRows : HVertex
      (Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) V) :
    (∑ fourwise : Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A)) → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx)
            ((fourthQuotientFourwiseFrequencyEquiv data hnormal).symm
              (Sum.elim target fourwise)) *
          hCharacter B
            (dualFrequencyAction
              (fourthKernelBackgroundCarrierMap data hnormal)
              (Sum.elim target fourwise))
            (Sum.elim g rRows)) =
      hCharacter B
          (dualFrequencyAction
            (fourthKernelFixedRRowsSourceMap data hnormal) target)
          rRows *
        fourierCoeff B
          (fun quotientAssignment : HVertex
              (Basis26.FourthRow.CoefficientSplitIndex
                data.source.sharedA2 data.source.finePartition) V =>
            fourthQuotientFourwiseZoom data hnormal F
              (Sum.elim quotientAssignment g))
          target := by
  classical
  let fixedPhase :=
    hCharacter B
      (dualFrequencyAction
        (fourthKernelFixedRRowsSourceMap data hnormal) target) rRows
  calc
    (∑ fourwise,
        fourierCoeff B (theorem213ZoomLevelTable F idx)
            ((fourthQuotientFourwiseFrequencyEquiv data hnormal).symm
              (Sum.elim target fourwise)) *
          hCharacter B
            (dualFrequencyAction
              (fourthKernelBackgroundCarrierMap data hnormal)
              (Sum.elim target fourwise))
            (Sum.elim g rRows)) =
        ∑ fourwise,
          fourierCoeff B (theorem213ZoomLevelTable F idx)
              ((fourthQuotientFourwiseFrequencyEquiv data hnormal).symm
                (Sum.elim target fourwise)) *
            (fixedPhase * hCharacter B fourwise g) := by
      apply Finset.sum_congr rfl
      intro fourwise _
      apply congrArg
        (fun value =>
          fourierCoeff B (theorem213ZoomLevelTable F idx)
              ((fourthQuotientFourwiseFrequencyEquiv data hnormal).symm
                (Sum.elim target fourwise)) * value)
      exact hCharacter_fourthKernelBackgroundCarrierMap_split
        data hnormal B target fourwise g rRows
    _ = fixedPhase *
        ∑ fourwise,
          fourierCoeff B
              (fourthQuotientFourwiseZoom data hnormal F)
              (Sum.elim target fourwise) *
            hCharacter B fourwise g := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro fourwise _
      rw [fourierCoeff_fourthQuotientFourwiseZoom]
      ring
    _ = fixedPhase *
        fourierCoeff B
          (fun quotientAssignment : HVertex
              (Basis26.FourthRow.CoefficientSplitIndex
                data.source.sharedA2 data.source.finePartition) V =>
            fourthQuotientFourwiseZoom data hnormal F
              (Sum.elim quotientAssignment g))
          target := by
      rw [fourierCoeff_restrict_fixedRight_sum
        B hB (fourthQuotientFourwiseZoom data hnormal F) g target]
    _ = _ := by
      rfl

end MainTheorem.Eq30

end Grassmann.Pseudorandom
