import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.SourceMass.CompleteTargetGrouping
import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoCauchy

/-!
# Fixed-outer target grouping for equation (30)

After the outer H3/H4 coordinates are fixed, the live form-(18) Fourier
diagonal is regrouped by the signed M1/M3 target.  Its companion factor is the
actual translated M4/M2 amplitude used by Lemma 7.3.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The signed M1/M3 live Fourier amplitude at one fixed outer assignment and
one common form-(18) target. -/
noncomputable def NormalForm.Generated.CompleteBasis26.firstThirdLiveAmplitude
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact ∑ first, ∑ third,
    MainTheorem.Eq30.completeOuterRowFourierCoeff
          construction hnormal B F 2 outer third *
      MainTheorem.Eq30.completeOuterRowFourierCoeff
          construction hnormal B F 0 outer first *
        (if first + third = target then 1 else 0)

/-- Indicator that an original M1/M3 source pair transports to a prescribed
completed live target. -/
noncomputable def MainTheorem.Eq30.completeFirstThirdSourceTargetIndicator
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (firstSource thirdSource : Fin idx.1 → V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact if MainTheorem.Eq30.completeRowLiveFrequency
          construction hnormal 0 firstSource +
        MainTheorem.Eq30.completeRowLiveFrequency
          construction hnormal 2 thirdSource = target then 1 else 0

/-- Exact source-frequency expansion of the signed M1/M3 target amplitude.
The fixed outer characters remain inside the two source amplitudes; only the
live equality constraint is transported back to the original row sources. -/
theorem MainTheorem.Eq30.completeFirstThirdLiveAmplitude_eq_sourcePairSum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    construction.firstThirdLiveAmplitude hnormal B F outer target =
      ∑ thirdSource : Fin idx.1 → V, ∑ firstSource : Fin idx.1 → V,
        MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 2 outer thirdSource *
          MainTheorem.Eq30.completeRowSourceAmplitude
              construction hnormal B F 0 outer firstSource *
            MainTheorem.Eq30.completeFirstThirdSourceTargetIndicator
              construction hnormal firstSource thirdSource target := by
  classical
  letI := construction.form18Fintype
  unfold CompleteBasis26.firstThirdLiveAmplitude
    MainTheorem.Eq30.completeFirstThirdSourceTargetIndicator
  simp_rw [MainTheorem.Eq30.completeOuterRowFactor_fourierCoeff_eq_sourceFiber
    construction hnormal B hB F]
  unfold MainTheorem.Eq30.completeRowSourceFiber
  change (∑ firstLive, ∑ thirdLive,
      deltaFiberValue
          (MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 2 outer)
          (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 2)
          thirdLive *
        deltaFiberValue
          (MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 0 outer)
          (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 0)
          firstLive *
        (if firstLive + thirdLive = target then 1 else 0)) = _
  calc
    _ = ∑ firstLive, ∑ thirdSource : Fin idx.1 → V,
        MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 2 outer thirdSource *
          (deltaFiberValue
              (MainTheorem.Eq30.completeRowSourceAmplitude
                construction hnormal B F 0 outer)
              (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 0)
              firstLive *
            (if firstLive +
                MainTheorem.Eq30.completeRowLiveFrequency
                  construction hnormal 2 thirdSource = target then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro firstLive _
      calc
        _ = ∑ thirdLive,
            deltaFiberValue
                (MainTheorem.Eq30.completeRowSourceAmplitude
                  construction hnormal B F 2 outer)
                (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 2)
                thirdLive *
              (deltaFiberValue
                  (MainTheorem.Eq30.completeRowSourceAmplitude
                    construction hnormal B F 0 outer)
                  (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 0)
                  firstLive *
                (if firstLive + thirdLive = target then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro thirdLive _
          ring
        _ = _ := sum_deltaFiberValue_mul
          (MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 2 outer)
          (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 2)
          (fun thirdLive =>
            deltaFiberValue
                (MainTheorem.Eq30.completeRowSourceAmplitude
                  construction hnormal B F 0 outer)
                (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 0)
                firstLive *
              (if firstLive + thirdLive = target then 1 else 0))
    _ = ∑ thirdSource : Fin idx.1 → V, ∑ firstLive,
        MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 2 outer thirdSource *
          (deltaFiberValue
              (MainTheorem.Eq30.completeRowSourceAmplitude
                construction hnormal B F 0 outer)
              (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 0)
              firstLive *
            (if firstLive +
                MainTheorem.Eq30.completeRowLiveFrequency
                  construction hnormal 2 thirdSource = target then 1 else 0)) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro thirdSource _
      rw [← Finset.mul_sum]
      rw [sum_deltaFiberValue_mul]
      rw [Finset.mul_sum]
      simp only [mul_assoc]

/-- The signed target pairing of the M1/M3 and translated M4/M2 amplitudes at
one fixed outer assignment. -/
noncomputable def MainTheorem.Eq30.completeFixedOuterTargetPairing
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.form18Fintype
  exact ∑ target,
    construction.firstThirdLiveAmplitude hnormal B F outer target *
      MainTheorem.Eq30.completeFourthSecondLiveAmplitude
        construction hnormal B F outer target

/-- Exact signed regrouping of the complete fixed-outer Fourier diagonal by
the common M1/M3 live target. -/
theorem MainTheorem.Eq30.completeFixedOuterFourierDiagonal_eq_targetPairing
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    MainTheorem.Eq30.completeFixedOuterFourierDiagonal
        construction hnormal B F outer =
      MainTheorem.Eq30.completeFixedOuterTargetPairing
        construction hnormal B F outer := by
  classical
  letI := construction.form18Fintype
  let coefficient := fun row liveFrequency =>
    MainTheorem.Eq30.completeOuterRowFourierCoeff
      construction hnormal B F row outer liveFrequency
  have hcondition
      (first second third fourth :
        CompleteForm18Index A construction.removedBlock construction.complement → V) :
      (∀ live, first live + second live + third live + fourth live = 0) ↔
        fourth + third + second + first = 0 := by
    constructor
    · intro hzero
      funext live
      simp only [Pi.add_apply, Pi.zero_apply]
      calc
        fourth live + third live + second live + first live =
            first live + second live + third live + fourth live := by abel
        _ = 0 := hzero live
    · intro hzero live
      have hlive := congrFun hzero live
      simp only [Pi.add_apply, Pi.zero_apply] at hlive
      calc
        first live + second live + third live + fourth live =
            fourth live + third live + second live + first live := by abel
        _ = 0 := hlive
  unfold MainTheorem.Eq30.completeFixedOuterFourierDiagonal
    MainTheorem.Eq30.completeFixedOuterTargetPairing
  simp_rw [hcondition]
  calc
    _ = ∑ fourth, ∑ first, ∑ second, ∑ third,
        coefficient 3 fourth * coefficient 2 third *
            coefficient 1 second * coefficient 0 first *
          (if fourth + third + second + first = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro fourth _
      calc
        (∑ third, ∑ second, ∑ first,
            coefficient 0 first * coefficient 1 second *
                coefficient 2 third * coefficient 3 fourth *
              (if fourth + third + second + first = 0 then 1 else 0)) =
            ∑ second, ∑ third, ∑ first,
              coefficient 0 first * coefficient 1 second *
                  coefficient 2 third * coefficient 3 fourth *
                (if fourth + third + second + first = 0 then 1 else 0) :=
          Finset.sum_comm
        _ = ∑ second, ∑ first, ∑ third,
              coefficient 0 first * coefficient 1 second *
                  coefficient 2 third * coefficient 3 fourth *
                (if fourth + third + second + first = 0 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro second _
          rw [Finset.sum_comm]
        _ = ∑ first, ∑ second, ∑ third,
              coefficient 0 first * coefficient 1 second *
                  coefficient 2 third * coefficient 3 fourth *
                (if fourth + third + second + first = 0 then 1 else 0) :=
          Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro first _
          apply Finset.sum_congr rfl
          intro second _
          apply Finset.sum_congr rfl
          intro third _
          ring
    _ = ∑ target,
        (∑ first, ∑ third,
          coefficient 2 third * coefficient 0 first *
            (if first + third = target then 1 else 0)) *
        (∑ fourth, ∑ second,
          coefficient 3 fourth * coefficient 1 second *
            (if fourth = second + target then 1 else 0)) := by
      exact fourFrequencyDiagonal_eq_targetInnerProduct
        (coefficient 3) (coefficient 0) (coefficient 1) (coefficient 2)
        id id id id
    _ = _ := by
      unfold CompleteBasis26.firstThirdLiveAmplitude
        MainTheorem.Eq30.completeFourthSecondLiveAmplitude
      apply Finset.sum_congr rfl
      intro target _
      apply congrArg (fun value : ℝ =>
        (∑ first, ∑ third,
          coefficient 2 third * coefficient 0 first *
            (if first + third = target then 1 else 0)) * value)
      exact sum_pair_mul_indicator_eq_convolution
        (coefficient 3) (coefficient 1) target

/-- The complete equation-(30) correlation is the outer average of its signed
fixed-outer M1/M3--M4/M2 target pairing. -/
theorem MainTheorem.Eq30.completeCorrelation_eq_targetPairingAverage
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    MainTheorem.Eq30.completeCorrelation construction F =
      Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        MainTheorem.Eq30.completeFixedOuterTargetPairing
          construction hnormal B F outer) := by
  rw [MainTheorem.Eq30.completeCorrelation_eq_outerLiveAverage
    construction hnormal F hBasis]
  unfold MainTheorem.Eq30.completeOuterLiveCorrelation
  apply congrArg Probability.avg
  funext outer
  rw [MainTheorem.Eq30.completeFixedOuterCorrelation_eq_fourierDiagonal
    construction hnormal B hB F outer]
  exact MainTheorem.Eq30.completeFixedOuterFourierDiagonal_eq_targetPairing
    construction hnormal B F outer

/-- Triangle inequality at the complete equation-(30) target-pairing
boundary.  Subsequent Cauchy--Schwarz steps remain inside each fixed outer
slice and retain the shared K2 frequency. -/
theorem MainTheorem.Eq30.completeCorrelation_abs_le_targetPairingAverage
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    |MainTheorem.Eq30.completeCorrelation construction F| ≤
      Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        |MainTheorem.Eq30.completeFixedOuterTargetPairing
          construction hnormal B F outer|) := by
  rw [MainTheorem.Eq30.completeCorrelation_eq_targetPairingAverage
    construction hnormal B hB F hBasis]
  exact Probability.abs_avg_le_avg_abs _

end

end Grassmann.Pseudorandom
