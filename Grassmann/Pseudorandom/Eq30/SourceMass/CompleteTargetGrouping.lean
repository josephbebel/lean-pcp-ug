import Grassmann.Pseudorandom.Eq30.SourceMass.CompleteSourceDiagonal
import Grassmann.Pseudorandom.Section7.FrequencyGrouping
import Grassmann.Pseudorandom.AppendixA.Inequalities

/-!
# Signed target grouping for Lemma 7.3

The completed four-frequency diagonal is regrouped by the common ambient
target contributed by M1 and M3.  The signs are preserved until the resulting
M1/M3 and M4/M2 amplitudes have been formed.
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

/-- The signed M1/M3 Fourier amplitude at a fixed common-ambient target. -/
noncomputable def NormalForm.Generated.CompleteBasis26.firstThirdTargetAmplitude
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (target : Fin (FullRowRankMap.fourRowSpaceDim A) → V) : ℝ := by
  classical
  let rows := construction.physicalEquation26Rows hnormal
  let coefficient := fourierCoeff B (theorem213ZoomLevelTable F idx)
  exact ∑ first, ∑ third,
    coefficient third * coefficient first *
      (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap rows 0) first +
            dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap rows 2) third = target
        then 1 else 0)

/-- The signed M4/M2 Fourier amplitude translated by a fixed common-ambient
target. -/
noncomputable def NormalForm.Generated.CompleteBasis26.fourthSecondTargetAmplitude
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (target : Fin (FullRowRankMap.fourRowSpaceDim A) → V) : ℝ := by
  classical
  let rows := construction.physicalEquation26Rows hnormal
  let coefficient := fourierCoeff B (theorem213ZoomLevelTable F idx)
  exact ∑ fourth, ∑ second,
    coefficient fourth * coefficient second *
      (if dualFrequencyAction
              (MainTheorem.Boundary.commonAmbientCoeffMap rows 3) fourth =
            dualFrequencyAction
                (MainTheorem.Boundary.commonAmbientCoeffMap rows 1) second + target
        then 1 else 0)

/-- The completed source diagonal is the signed inner product of the M1/M3
and translated M4/M2 target amplitudes. -/
theorem MainTheorem.Eq30.completeSourceDiagonal_eq_targetInnerProduct
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.completeSourceDiagonal construction hnormal B F =
      ∑ target,
        construction.firstThirdTargetAmplitude hnormal B F target *
          construction.fourthSecondTargetAmplitude hnormal B F target := by
  classical
  unfold MainTheorem.Eq30.completeSourceDiagonal
    CompleteBasis26.firstThirdTargetAmplitude
    CompleteBasis26.fourthSecondTargetAmplitude
  exact fourFrequencyDiagonal_eq_targetInnerProduct
    (fun frequency => fourierCoeff B (theorem213ZoomLevelTable F idx) frequency)
    (fun frequency => fourierCoeff B (theorem213ZoomLevelTable F idx) frequency)
    (fun frequency => fourierCoeff B (theorem213ZoomLevelTable F idx) frequency)
    (fun frequency => fourierCoeff B (theorem213ZoomLevelTable F idx) frequency)
    (dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap
        (construction.physicalEquation26Rows hnormal) 3))
    (dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap
        (construction.physicalEquation26Rows hnormal) 0))
    (dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap
        (construction.physicalEquation26Rows hnormal) 1))
    (dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap
        (construction.physicalEquation26Rows hnormal) 2))

/-- Aggregate Cauchy--Schwarz for the completed Lemma 7.3 diagonal, applied
only after both signed target amplitudes have been formed. -/
theorem MainTheorem.Eq30.completeSourceDiagonal_abs_le_targetSquares
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    |MainTheorem.Eq30.completeSourceDiagonal construction hnormal B F| ≤
      √(∑ target, construction.firstThirdTargetAmplitude hnormal B F target ^ 2) *
      √(∑ target,
        construction.fourthSecondTargetAmplitude hnormal B F target ^ 2) := by
  rw [MainTheorem.Eq30.completeSourceDiagonal_eq_targetInnerProduct]
  exact two_factor_sum_mul_abs_le_sqrt_sums
    (construction.firstThirdTargetAmplitude hnormal B F)
    (construction.fourthSecondTargetAmplitude hnormal B F)

end

end Grassmann.Pseudorandom
