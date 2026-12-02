import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoFiber
import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoReindex

/-!
# Lemma 7.3 fixed-outer M4/M2 Cauchy--Schwarz

The M2 live Fourier coefficient is expanded into signed original-source
amplitudes before Cauchy--Schwarz.  Each translated M4 square is then the
completed Section 5 role mass proved in `CompleteTermTwoFiber`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open NormalForm.Generated
open scoped BigOperators

universe v

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The signed contribution of one original source frequency to a completed
row's fixed-outer partial Fourier coefficient. -/
noncomputable def MainTheorem.Eq30.completeRowSourceAmplitude
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) (row : Fin 4)
    (outer : HVertex construction.OuterIndex V)
    (frequency : Fin idx.1 → V) : ℝ := by
  classical
  let split := construction.ambientIndexEquiv.symm.trans construction.outerLiveEquiv
  exact fourierCoeff B (theorem213ZoomLevelTable F idx) frequency *
    hCharacter B
      (fun outerCoordinate =>
        dualFrequencyAction
          (MainTheorem.Boundary.commonAmbientCoeffMap
            (construction.physicalEquation26Rows hnormal) row)
          frequency (split.symm (Sum.inl outerCoordinate))) outer

/-- The fixed-outer M4/M2 amplitude at one translated form-(18) target. -/
noncomputable def MainTheorem.Eq30.completeFourthSecondLiveAmplitude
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
  exact ∑ secondFrequency,
    MainTheorem.Eq30.completeOuterRowFourierCoeff
        construction hnormal B F 1 outer secondFrequency *
      MainTheorem.Eq30.completeOuterRowFourierCoeff
        construction hnormal B F 3 outer (secondFrequency + target)

/-- The fixed-outer M4/M2 amplitude in the genuine shared/residual K2
coordinates.  The translated M4 coefficient remains the weight, so the shared
frequency is available for the Lemma 7.3 Cauchy--Schwarz step. -/
theorem MainTheorem.Eq30.completeFourthSecondLiveAmplitude_eq_termTwoSum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    MainTheorem.Eq30.completeFourthSecondLiveAmplitude
        construction hnormal B F outer target =
      MainTheorem.Eq30.completeOuterTermTwoWeightedFourierSum
        construction hnormal B F outer
          (fun secondFrequency =>
            MainTheorem.Eq30.completeOuterRowFourierCoeff
              construction hnormal B F 3 outer (secondFrequency + target)) := by
  let weight := fun secondFrequency =>
    MainTheorem.Eq30.completeOuterRowFourierCoeff
      construction hnormal B F 3 outer (secondFrequency + target)
  rw [← MainTheorem.Eq30.completeOuterSecondFourierSum_reindex
    construction hnormal B hB F outer weight]
  unfold MainTheorem.Eq30.completeFourthSecondLiveAmplitude
    MainTheorem.Eq30.completeOuterSecondWeightedFourierSum
  rfl

/-- Finite Fubini expands the M2 live coefficient while retaining the signed
outer character and the translated M4 coefficient. -/
theorem MainTheorem.Eq30.completeFourthSecondLiveAmplitude_eq_sourceSum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    MainTheorem.Eq30.completeFourthSecondLiveAmplitude
        construction hnormal B F outer target =
      ∑ secondFrequency : Fin idx.1 → V,
        MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 1 outer secondFrequency *
          MainTheorem.Eq30.completeOuterRowFourierCoeff
            construction hnormal B F 3 outer
              (MainTheorem.Eq30.completeRowLiveFrequency
                construction hnormal 1 secondFrequency + target) := by
  classical
  letI := construction.form18Fintype
  unfold MainTheorem.Eq30.completeFourthSecondLiveAmplitude
  simp_rw [MainTheorem.Eq30.completeOuterRowFactor_fourierCoeff_eq_sourceFiber
    construction hnormal B hB F 1 outer]
  unfold MainTheorem.Eq30.completeRowSourceFiber
  change (∑ liveFrequency,
      deltaFiberValue
          (MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 1 outer)
          (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 1)
          liveFrequency *
        MainTheorem.Eq30.completeOuterRowFourierCoeff
          construction hnormal B F 3 outer (liveFrequency + target)) = _
  exact sum_deltaFiberValue_mul
    (MainTheorem.Eq30.completeRowSourceAmplitude construction hnormal B F 1 outer)
    (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 1)
    (fun liveFrequency => MainTheorem.Eq30.completeOuterRowFourierCoeff
      construction hnormal B F 3 outer (liveFrequency + target))

/-- Source-level fixed-outer M4/M2 Cauchy--Schwarz.  The M4 square factor is
partitioned by the paper's retained shared role; the final Lemma 7.3 argument
must apply Cauchy--Schwarz after matching that role with the M1/M3 target. -/
theorem MainTheorem.Eq30.completeFourthSecondLiveAmplitude_sq_le
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    [DecidableEq construction.fourth.FinalSection5Index]
    [DecidableEq construction.fourth.ClearedStaticIndex]
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    MainTheorem.Eq30.completeFourthSecondLiveAmplitude
          construction hnormal B F outer target ^ 2 ≤
      (∑ secondFrequency : Fin idx.1 → V,
          MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 1 outer secondFrequency ^ 2) *
        ∑ secondFrequency : Fin idx.1 → V,
          ∑ shared : Eq29.ClearedFrequency.TermTwoShared V construction.fourth.n1
              construction.fourth.n3 construction.fourth.n5
              (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap)),
            construction.termTwoFourthFiberMass
              hnormal B F outer shared
                (MainTheorem.Eq30.completeRowLiveFrequency
                  construction hnormal 1 secondFrequency) target := by
  rw [MainTheorem.Eq30.completeFourthSecondLiveAmplitude_eq_sourceSum
    construction hnormal B hB F outer target]
  calc
    (∑ secondFrequency : Fin idx.1 → V,
        MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 1 outer secondFrequency *
          MainTheorem.Eq30.completeOuterRowFourierCoeff
            construction hnormal B F 3 outer
              (MainTheorem.Eq30.completeRowLiveFrequency
                construction hnormal 1 secondFrequency + target)) ^ 2 ≤
        (∑ secondFrequency : Fin idx.1 → V,
          MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 1 outer secondFrequency ^ 2) *
        ∑ secondFrequency : Fin idx.1 → V,
          MainTheorem.Eq30.completeOuterRowFourierCoeff
            construction hnormal B F 3 outer
              (MainTheorem.Eq30.completeRowLiveFrequency
                construction hnormal 1 secondFrequency + target) ^ 2 := by
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ = _ := by
      apply congrArg (fun value : ℝ =>
        (∑ secondFrequency : Fin idx.1 → V,
          MainTheorem.Eq30.completeRowSourceAmplitude
            construction hnormal B F 1 outer secondFrequency ^ 2) * value)
      apply Finset.sum_congr rfl
      intro secondFrequency _
      rw [construction.termTwoFourthFiberMass_eq hnormal B hB F outer]

end

end Grassmann.Pseudorandom
