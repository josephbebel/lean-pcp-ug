import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Lemma72.Kernel.BatchPair
import Grassmann.Pseudorandom.Lemma72.Frequency.ConstraintFubini
import Grassmann.Pseudorandom.Lemma72.Disintegration.SourceFiberFubini
import Grassmann.Pseudorandom.Eq30.FirstThird.ShearMass
import Grassmann.Pseudorandom.Eq30.FirstThird.ConditionedSquares

/-!
# Lemma 7.2 Fourier expansion at fixed physical targets

Partial Fourier expansion and static-batch orthogonality turn the averaged
M1/M3 square weight at fixed physical targets into its exact four-source
coefficient kernel.  This step precedes any reindexing of the physical
four-source constraint.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The four-source coefficient kernel at fixed physical M1/M3 targets. -/
noncomputable def MainTheorem.Eq30.firstThirdSourceKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (firstTarget thirdTarget :
      data.source.simultaneousLiveIndex → V) : ℝ := by
  classical
  exact ∑ source1 : Fin idx.1 → V, ∑ source2 : Fin idx.1 → V,
    ∑ source3 : Fin idx.1 → V, ∑ source4 : Fin idx.1 → V,
      (fourierCoeff B (theorem213ZoomLevelTable F idx) source1 *
          if MainTheorem.Eq30.paperRowSourceLiveFrequency data
                (data.paperRows hnormal) 0 source1 =
              firstTarget
            then 1 else 0) *
        ((fourierCoeff B (theorem213ZoomLevelTable F idx) source2 *
            if MainTheorem.Eq30.paperRowSourceLiveFrequency data
                  (data.paperRows hnormal) 0 source2 =
                firstTarget
              then 1 else 0) *
          ((fourierCoeff B (theorem213ZoomLevelTable F idx) source3 *
              if MainTheorem.Eq30.paperRowSourceLiveFrequency data
                    (data.paperRows hnormal) 2 source3 =
                  thirdTarget
                then 1 else 0) *
            ((fourierCoeff B (theorem213ZoomLevelTable F idx) source4 *
                if MainTheorem.Eq30.paperRowSourceLiveFrequency data
                      (data.paperRows hnormal) 2 source4 =
                    thirdTarget
                  then 1 else 0) *
              Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
                Probability.avg (fun firstGamma :
                    MainTheorem.Eq30.StaticGammaBar data V =>
                  Probability.avg (fun firstDelta :
                      MainTheorem.Eq30.StaticDelta data V =>
                    hCharacter B
                        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                          (data.paperRows hnormal) 0 source1)
                        (MainTheorem.Eq30.staticAssignmentOfBatches data V
                          outer firstGamma 0 firstDelta 0) *
                      hCharacter B
                        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                          (data.paperRows hnormal) 0 source2)
                        (MainTheorem.Eq30.staticAssignmentOfBatches data V
                          outer firstGamma 0 firstDelta 0))) *
                  Probability.avg (fun thirdGamma :
                      MainTheorem.Eq30.StaticGammaBar data V =>
                    Probability.avg (fun thirdDelta :
                        MainTheorem.Eq30.StaticDelta data V =>
                      hCharacter B
                          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                            (data.paperRows hnormal) 2 source3)
                          (MainTheorem.Eq30.staticAssignmentOfBatches data V
                            outer thirdGamma 0 0 thirdDelta) *
                        hCharacter B
                          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                            (data.paperRows hnormal) 2 source4)
                          (MainTheorem.Eq30.staticAssignmentOfBatches data V
                            outer thirdGamma 0 0 thirdDelta)))))))

/-- Averaging the M1/M3 square weight at one physical source tuple gives the
four-source coefficient kernel at its clean first and third live targets. -/
theorem MainTheorem.Eq30.avg_firstThirdConstraintWeight_eq_fixedSourceKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (target : MainTheorem.Eq30.SourceTuple data V) :
    Probability.avg (fun outer : MainTheorem.Eq30.StaticOuter data V =>
      Probability.avg (fun firstGamma : MainTheorem.Eq30.StaticGammaBar data V =>
        Probability.avg (fun thirdGamma : MainTheorem.Eq30.StaticGammaBar data V =>
          MainTheorem.Eq30.firstThirdConstraintWeight
            data hnormal B F outer firstGamma thirdGamma target))) =
      MainTheorem.Eq30.firstThirdSourceKernel
        data hnormal B F
          (dualFrequencyAction (Basis26.FirstRow.k1Map data) target.1.1)
          (dualFrequencyAction
            (Basis26.ThirdRow.k3Map data) target.1.2.2.1) := by
  classical
  simp_rw [MainTheorem.Eq30.firstThirdConstraintWeight_eq_fourierCoeffSquares
    data hnormal B hB F]
  simp_rw [MainTheorem.Eq30.paperSplitRowFourierCoeff_eq_form18FiberSum
    data hnormal B hB F]
  simp_rw [sum_sq_eq_two_sums]
  simp_rw [avg_avg_mul_separable]
  simp_rw [avg_gamma_inside_two_sums]
  simp_rw [MainTheorem.Eq30.avg_staticAssignment_pair_gammaBar
    data B hB]
  simp_rw [avg_inside_two_sums]
  simp_rw [MainTheorem.Eq30.avg_withoutGamma_pDelta_pair data B hB]
  simp_rw [MainTheorem.Eq30.avg_withoutGamma_qDelta_pair data B hB]
  simp_rw [MainTheorem.Eq30.form18Coefficient_eq_semanticStaticFiber
    data hnormal B hB F]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  simp_rw [Probability.avg_sum_comm]
  simp_rw [MainTheorem.Eq30.weightedGuardedStaticKernel_eq_jointBatchAverage
    data B hB]
  simp_rw [mul_assoc]
  simp_rw [sum_four_deltaFiberValue_mul
    (S1 := Fin idx.1 → V) (S2 := Fin idx.1 → V)
    (S3 := Fin idx.1 → V) (S4 := Fin idx.1 → V)]
  unfold MainTheorem.Eq30.firstThirdSourceKernel
  rfl

end Grassmann.Pseudorandom
