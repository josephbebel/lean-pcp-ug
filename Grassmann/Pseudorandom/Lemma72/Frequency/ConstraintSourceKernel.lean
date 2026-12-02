import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Lemma72.Kernel.BatchPair
import Grassmann.Pseudorandom.Lemma72.Frequency.ConstraintFubini
import Grassmann.Pseudorandom.Lemma72.Disintegration.SourceFiberFubini
import Grassmann.Pseudorandom.Eq30.FirstThird.ShearMass
import Grassmann.Pseudorandom.Eq30.FirstThird.ConditionedSquares

/-!
# Lemma 7.2 physical constraint source kernel

Fourier expansion and static-batch orthogonality turn the averaged M1/M3
constraint weight at one physical target into a four-source character kernel.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open scoped BigOperators

universe v

/-- The four-source semantic character kernel at one physical M1/M3 target. -/
noncomputable def MainTheorem.Eq30.firstThirdSemanticSourceKernel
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

/-- Partial Fourier expansion, finite Fubini, and character orthogonality
identify the averaged physical constraint weight with its four-source
semantic kernel. -/
theorem MainTheorem.Eq30.avg_firstThirdConstraintWeight_eq_sourceKernel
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
      MainTheorem.Eq30.firstThirdSemanticSourceKernel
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
  unfold MainTheorem.Eq30.firstThirdSemanticSourceKernel
  rfl

/-- The first translated physical source target is the live frequency used by
the conditioned M1 coefficient. -/
theorem MainTheorem.Eq30.translatedSource_firstLiveFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    dualFrequencyAction (Basis26.FirstRow.k1Map data)
        (MainTheorem.Eq30.translatedSource data hnormal static
          ((Eq29.PaperFrequency.productEquivTermOneRoles V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count).symm roles)).1.1 =
      MainTheorem.Eq30.firstTranslatedLiveFrequency
        data hnormal static roles := by
  unfold MainTheorem.Eq30.firstTranslatedLiveFrequency
    MainTheorem.Eq30.firstThirdSourceFrequencies
  rw [MainTheorem.Eq30.translatedSource_first]
  rfl

/-- The third translated physical source target is the live frequency used by
the conditioned M3 coefficient. -/
theorem MainTheorem.Eq30.translatedSource_thirdLiveFrequency
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [DecidableEq (Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition)]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (static : Basis26.FourthRow.StaticIndex
      data.source.sharedA2 data.source.finePartition → V)
    (roles : MainTheorem.Eq30.TermOneRoles data V) :
    dualFrequencyAction (Basis26.ThirdRow.k3Map data)
        (MainTheorem.Eq30.translatedSource data hnormal static
          ((Eq29.PaperFrequency.productEquivTermOneRoles V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count).symm roles)).1.2.2.1 =
      MainTheorem.Eq30.thirdTranslatedLiveFrequency
        data hnormal static roles := by
  unfold MainTheorem.Eq30.thirdTranslatedLiveFrequency
    MainTheorem.Eq30.firstThirdSourceFrequencies
  rw [MainTheorem.Eq30.translatedSource_third]
  rfl

/-- The equation-(29) constraint reindex and partial Fourier expansion turn
the physical M1/M3 mass into the sum of four-source semantic kernels at the
translated first and third live frequencies. -/
noncomputable def MainTheorem.Eq30.translatedFirstThirdKernelMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) : ℝ := by
  classical
  exact ∑ fourthStatic : Basis26.FourthRow.StaticIndex
        data.source.sharedA2 data.source.finePartition → V,
      ∑ roles : MainTheorem.Eq30.TermOneRoles data V,
        MainTheorem.Eq30.firstThirdSemanticSourceKernel
          data hnormal B F
            (MainTheorem.Eq30.firstTranslatedLiveFrequency
              data hnormal fourthStatic roles)
            (MainTheorem.Eq30.thirdTranslatedLiveFrequency
              data hnormal fourthStatic roles)

/-- Partial Fourier expansion and the physical equation-(29) constraint
reindex identify Term1 with its translated four-source kernel mass. -/
theorem MainTheorem.Eq30.firstThirdConstraintMass_eq_translatedKernel
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Eq30.firstThirdConstraintMass data hnormal B F =
      MainTheorem.Eq30.translatedFirstThirdKernelMass
        data hnormal B F := by
  classical
  unfold MainTheorem.Eq30.firstThirdConstraintMass
  rw [MainTheorem.Eq30.avg_physicalConstraintSum_comm data hnormal]
  rw [data.source.physicalFourSourceConstraint_reindex
    A hnormal data.hUsup B hB]
  rw [MainTheorem.Eq30.paperConstraintSum_eq_termOneRoles data hnormal]
  unfold MainTheorem.Eq30.termOneRoleConstraintSum
    MainTheorem.Eq30.translatedFirstThirdKernelMass
  apply Finset.sum_congr rfl
  intro fourthStatic _
  apply Finset.sum_congr rfl
  intro roles _
  let paper :=
    (Eq29.PaperFrequency.productEquivTermOneRoles V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count).symm roles
  let source :=
    MainTheorem.Eq30.translatedSource data hnormal fourthStatic paper
  change Probability.avg (fun outer =>
      Probability.avg (fun firstGamma =>
        Probability.avg (fun thirdGamma =>
          MainTheorem.Eq30.firstThirdConstraintWeight
            data hnormal B F outer firstGamma thirdGamma source))) = _
  rw [MainTheorem.Eq30.avg_firstThirdConstraintWeight_eq_sourceKernel
    data hnormal B hB F]
  dsimp only [source, paper]
  rw [MainTheorem.Eq30.translatedSource_firstLiveFrequency
    data hnormal fourthStatic roles]
  rw [MainTheorem.Eq30.translatedSource_thirdLiveFrequency
    data hnormal fourthStatic roles]

end Grassmann.Pseudorandom
