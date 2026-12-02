import Grassmann.Pseudorandom.Eq30.FourthStep1.SemanticFrequency
import Grassmann.Pseudorandom.Eq30.Final.BatchCoefficients
import Grassmann.Pseudorandom.Eq30.FourthSource.Collapse

/-!
# The squared fourth-row coefficient after the Step-1 shear

This file is part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006). It defines the Fourier
coefficient of the fourth matrix `M₄` with a fixed `K4` frequency `target`
(`MainTheorem.Eq30.step1PaperFourthBatchFourierCoeff`), as a signed sum over all frequencies on the
full fourth-row coefficient index (`K4` and static coordinates), each multiplied by the character
of its basis-(26) frequency at the given static values.

The square of this coefficient is a sum over ordered pairs of frequencies. Averaging over the
`Psi7b` values and then over the private-`Q` values keeps exactly the pairs with equal `K4`,
`Psi7b` and private-`Q` frequencies (two averaging identities, in the order of the paper). Such
pairs also have equal final `Γ̄` frequencies, so the averaged square does not depend on the final
`Γ̄` values (`avg_qDelta_avg_psi_step1PaperFourthBatchFourierCoeff_sq_finalGammaBar_independent`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

/-- The Fourier coefficient of the fourth-row factor of `F` (with all static values zero) at a
frequency on the full fourth-row coefficient index. -/
noncomputable def MainTheorem.Eq30.step1FourthCompleteCoefficient
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (frequency : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) : ℝ := by
  classical
  exact fourierCoeff B
    (MainTheorem.Eq30.restrictedPaperRowFactor data F
      (data.paperRows hnormal 3) (data.fourthCoefficientSourceMap hnormal) 0)
    frequency

/-- The term of the fourth-row Fourier sum at one frequency: its Fourier coefficient
`step1FourthCompleteCoefficient` times the character of its basis-(26) frequency
`fourthSemanticFrequency` at the static values assembled from the given batches. -/
noncomputable def MainTheorem.Eq30.step1FourthSourceAmplitude
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) : ℝ :=
  MainTheorem.Eq30.step1FourthCompleteCoefficient data hnormal B F frequency *
    hCharacter B
      (fun static => data.fourthSemanticFrequency frequency (Sum.inl static))
      (MainTheorem.Eq30.semanticStaticOfFinalBatches data V outer
        gammaBarValues psiValues deltaP deltaQ)

/-- The fourth-row coefficient with `K4` frequency `target`: the sum of
`step1FourthSourceAmplitude` over all frequencies on the full fourth-row coefficient index whose
`K4` part is `target`. -/
noncomputable def MainTheorem.Eq30.step1PaperFourthBatchFourierCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (target : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) : ℝ := by
  classical
  letI := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  exact ∑ frequency : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V,
    MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ frequency *
      if (fun k => frequency (Sum.inl k)) = target then 1 else 0

/-- `step1FourthSourceAmplitude` is the `Psi7b` batch character of its frequency at `psiValues`
times the same amplitude with `psiValues = 0`. -/
theorem MainTheorem.Eq30.step1FourthSourceAmplitude_psi_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ frequency =
      MainTheorem.Eq30.staticBatchCharacter data B
          (fun static =>
            data.fourthSemanticFrequency frequency (Sum.inl static))
          (((((0, 0), psiValues), 0), 0)) *
        MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
          gammaBarValues 0 deltaP deltaQ frequency := by
  unfold MainTheorem.Eq30.step1FourthSourceAmplitude
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches]
  rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches,
    MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  have hzero :
      (((((0, 0), (0 : MainTheorem.Eq30.FinalStaticPsi data V)), 0), 0) :
        CleanKStaticBatchAssignment V
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.deltaTailCount data.source.omega1Count
          data.source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (NormalForm.BlockCounts.pureRightCount A)
          data.source.a7KernelCount) = 0 := rfl
  rw [hzero, MainTheorem.Eq30.staticBatchCharacter_zero]
  ring

/-- The average over `psiValues` of the squared fourth-row coefficient is the sum over ordered
pairs of frequencies whose `K4` parts both equal `target` and whose `Psi7b` frequencies agree, of
the product of their amplitudes at `psiValues = 0`. -/
theorem MainTheorem.Eq30.avg_psi_step1PaperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (target : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) :
    Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
      MainTheorem.Eq30.step1PaperFourthBatchFourierCoeff data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ target ^ 2) =
      letI := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
      ∑ first : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V,
        ∑ second : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V,
          MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
                gammaBarValues 0 deltaP deltaQ first *
              MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
                gammaBarValues 0 deltaP deltaQ second *
            (if (fun k => first (Sum.inl k)) = target then 1 else 0) *
            (if (fun k => second (Sum.inl k)) = target then 1 else 0) *
            if data.source.fourthPsiFrequency A data.hnormal data.hUsup first =
                data.source.fourthPsiFrequency A data.hnormal data.hUsup second
              then 1 else 0 := by
  classical
  let := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  unfold MainTheorem.Eq30.step1PaperFourthBatchFourierCoeff
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  have hrw (psiValues : MainTheorem.Eq30.FinalStaticPsi data V) :
      (MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
            gammaBarValues psiValues deltaP deltaQ first *
          (if (fun k => first (Sum.inl k)) = target then 1 else 0)) *
        (MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
            gammaBarValues psiValues deltaP deltaQ second *
          (if (fun k => second (Sum.inl k)) = target then 1 else 0)) =
      (MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
              gammaBarValues 0 deltaP deltaQ first *
            MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
              gammaBarValues 0 deltaP deltaQ second *
          (if (fun k => first (Sum.inl k)) = target then 1 else 0) *
          (if (fun k => second (Sum.inl k)) = target then 1 else 0)) *
        (MainTheorem.Eq30.staticBatchCharacter data B
            (fun static =>
              data.fourthSemanticFrequency first (Sum.inl static))
            (((((0, 0), psiValues), 0), 0)) *
          MainTheorem.Eq30.staticBatchCharacter data B
            (fun static =>
              data.fourthSemanticFrequency second (Sum.inl static))
            (((((0, 0), psiValues), 0), 0))) := by
    rw [MainTheorem.Eq30.step1FourthSourceAmplitude_psi_factor data hnormal B F
        outer gammaBarValues psiValues deltaP deltaQ first,
      MainTheorem.Eq30.step1FourthSourceAmplitude_psi_factor data hnormal B F
        outer gammaBarValues psiValues deltaP deltaQ second]
    ring
  have havg := congrArg Probability.avg (funext hrw)
  rw [havg]
  rw [Probability.avg_mul_left]
  rw [MainTheorem.Eq30.avg_staticBatchCharacter_psi_mul_eq_if_eq data B hB]
  rw [MainTheorem.Eq30.staticPsiFrequency_fourthSemantic,
    MainTheorem.Eq30.staticPsiFrequency_fourthSemantic]

/-- `step1FourthSourceAmplitude` is the private-`Q` batch character of its frequency at `deltaQ`
times the same amplitude with `deltaQ = 0`. -/
theorem MainTheorem.Eq30.step1FourthSourceAmplitude_qDelta_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ frequency =
      MainTheorem.Eq30.staticBatchCharacter data B
          (fun static =>
            data.fourthSemanticFrequency frequency (Sum.inl static))
          (((((0, 0), 0), 0), deltaQ)) *
        MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
          gammaBarValues psiValues deltaP 0 frequency := by
  unfold MainTheorem.Eq30.step1FourthSourceAmplitude
  rw [MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches,
    MainTheorem.Eq30.semanticStaticOfFinalBatches_eq_staticAssignmentOfBatches]
  rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches,
    MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  have hzero :
      (((((0, 0), (0 : MainTheorem.Eq30.FinalStaticPsi data V)), 0), 0) :
        CleanKStaticBatchAssignment V
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
          (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
          (NormalForm.BlockCounts.coreIntersectionCount A)
          data.source.deltaTailCount data.source.omega1Count
          data.source.omega2Count
          (FinePartition.FourthRowRank.fourthGamma A data.hPairDis)
          (FinePartition.FourthRowRank.fourthGammaBar A data.hPairDis)
          (NormalForm.BlockCounts.pureRightCount A)
          data.source.a7KernelCount) = 0 := rfl
  rw [hzero, MainTheorem.Eq30.staticBatchCharacter_zero]
  ring

/-- With `deltaP = 0`, averaging the squared fourth-row coefficient over `psiValues` and then over
`deltaQ` gives the sum over ordered pairs of frequencies with `K4` parts equal to `target`, equal
`Psi7b` frequencies and equal private-`Q` frequencies, of the product of their amplitudes at
zero `Psi7b` and `Δ` values. -/
theorem MainTheorem.Eq30.avg_qDelta_avg_psi_step1PaperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (target : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
          MainTheorem.Eq30.step1PaperFourthBatchFourierCoeff data hnormal B F outer
            gammaBarValues psiValues 0 deltaQ target ^ 2)) =
      letI := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
      ∑ first : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V,
        ∑ second : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V,
          MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
                gammaBarValues 0 0 0 first *
              MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
                gammaBarValues 0 0 0 second *
            (if (fun k => first (Sum.inl k)) = target then 1 else 0) *
            (if (fun k => second (Sum.inl k)) = target then 1 else 0) *
            (if data.source.fourthPsiFrequency A data.hnormal data.hUsup first =
                data.source.fourthPsiFrequency A data.hnormal data.hUsup second
              then 1 else 0) *
            if (fun delta => data.source.fourthPrivateDeltaFrequency
                    A data.hnormal data.hUsup first (Sum.inr delta)) =
                fun delta => data.source.fourthPrivateDeltaFrequency
                  A data.hnormal data.hUsup second (Sum.inr delta)
              then 1 else 0 := by
  classical
  let := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  simp_rw [MainTheorem.Eq30.avg_psi_step1PaperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs
    data hnormal B hB F outer gammaBarValues 0 _ target]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  have hrw (deltaQ : MainTheorem.Eq30.FinalStaticDelta data V) :
      MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
              gammaBarValues 0 0 deltaQ first *
            MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
              gammaBarValues 0 0 deltaQ second *
          (if (fun k => first (Sum.inl k)) = target then 1 else 0) *
          (if (fun k => second (Sum.inl k)) = target then 1 else 0) *
          (if data.source.fourthPsiFrequency A data.hnormal data.hUsup first =
              data.source.fourthPsiFrequency A data.hnormal data.hUsup second
            then 1 else 0) =
        (MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
                gammaBarValues 0 0 0 first *
              MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
                gammaBarValues 0 0 0 second *
            (if (fun k => first (Sum.inl k)) = target then 1 else 0) *
            (if (fun k => second (Sum.inl k)) = target then 1 else 0) *
            (if data.source.fourthPsiFrequency A data.hnormal data.hUsup first =
                data.source.fourthPsiFrequency A data.hnormal data.hUsup second
              then 1 else 0)) *
          (MainTheorem.Eq30.staticBatchCharacter data B
              (fun static =>
                data.fourthSemanticFrequency first (Sum.inl static))
              (((((0, 0), 0), 0), deltaQ)) *
            MainTheorem.Eq30.staticBatchCharacter data B
              (fun static =>
                data.fourthSemanticFrequency second (Sum.inl static))
              (((((0, 0), 0), 0), deltaQ))) := by
    rw [MainTheorem.Eq30.step1FourthSourceAmplitude_qDelta_factor data hnormal B F
        outer gammaBarValues 0 0 deltaQ first,
      MainTheorem.Eq30.step1FourthSourceAmplitude_qDelta_factor data hnormal B F
        outer gammaBarValues 0 0 deltaQ second]
    ring
  have havg := congrArg Probability.avg (funext hrw)
  rw [havg]
  rw [Probability.avg_mul_left]
  rw [MainTheorem.Eq30.avg_staticBatchCharacter_qDelta_mul_eq_if_eq data B hB]
  rw [MainTheorem.Eq30.staticQDeltaFrequency_fourthSemantic,
    MainTheorem.Eq30.staticQDeltaFrequency_fourthSemantic]

/-- Two frequencies on the full fourth-row coefficient index with equal `K4` parts, equal `Psi7b`
frequencies and equal private-`Q` frequencies have equal final `Γ̄` frequencies
`step1FinalGammaBarFrequency`. -/
theorem MainTheorem.Eq30.step1FinalGammaBarFrequency_eq_of_complete_k4_psi_qDelta_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (first second : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V)
    (hk4 : (fun k => first (Sum.inl k)) = fun k => second (Sum.inl k))
    (hpsi : data.source.fourthPsiFrequency A data.hnormal data.hUsup first =
      data.source.fourthPsiFrequency A data.hnormal data.hUsup second)
    (hqDelta :
      (fun delta => data.source.fourthPrivateDeltaFrequency
          A data.hnormal data.hUsup first (Sum.inr delta)) =
        fun delta => data.source.fourthPrivateDeltaFrequency
          A data.hnormal data.hUsup second (Sum.inr delta)) :
    data.source.step1FinalGammaBarFrequency A first =
      data.source.step1FinalGammaBarFrequency A second := by
  classical
  have hk4Zero :
      (fun k : Basis26.FourthRow.K4Index data.source.sharedA2
        data.source.finePartition => (first + second) (Sum.inl k)) = 0 := by
    funext k
    change first (Sum.inl k) + second (Sum.inl k) = 0
    rw [congrFun hk4 k]
    exact add_self_eq_zero_of_f2 _
  have hpsiZero :
      data.source.fourthPsiFrequency A data.hnormal data.hUsup
          (first + second) = 0 := by
    unfold Basis26.Source.fourthPsiFrequency
    funext psi
    change
      dualFrequencyAction
          (LinearMap.pi (fun _ : Unit =>
            data.source.fourthSourcePsiReadout
              A data.hnormal data.hUsup psi))
          (first + second) () = 0
    rw [dualFrequencyAction_add]
    change
      data.source.fourthPsiFrequency A data.hnormal data.hUsup first psi +
        data.source.fourthPsiFrequency A data.hnormal data.hUsup second psi = 0
    rw [congrFun hpsi psi]
    exact add_self_eq_zero_of_f2 _
  have hqDeltaZero (tail : data.source.finePartition.deltaTail) :
      data.source.fourthPrivateDeltaFrequency A data.hnormal data.hUsup
          (first + second) (Sum.inr (data.source.deltaTailIndexEquiv tail)) =
        0 := by
    unfold Basis26.Source.fourthPrivateDeltaFrequency
    change
      dualFrequencyAction
          (LinearMap.pi (fun _ : Unit =>
            data.source.fourthSourcePrivateDeltaReadout A data.hnormal
              data.hUsup (Sum.inr (data.source.deltaTailIndexEquiv tail))))
          (first + second) () = 0
    rw [dualFrequencyAction_add]
    change
      data.source.fourthPrivateDeltaFrequency A data.hnormal data.hUsup first
            (Sum.inr (data.source.deltaTailIndexEquiv tail)) +
          data.source.fourthPrivateDeltaFrequency A data.hnormal data.hUsup second
            (Sum.inr (data.source.deltaTailIndexEquiv tail)) = 0
    rw [congrFun hqDelta (data.source.deltaTailIndexEquiv tail)]
    exact add_self_eq_zero_of_f2 _
  have hzero :=
    data.source.step1FinalGammaBarFrequency_eq_zero_of_k4_psi_qDelta_zero
      A hnormal data.hUsup (first + second) hk4Zero hpsiZero hqDeltaZero
  unfold Basis26.Source.step1FinalGammaBarFrequency at hzero ⊢
  change dualFrequencyAction _ (fun input => first input + second input) =
    (fun _ => 0) at hzero
  change dualFrequencyAction _ first = dualFrequencyAction _ second
  exact (dualFrequencyAction_add_eq_zero_iff_eq_of_f2 _ first second).mp hzero

/-- `step1FourthSourceAmplitude` is the character of `step1FinalGammaBarFrequency` at
`gammaBarValues` times the same amplitude with `gammaBarValues = 0`. -/
theorem MainTheorem.Eq30.step1FourthSourceAmplitude_finalGammaBar_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.FinalStaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.FinalStaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.FinalStaticDelta data V)
    (frequency : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ frequency =
      hCharacter B (data.source.step1FinalGammaBarFrequency A frequency)
          gammaBarValues *
        MainTheorem.Eq30.step1FourthSourceAmplitude data hnormal B F outer 0
          psiValues deltaP deltaQ frequency := by
  unfold MainTheorem.Eq30.step1FourthSourceAmplitude
  rw [MainTheorem.Eq30.hCharacter_finalGammaBar_factor]
  rw [MainTheorem.Eq30.finalGammaBarStaticFrequency_fourthSemantic]
  ring

/-- With `deltaP = 0`, the average over `deltaQ` and `psiValues` of the squared fourth-row
coefficient is the same for any two choices of the final `Γ̄` values. -/
theorem MainTheorem.Eq30.avg_qDelta_avg_psi_step1PaperFourthBatchFourierCoeff_sq_finalGammaBar_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.FinalStaticOuter data V)
    (gammaBarValues gammaBarValues' :
      MainTheorem.Eq30.FinalStaticGammaBar data V)
    (target : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
          MainTheorem.Eq30.step1PaperFourthBatchFourierCoeff data hnormal B F outer
            gammaBarValues psiValues 0 deltaQ target ^ 2)) =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.FinalStaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.FinalStaticPsi data V =>
          MainTheorem.Eq30.step1PaperFourthBatchFourierCoeff data hnormal B F outer
            gammaBarValues' psiValues 0 deltaQ target ^ 2)) := by
  classical
  let := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  rw [MainTheorem.Eq30.avg_qDelta_avg_psi_step1PaperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs
    data hnormal B hB F outer gammaBarValues target]
  rw [MainTheorem.Eq30.avg_qDelta_avg_psi_step1PaperFourthBatchFourierCoeff_sq_eq_guardedSourcePairs
    data hnormal B hB F outer gammaBarValues' target]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  by_cases hfirst : (fun k => first (Sum.inl k)) = target
  · by_cases hsecond : (fun k => second (Sum.inl k)) = target
    · by_cases hpsi :
          data.source.fourthPsiFrequency A data.hnormal data.hUsup first =
            data.source.fourthPsiFrequency A data.hnormal data.hUsup second
      · by_cases hq :
            (fun delta => data.source.fourthPrivateDeltaFrequency
                A data.hnormal data.hUsup first (Sum.inr delta)) =
              fun delta => data.source.fourthPrivateDeltaFrequency
                A data.hnormal data.hUsup second (Sum.inr delta)
        · have hgamma :=
            MainTheorem.Eq30.step1FinalGammaBarFrequency_eq_of_complete_k4_psi_qDelta_eq
              data hnormal first second (hfirst.trans hsecond.symm) hpsi hq
          simp only [hfirst, hsecond, hpsi, hq, ite_true, mul_one]
          rw [MainTheorem.Eq30.step1FourthSourceAmplitude_finalGammaBar_factor
            data hnormal B F outer gammaBarValues 0 0 0 first]
          rw [MainTheorem.Eq30.step1FourthSourceAmplitude_finalGammaBar_factor
            data hnormal B F outer gammaBarValues 0 0 0 second]
          rw [MainTheorem.Eq30.step1FourthSourceAmplitude_finalGammaBar_factor
            data hnormal B F outer gammaBarValues' 0 0 0 first]
          rw [MainTheorem.Eq30.step1FourthSourceAmplitude_finalGammaBar_factor
            data hnormal B F outer gammaBarValues' 0 0 0 second]
          rw [hgamma]
          have hsq :
              hCharacter B (data.source.step1FinalGammaBarFrequency A second)
                  gammaBarValues ^ 2 = 1 :=
            hCharacter_sq B _ gammaBarValues
          have hsq' :
              hCharacter B (data.source.step1FinalGammaBarFrequency A second)
                  gammaBarValues' ^ 2 = 1 :=
            hCharacter_sq B _ gammaBarValues'
          rw [MainTheorem.Eq30.mul_mul_mul_of_sq_eq_one hsq,
            MainTheorem.Eq30.mul_mul_mul_of_sq_eq_one hsq']
        · simp only [hq, ite_false, mul_zero]
      · simp only [hpsi, ite_false, mul_zero, zero_mul]
    · simp only [hsecond, ite_false, mul_zero, zero_mul]
  · simp only [hfirst, ite_false, mul_zero, zero_mul]

end Grassmann.Pseudorandom
