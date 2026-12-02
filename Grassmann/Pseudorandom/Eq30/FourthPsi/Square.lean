import Grassmann.Pseudorandom.Eq30.Psi.Orthogonality
import Grassmann.Pseudorandom.Eq30.Psi.CoefficientCauchy

/-!
# The fourth-row batch coefficient squared and averaged over `Psi7b`

Here `Psi7b` is the batch of static coordinates `z_{Ψ₇b}` of `A₇b`, the kernel part of the family
`A₇` of basis (19) after §5.5 Step 2; a batch is a group of static coordinates averaged together
in one Cauchy–Schwarz step of equation (30). This file shows that the `Psi7b`-average of the
squared fourth-row batch Fourier coefficient (at a full live target) is the sum, over ordered
pairs of source frequencies with that live target and equal `Psi7b` frequency, of the product of
their source amplitudes at `Psi7b = 0`
(`MainTheorem.Eq30.avg_fourthBatchCoeff_sq_eq_psiGuardedSourcePairs`). The coefficient is kept
whole until the square is expanded. The input is that a fourth-row source amplitude depends on
`Psi7b` only through a static character factor (`fourthSourceAmplitude_psi_factor`). This is part
of the treatment of the fourth row (the matrix `M₄`, in `Term₂`) of equation (30) in
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC
TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- A fourth-row source amplitude at `Psi7b` values `psiValues` is the static batch character of
its static frequency at `psiValues` (all other batches zero) times the amplitude at
`Psi7b = 0`. -/
theorem MainTheorem.Eq30.fourthSourceAmplitude_psi_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ) frequency =
      MainTheorem.Eq30.staticBatchCharacter data B
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 3 frequency)
          (((((0, 0), psiValues), 0), 0)) *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 deltaP deltaQ) frequency := by
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  have hzero :
      (((((0, 0), (0 : MainTheorem.Eq30.StaticPsi data V)), 0), 0) :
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

/-- The `Psi7b`-average of the squared fourth-row batch coefficient at live target `target` is
the sum, over ordered pairs of source frequencies that both have live frequency `target` and
have equal `Psi7b` frequency, of the product of their amplitudes at `Psi7b = 0`. -/
theorem MainTheorem.Eq30.avg_fourthBatchCoeff_sq_eq_psiGuardedSourcePairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (target : data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer
        gammaBarValues deltaP deltaQ 3 target psiValues ^ 2) =
      ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
        MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 deltaP deltaQ) first *
            MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 deltaP deltaQ) second *
          (if MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3 first =
              target then 1 else 0) *
        (if MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3 second =
            target then 1 else 0) *
        if MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency
                data rows 3 first) =
            MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency
                data rows 3 second) then 1 else 0 := by
  classical
  change Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 3
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ) target ^ 2) = _
  have hfiber (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      MainTheorem.Eq30.paperRowSourceFiber data B F rows 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues psiValues deltaP deltaQ) target =
        ∑ frequency : Fin idx.1 → V,
          if MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3
              frequency = target then
            MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency
                  data rows 3 frequency)
                (((((0, 0), psiValues), 0), 0)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) frequency
          else 0 := by
    unfold MainTheorem.Eq30.paperRowSourceFiber deltaFiberValue
    apply Finset.sum_congr rfl
    intro frequency _
    by_cases htarget :
        MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3 frequency =
          target
    · simp only [htarget, ite_true]
      rw [MainTheorem.Eq30.fourthSourceAmplitude_psi_factor]
    · simp [htarget]
  rw [show (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperSplitRowFourierCoeff data B F rows 3
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer gammaBarValues
          psiValues deltaP deltaQ) target ^ 2) =
      fun psiValues =>
        MainTheorem.Eq30.paperRowSourceFiber data B F rows 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues psiValues deltaP deltaQ) target ^ 2 by
    funext psiValues
    rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
      data B hB F rows 3]]
  simp_rw [hfiber]
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  by_cases hfirst :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3 first = target
  · by_cases hsecond :
        MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 3 second = target
    · simp only [hfirst, hsecond, ite_true]
      rw [show (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          (MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency
                  data rows 3 first)
                (((((0, 0), psiValues), 0), 0)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) first) *
            (MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency
                  data rows 3 second)
                (((((0, 0), psiValues), 0), 0)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) second)) =
          fun psiValues =>
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) first *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) second) *
            (MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency
                  data rows 3 first)
                (((((0, 0), psiValues), 0), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency
                  data rows 3 second)
                (((((0, 0), psiValues), 0), 0))) by
        funext psiValues
        ring]
      rw [Probability.avg_mul_left]
      rw [MainTheorem.Eq30.avg_staticBatchCharacter_psi_mul_eq_if_eq
        data B hB
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 3 first)
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data rows 3 second)]
      ring
    · simp [hsecond, Probability.avg]
  · simp [hfirst, Probability.avg]

end Grassmann.Pseudorandom
