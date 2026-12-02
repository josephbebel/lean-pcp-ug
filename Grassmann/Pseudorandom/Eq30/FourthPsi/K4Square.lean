import Grassmann.Pseudorandom.Eq30.FourthPsi.Square
import Grassmann.Pseudorandom.Eq30.GammaCauchy

/-!
# The M4 square averaged over `Psi7b`

The M4 partial Fourier coefficient of equation (29) (Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion*, ECCC TR18-006) transforms only the eight `K4`
blocks. This file shows that its square, averaged over the `Psi7b` values, is the sum over
ordered pairs of source frequencies with the given `K4` target and equal `Psi7b` frequency of
the product of the two source amplitudes at `Psi7b = 0`
(`avg_paperFourthBatchFourierCoeff_sq_eq_psiGuardedSourcePairs`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- For fixed outer, `GammaBar` and Delta values, the `Psi7b`-average of the squared M4
coefficient at `K4` target `target` is the sum, over pairs `(first, second)` of source
frequencies that both map to `target` and have the same `Psi7b` frequency, of the product of
their fourth-row source amplitudes at `Psi7b = 0`. -/
theorem MainTheorem.Eq30.avg_paperFourthBatchFourierCoeff_sq_eq_psiGuardedSourcePairs
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (target : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) :
    Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ target ^ 2) =
      ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 deltaP deltaQ) first *
            MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 deltaP deltaQ) second *
          (if dualFrequencyAction (data.fourthK4SourceMap hnormal) first =
              target then 1 else 0) *
        (if dualFrequencyAction (data.fourthK4SourceMap hnormal) second =
            target then 1 else 0) *
        if MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 first) =
            MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 second) then 1 else 0 := by
  classical
  have hfiber (psiValues : MainTheorem.Eq30.StaticPsi data V) :
      deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ))
          (dualFrequencyAction (data.fourthK4SourceMap hnormal)) target =
        ∑ frequency : Fin idx.1 → V,
          if dualFrequencyAction (data.fourthK4SourceMap hnormal) frequency =
              target then
            MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 frequency)
                (((((0, 0), psiValues), 0), 0)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) frequency
          else 0 := by
    unfold deltaFiberValue
    apply Finset.sum_congr rfl
    intro frequency _
    by_cases htarget :
        dualFrequencyAction (data.fourthK4SourceMap hnormal) frequency = target
    · simp only [htarget, ite_true]
      rw [MainTheorem.Eq30.fourthSourceAmplitude_psi_factor]
    · simp [htarget]
  rw [show (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
      MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
        gammaBarValues psiValues deltaP deltaQ target ^ 2) =
      fun psiValues =>
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              gammaBarValues psiValues deltaP deltaQ))
          (dualFrequencyAction (data.fourthK4SourceMap hnormal)) target ^ 2 by
    funext psiValues
    unfold MainTheorem.Eq30.paperFourthBatchFourierCoeff
    rw [MainTheorem.Eq30.restrictedPaperRowFactor_fourierCoeff_eq_sourceFiber
      data B hB F (data.paperRows hnormal) 3]]
  simp_rw [hfiber]
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  by_cases hfirst :
      dualFrequencyAction (data.fourthK4SourceMap hnormal) first = target
  · by_cases hsecond :
        dualFrequencyAction (data.fourthK4SourceMap hnormal) second = target
    · simp only [hfirst, hsecond, ite_true]
      rw [show (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          (MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 first)
                (((((0, 0), psiValues), 0), 0)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) first) *
            (MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 second)
                (((((0, 0), psiValues), 0), 0)) *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) second)) =
          fun psiValues =>
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) first *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 deltaP deltaQ) second) *
            (MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 first)
                (((((0, 0), psiValues), 0), 0)) *
              MainTheorem.Eq30.staticBatchCharacter data B
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 second)
                (((((0, 0), psiValues), 0), 0))) by
        funext psiValues
        ring]
      rw [Probability.avg_mul_left]
      rw [MainTheorem.Eq30.avg_staticBatchCharacter_psi_mul_eq_if_eq
        data B hB
        (MainTheorem.Eq30.paperRowSourceStaticFrequency
          data (data.paperRows hnormal) 3 first)
        (MainTheorem.Eq30.paperRowSourceStaticFrequency
          data (data.paperRows hnormal) 3 second)]
      ring
    · simp [hsecond, Probability.avg]
  · simp [hfirst, Probability.avg]

end Grassmann.Pseudorandom
