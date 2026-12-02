import Grassmann.Pseudorandom.Eq30.FourthSquare.DeltaOrthogonality

/-!
# Private-Delta translation of the M4 square

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006). The `Psi7b` square expansion is reassembled after
private-Q orthogonality. Consequently the joint private-Q/`Psi7b` average of the square of the
restricted M4 coefficient (and of the row-specific `K4` Fourier coefficient) does not depend on
the private-P assignment.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Joint private-Q/`Psi7b` averaging makes the square of the restricted M4 coefficient
independent of the private-P assignment. -/
theorem MainTheorem.Eq30.avg_qDelta_avg_psi_fourthBatchCoeff_sq_eq_clear_pDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP : MainTheorem.Eq30.StaticDelta data V)
    (target : data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperBatchFourierCoeff data B F
          (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
          3 target psiValues ^ 2)) =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          MainTheorem.Eq30.paperBatchFourierCoeff data B F
            (data.paperRows hnormal) outer gammaBarValues 0 deltaQ
            3 target psiValues ^ 2)) := by
  classical
  simp_rw [
    MainTheorem.Eq30.avg_fourthBatchCoeff_sq_eq_psiGuardedSourcePairs
      data B hB F (data.paperRows hnormal) outer gammaBarValues]
  simp_rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  by_cases hfirst :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 first = target
  · by_cases hsecond :
        MainTheorem.Eq30.paperRowSourceLiveFrequency data
            (data.paperRows hnormal) 3 second = target
    · by_cases hpsi :
          MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 first) =
            MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 second)
      · simp only [hfirst, hsecond, hpsi, ite_true, mul_one]
        exact
          MainTheorem.Eq30.avg_fourthSourceAmplitude_pair_qDelta_eq_clear_pDelta
            data hnormal B hB F outer gammaBarValues deltaP first second
            (hfirst.trans hsecond.symm) hpsi
      · simp [hpsi, Probability.avg]
    · simp [hsecond, Probability.avg]
  · simp [hfirst, Probability.avg]

/-- Joint private-Q/`Psi7b` averaging makes the square of the row-specific `K4` Fourier
coefficient independent of private P. -/
theorem MainTheorem.Eq30.avg_qDelta_avg_psi_paperFourthBatchFourierCoeff_sq_eq_clear_pDelta
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP : MainTheorem.Eq30.StaticDelta data V)
    (target : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → V) :
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
        MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
          gammaBarValues psiValues deltaP deltaQ target ^ 2)) =
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        Probability.avg (fun psiValues : MainTheorem.Eq30.StaticPsi data V =>
          MainTheorem.Eq30.paperFourthBatchFourierCoeff data hnormal B F outer
            gammaBarValues psiValues 0 deltaQ target ^ 2)) := by
  classical
  simp_rw [
    MainTheorem.Eq30.avg_paperFourthBatchFourierCoeff_sq_eq_psiGuardedSourcePairs
      data hnormal B hB F outer gammaBarValues]
  simp_rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  by_cases hfirst :
      dualFrequencyAction (data.fourthK4SourceMap hnormal) first = target
  · by_cases hsecond :
        dualFrequencyAction (data.fourthK4SourceMap hnormal) second = target
    · by_cases hpsi :
          MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 first) =
            MainTheorem.Eq30.staticPsiFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 second)
      · simp only [hfirst, hsecond, hpsi, ite_true, mul_one]
        exact
          MainTheorem.Eq30.avg_fourthSourceAmplitude_pair_qDelta_eq_clear_pDelta_of_k4
            data hnormal B hB F outer gammaBarValues deltaP first second
            (hfirst.trans hsecond.symm) hpsi
      · simp [hpsi, Probability.avg]
    · simp [hsecond, Probability.avg]
  · simp [hfirst, Probability.avg]

end Grassmann.Pseudorandom
