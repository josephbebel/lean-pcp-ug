import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.FourthSquare.PhysicalGammaAverage
import Grassmann.Pseudorandom.Eq30.Second.GammaInvariance
import Grassmann.Pseudorandom.Eq30.SourceMass.PhysicalGammaCauchy

/-!
# The physical M4/M2 mass after GammaBar

The physical M2 coefficient has no `GammaBar` frequency.  Combining that
independence with the exact guarded M4 pair identity removes the `GammaBar`
average from the physical fourth/second mass without expanding M2.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- A genuine physical M2 restricted coefficient is independent of the
exposed `GammaBar` assignment. -/
theorem MainTheorem.Eq30.secondBatchCoeff_gammaBar_independent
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
    (gammaBarValues gammaBarValues' : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues deltaP deltaQ
        1 frequency psiValues =
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues' deltaP deltaQ
        1 frequency psiValues := by
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  let static := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues psiValues deltaP deltaQ
  let static' := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues' psiValues deltaP deltaQ
  calc
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F
        (data.paperRows hnormal) 1 static frequency :=
      MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F (data.paperRows hnormal) 1 static frequency
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F
        (data.paperRows hnormal) 1 static' frequency := by
      exact MainTheorem.Eq30.secondRowFiber_gammaBar_independent
        data hnormal B F (data.paperRows hnormal) (fun _ => rfl)
        outer gammaBarValues gammaBarValues' psiValues deltaP deltaQ
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 1) frequency
    _ = _ :=
      (MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F (data.paperRows hnormal) 1 static' frequency).symm

/-- The physical M4/M2 `GammaBar` mass is exactly the guarded complete-source
M4 pair mass times the unchanged physical M2 square. -/
theorem MainTheorem.Eq30.fourthSecondGammaMass_eq_guardedFourth_mul_second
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
    (fourthFrequency secondFrequency :
      data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.fourthSecondGammaMass
        data hnormal B F outer fourthFrequency secondFrequency =
      MainTheorem.Eq30.completeGammaGuardedFourthSquareMass
          data hnormal B F outer fourthFrequency *
        MainTheorem.Eq30.secondPhysicalSquareMass
          data hnormal B F outer 0 secondFrequency := by
  unfold MainTheorem.Eq30.fourthSecondGammaMass
  simp_rw [MainTheorem.Eq30.secondPhysicalSquareMass_gammaBar_independent
    data hnormal B hB F outer _ 0 secondFrequency]
  calc
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        MainTheorem.Eq30.fourthPhysicalSquareMass
            data hnormal B F outer gammaBarValues fourthFrequency *
          MainTheorem.Eq30.secondPhysicalSquareMass
            data hnormal B F outer 0 secondFrequency) =
        MainTheorem.Eq30.secondPhysicalSquareMass
            data hnormal B F outer 0 secondFrequency *
          Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
            MainTheorem.Eq30.fourthPhysicalSquareMass
              data hnormal B F outer gammaBarValues fourthFrequency) := by
      calc
        _ = Probability.avg
            (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
              MainTheorem.Eq30.secondPhysicalSquareMass
                  data hnormal B F outer 0 secondFrequency *
                MainTheorem.Eq30.fourthPhysicalSquareMass
                  data hnormal B F outer gammaBarValues fourthFrequency) := by
              apply congrArg Probability.avg
              funext gammaBarValues
              ring
        _ = _ := Probability.avg_mul_left _ _
    _ = _ := by
      rw [MainTheorem.Eq30.avg_fourthPhysicalSquareMass_eq_completeGammaGuarded
        data hnormal B hB F outer fourthFrequency]
      ring

end Grassmann.Pseudorandom
