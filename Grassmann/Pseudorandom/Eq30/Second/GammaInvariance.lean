import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.Physical.DeltaCauchy
import Grassmann.Pseudorandom.Eq30.Second.GammaBarSquare

/-!
# GammaBar invariance of the physical second square

The second restricted function in equation (30) does not depend on the
`GammaBar` batch.  This file records that fact at the genuine Fourier
coefficient and square-mass levels, before any role reindexing.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The genuine M2 restricted Fourier coefficient is independent of the
`GammaBar` assignment. -/
theorem MainTheorem.Eq30.secondBatchFourierCoeff_gammaBar_independent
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
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues 0 deltaQ
        1 frequency psiValues =
      MainTheorem.Eq30.paperBatchFourierCoeff data B F
        (data.paperRows hnormal) outer gammaBarValues' 0 deltaQ
        1 frequency psiValues := by
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  change MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
      (data.paperRows hnormal) 1
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues psiValues 0 deltaQ) frequency =
    MainTheorem.Eq30.paperSplitRowFourierCoeff data B F
      (data.paperRows hnormal) 1
      (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
        gammaBarValues' psiValues 0 deltaQ) frequency
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  rw [MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
    data B hB F]
  unfold MainTheorem.Eq30.paperRowSourceFiber
  exact MainTheorem.Eq30.secondRowFiber_gammaBar_independent
    data hnormal B F (data.paperRows hnormal) (fun _ => rfl)
    outer gammaBarValues gammaBarValues' psiValues 0 deltaQ
    (MainTheorem.Eq30.paperRowSourceLiveFrequency
      data (data.paperRows hnormal) 1)
    frequency

/-- Consequently the physical M2 square mass may be evaluated at the zero
`GammaBar` assignment. -/
theorem MainTheorem.Eq30.secondPhysicalSquareMass_gammaBar_independent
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
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.secondPhysicalSquareMass data hnormal B F outer
        gammaBarValues frequency =
      MainTheorem.Eq30.secondPhysicalSquareMass data hnormal B F outer
        gammaBarValues' frequency := by
  unfold MainTheorem.Eq30.secondPhysicalSquareMass
  apply congrArg Probability.avg
  funext deltaQ
  apply congrArg Probability.avg
  funext psiValues
  exact congrArg (fun value : ℝ => value ^ 2)
    (MainTheorem.Eq30.secondBatchFourierCoeff_gammaBar_independent
      data hnormal B hB F outer gammaBarValues gammaBarValues'
      psiValues deltaQ frequency)

end Grassmann.Pseudorandom
