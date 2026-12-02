import Grassmann.Pseudorandom.Eq30.Delta.Support
import Grassmann.Pseudorandom.Eq30.Psi.CoefficientCauchy
import Grassmann.Pseudorandom.Eq30.Third.DeltaAmplitude

/-!
# Dependence of the row coefficients on the private `Δ` variables

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The restricted Fourier coefficients
`paperBatchFourierCoeff` of the first three rows, at a frequency on the live index of basis (26),
depend on the private-`Δ` batches `P = p_{Δ_{[2:m]}}` and `Q = q_{Δ_{[2:m]}}` as in the paper:
`M₁` only through `P`, `M₂` only through `Q`, and `M₃` only through `P + Q`. The proofs go
through the row fibers `paperRowSourceFiber`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The `M₁` coefficient `paperBatchFourierCoeff … 0` does not depend on the private-`Q` batch. -/
theorem MainTheorem.Eq30.firstBatchCoeff_qDelta_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ deltaQ' : MainTheorem.Eq30.StaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP deltaQ 0 frequency psiValues =
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP deltaQ' 0 frequency psiValues := by
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  let static := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues psiValues deltaP deltaQ
  let static' := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues psiValues deltaP deltaQ'
  calc
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F rows 0 static frequency :=
      MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F rows 0 static frequency
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F rows 0 static' frequency := by
      exact MainTheorem.Eq30.firstRowFiber_qDelta_independent
        data hnormal B F rows hrows outer gammaBarValues psiValues
        deltaP deltaQ deltaQ'
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 0) frequency
    _ = _ :=
      (MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F rows 0 static' frequency).symm

/-- The `M₂` coefficient `paperBatchFourierCoeff … 1` does not depend on the private-`P` batch. -/
theorem MainTheorem.Eq30.secondBatchCoeff_pDelta_independent
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaP' deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP deltaQ 1 frequency psiValues =
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP' deltaQ 1 frequency psiValues := by
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  let static := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues psiValues deltaP deltaQ
  let static' := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues psiValues deltaP' deltaQ
  calc
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F rows 1 static frequency :=
      MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F rows 1 static frequency
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F rows 1 static' frequency := by
      exact MainTheorem.Eq30.secondRowFiber_pDelta_independent
        data hnormal B F rows hrows outer gammaBarValues psiValues
        deltaP deltaP' deltaQ
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 1) frequency
    _ = _ :=
      (MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F rows 1 static' frequency).symm

/-- The `M₃` coefficient `paperBatchFourierCoeff … 2` depends on the private-`P` and private-`Q`
batches only through their pointwise sum. -/
theorem MainTheorem.Eq30.thirdBatchCoeff_delta_sum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (frequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        deltaP deltaQ 2 frequency psiValues =
      MainTheorem.Eq30.paperBatchFourierCoeff data B F rows outer gammaBarValues
        0 (deltaP + deltaQ) 2 frequency psiValues := by
  unfold MainTheorem.Eq30.paperBatchFourierCoeff
  let static := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues psiValues deltaP deltaQ
  let static' := MainTheorem.Eq30.staticAssignmentOfBatches data V outer
    gammaBarValues psiValues 0 (deltaP + deltaQ)
  calc
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F rows 2 static frequency :=
      MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F rows 2 static frequency
    _ = MainTheorem.Eq30.paperRowSourceFiber data B F rows 2 static' frequency := by
      exact MainTheorem.Eq30.thirdRowFiber_delta_sum
        data hnormal B F rows hrows outer gammaBarValues psiValues
        deltaP deltaQ
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2) frequency
    _ = _ :=
      (MainTheorem.Eq30.paperSplitRowFactor_fourierCoeff_eq_deltaFiber
        data B hB F rows 2 static' frequency).symm

/-- The `M₃` fiber is unchanged when the `Psi7b` batch is set to zero and the private batches
`deltaP`, `deltaQ` are replaced by `0` and `deltaP + deltaQ`. This identity is used before the
Parseval step for `M₃` in Lemma 7.2. -/
theorem MainTheorem.Eq30.thirdRowSourceFiber_eq_zeroPsi_deltaSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V)
    (F : HVertex (Fin l) V → ℝ)
    (rows : Fin 4 → FullRowRankMap (Fin idx.1) (Fin data.paperDimension))
    (hrows : ∀ s : Fin 4,
      (data.paperRows hnormal s).rowSpace = (rows s).rowSpace)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (psiValues : MainTheorem.Eq30.StaticPsi data V)
    (deltaP deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.paperRowSourceFiber data B F rows 2
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues psiValues deltaP deltaQ) liveFrequency =
      MainTheorem.Eq30.paperRowSourceFiber data B F rows 2
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues 0 0 (deltaP + deltaQ)) liveFrequency := by
  unfold MainTheorem.Eq30.paperRowSourceFiber
  calc
    _ = deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F rows 2
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues psiValues 0 (deltaP + deltaQ)))
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2)
        liveFrequency := by
      exact MainTheorem.Eq30.thirdRowFiber_delta_sum
        data hnormal B F rows hrows outer gammaBarValues psiValues
        deltaP deltaQ
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2)
        liveFrequency
    _ = _ := by
      exact MainTheorem.Eq30.paperRowDeltaFiber_staticBatches_psi_independent
        data hnormal B F rows hrows 2 (Or.inr rfl) outer gammaBarValues
        psiValues 0 0 (deltaP + deltaQ)
        (MainTheorem.Eq30.paperRowSourceLiveFrequency data rows 2)
        liveFrequency

end Grassmann.Pseudorandom
