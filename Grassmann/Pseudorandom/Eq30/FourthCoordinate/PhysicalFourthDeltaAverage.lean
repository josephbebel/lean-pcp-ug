import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.FourthSquare.DeltaOrthogonality
import Grassmann.Pseudorandom.Eq30.FourthCoordinate.PhysicalFourthSecondGamma

/-!
# Private-Q orthogonality for the guarded physical fourth square

After the `Psi7b` and `GammaBar` guards have formed, the remaining private-Q
average of each complete M4 source pair imposes equality of its private-Q
frequencies.  This is the last character guard needed before the residual
paper-role reindex.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- At zero `GammaBar`, `Psi7b`, and private-P assignments, the private-Q
character factors from a complete M4 source fiber. -/
theorem MainTheorem.Eq30.fourthRowFiber_qDelta_factor_at_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (target : MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V) :
    deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            0 0 0 deltaQ))
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal) target =
      hCharacter B
          (fun delta => data.source.fourthPrivateDeltaFrequency
            A hnormal data.hUsup target (Sum.inr delta)) deltaQ *
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              0 0 0 0))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal) target := by
  classical
  unfold deltaFiberValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro frequency _
  by_cases htarget :
      MainTheorem.Eq30.Canonical.fourthSource data hnormal frequency = target
  · simp only [htarget, ite_true]
    have hqFrequency :
        MainTheorem.Eq30.staticQDeltaFrequency data
            (MainTheorem.Eq30.paperRowSourceStaticFrequency data
              (data.paperRows hnormal) 3 frequency) =
          fun delta => data.source.fourthPrivateDeltaFrequency
            A hnormal data.hUsup target (Sum.inr delta) := by
      funext delta
      change MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 frequency
          (data.source.privateDeltaStaticIndex A (Sum.inr delta)) = _
      rw [data.fourthSourceStaticFrequency_privateDelta
        hnormal frequency (Sum.inr delta), htarget]
    rw [MainTheorem.Eq30.fourthSourceAmplitude_privateDelta_factor
      data hnormal B F outer 0 0 deltaQ frequency]
    have hpZero := MainTheorem.Eq30.staticBatchCharacter_zero data B
      (MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 frequency)
    change MainTheorem.Eq30.staticBatchCharacter data B
        (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 frequency)
        (((((0, 0), 0), 0), 0)) = 1 at hpZero
    rw [hpZero]
    rw [MainTheorem.Eq30.staticBatchCharacter_qDelta, hqFrequency]
    ring
  · simp [htarget]

/-- The complete M4 pair mass carrying every character constraint exposed
before the paper-role reindex. -/
noncomputable def MainTheorem.Eq30.fullyGuardedFourthSquareMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (target : data.source.simultaneousLiveIndex → V) : ℝ := by
  classical
  letI := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  let Complete := MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V
  let coefficient :=
    fun frequency : Complete =>
      deltaFiberValue
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            0 0 0 0))
        (MainTheorem.Eq30.Canonical.fourthSource data hnormal) frequency
  let live : Complete → (data.source.simultaneousLiveIndex → V) :=
    data.source.fourthLiveFrequency A hnormal data.hUsup
  let psi : Complete → (Fin data.source.a7KernelCount → V) :=
    data.source.fourthPsiFrequency A hnormal data.hUsup
  let gammaBar : Complete →
      MainTheorem.Eq30.StaticGammaBar data V :=
    data.source.fourthGammaBarFrequency A hnormal data.hUsup
  let qDelta : Complete → MainTheorem.Eq30.StaticDelta data V :=
    fun frequency delta =>
      data.source.fourthPrivateDeltaFrequency
        A hnormal data.hUsup frequency (Sum.inr delta)
  exact ∑ first : Complete, ∑ second : Complete,
    coefficient first * coefficient second *
        (if live first = target then 1 else 0) *
      (if live second = target then 1 else 0) *
      (if psi first = psi second then 1 else 0) *
      (if gammaBar first = gammaBar second then 1 else 0) *
      if qDelta first = qDelta second then 1 else 0

/-- Private-Q character orthogonality turns the remaining average in the
GammaBar-guarded M4 pair mass into equality of the two private-Q
frequencies. -/
theorem MainTheorem.Eq30.completeGammaGuardedFourthSquareMass_eq_fullyGuarded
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
    (target : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.completeGammaGuardedFourthSquareMass
        data hnormal B F outer target =
      MainTheorem.Eq30.fullyGuardedFourthSquareMass
        data hnormal B F outer target := by
  classical
  letI := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  let Complete := MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V
  let coefficient :=
    fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      fun frequency : Complete =>
        deltaFiberValue
          (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              0 0 0 deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal) frequency
  let live : Complete → (data.source.simultaneousLiveIndex → V) :=
    data.source.fourthLiveFrequency A hnormal data.hUsup
  let psi : Complete → (Fin data.source.a7KernelCount → V) :=
    data.source.fourthPsiFrequency A hnormal data.hUsup
  let gammaBar : Complete →
      MainTheorem.Eq30.StaticGammaBar data V :=
    data.source.fourthGammaBarFrequency A hnormal data.hUsup
  let qDelta : Complete → MainTheorem.Eq30.StaticDelta data V :=
    fun frequency delta =>
      data.source.fourthPrivateDeltaFrequency
        A hnormal data.hUsup frequency (Sum.inr delta)
  have hcoefficient
      (deltaQ : MainTheorem.Eq30.StaticDelta data V) (frequency : Complete) :
      coefficient deltaQ frequency =
        hCharacter B (qDelta frequency) deltaQ * coefficient 0 frequency := by
    exact MainTheorem.Eq30.fourthRowFiber_qDelta_factor_at_zero
      data hnormal B F outer deltaQ frequency
  unfold MainTheorem.Eq30.completeGammaGuardedFourthSquareMass
    MainTheorem.Eq30.fullyGuardedFourthSquareMass
  change
    (∑ first : Complete, ∑ second : Complete,
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        coefficient deltaQ first * coefficient deltaQ second *
            (if live first = target then 1 else 0) *
          (if live second = target then 1 else 0) *
          (if psi first = psi second then 1 else 0) *
          if gammaBar first = gammaBar second then 1 else 0)) =
      ∑ first : Complete, ∑ second : Complete,
        coefficient 0 first * coefficient 0 second *
            (if live first = target then 1 else 0) *
          (if live second = target then 1 else 0) *
          (if psi first = psi second then 1 else 0) *
          (if gammaBar first = gammaBar second then 1 else 0) *
          if qDelta first = qDelta second then 1 else 0
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  rw [show
      (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        coefficient deltaQ first * coefficient deltaQ second *
            (if live first = target then 1 else 0) *
          (if live second = target then 1 else 0) *
          (if psi first = psi second then 1 else 0) *
          if gammaBar first = gammaBar second then 1 else 0) =
        fun deltaQ =>
          (coefficient 0 first * coefficient 0 second *
              (if live first = target then 1 else 0) *
            (if live second = target then 1 else 0) *
            (if psi first = psi second then 1 else 0) *
            if gammaBar first = gammaBar second then 1 else 0) *
          (hCharacter B (qDelta first) deltaQ *
            hCharacter B (qDelta second) deltaQ) by
      funext deltaQ
      rw [hcoefficient deltaQ first, hcoefficient deltaQ second]
      ring]
  rw [Probability.avg_mul_left]
  rw [avg_hCharacter_mul_eq_if_eq B hB]

end Grassmann.Pseudorandom
