import Grassmann.Pseudorandom.Eq30.FourthCoordinate.PhysicalFourthDeltaAverage

/-!
# Joint character fibers of the physical fourth square

The live target is fixed outside the complete-source sum.  The remaining
`Psi7b`, `GammaBar`, and private-Q equality guards regroup the signed M4
source pairs into squares on their joint character fibers.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

universe v

/-- The physical M4 square after its three exposed character guards have been
regrouped into joint fibers. -/
noncomputable def MainTheorem.Eq30.fourthCharacterFiberSquareMass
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
  let Key :=
    (Fin data.source.a7KernelCount → V) ×
      (MainTheorem.Eq30.StaticGammaBar data V ×
        MainTheorem.Eq30.StaticDelta data V)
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
  let key : Complete → Key := fun frequency =>
    (data.source.fourthPsiFrequency A hnormal data.hUsup frequency,
      data.source.fourthGammaBarFrequency A hnormal data.hUsup frequency,
      fun delta => data.source.fourthPrivateDeltaFrequency
        A hnormal data.hUsup frequency (Sum.inr delta))
  exact ∑ characterKey : Key,
    (∑ frequency : Complete,
      coefficient frequency *
          (if live frequency = target then 1 else 0) *
        if key frequency = characterKey then 1 else 0) ^ 2

/-- The fully guarded ordered M4 pair sum is exactly the sum of its signed
joint-character fiber squares. -/
theorem MainTheorem.Eq30.fullyGuardedFourthSquareMass_eq_characterFiberSquares
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (target : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.fullyGuardedFourthSquareMass
        data hnormal B F outer target =
      MainTheorem.Eq30.fourthCharacterFiberSquareMass
        data hnormal B F outer target := by
  classical
  letI := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  let Complete := MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V
  let Key :=
    (Fin data.source.a7KernelCount → V) ×
      (MainTheorem.Eq30.StaticGammaBar data V ×
        MainTheorem.Eq30.StaticDelta data V)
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
  let key : Complete → Key := fun frequency =>
    (psi frequency, gammaBar frequency, qDelta frequency)
  let weight : Complete → ℝ := fun frequency =>
    coefficient frequency * (if live frequency = target then 1 else 0)
  unfold MainTheorem.Eq30.fullyGuardedFourthSquareMass
    MainTheorem.Eq30.fourthCharacterFiberSquareMass
  change
    (∑ first : Complete, ∑ second : Complete,
      coefficient first * coefficient second *
          (if live first = target then 1 else 0) *
        (if live second = target then 1 else 0) *
        (if psi first = psi second then 1 else 0) *
        (if gammaBar first = gammaBar second then 1 else 0) *
        if qDelta first = qDelta second then 1 else 0) =
      ∑ characterKey : Key,
        (∑ frequency : Complete,
          coefficient frequency *
              (if live frequency = target then 1 else 0) *
            if key frequency = characterKey then 1 else 0) ^ 2
  have regroup := sum_pair_coeff_if_freq_eq_eq_sum_fiber_mul
    weight weight key key
  calc
    (∑ first : Complete, ∑ second : Complete,
        coefficient first * coefficient second *
            (if live first = target then 1 else 0) *
          (if live second = target then 1 else 0) *
          (if psi first = psi second then 1 else 0) *
          (if gammaBar first = gammaBar second then 1 else 0) *
          if qDelta first = qDelta second then 1 else 0) =
        ∑ first : Complete, ∑ second : Complete,
          weight first * weight second *
            if key first = key second then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro first _
      apply Finset.sum_congr rfl
      intro second _
      have hkey :
          key first = key second ↔
            psi first = psi second ∧
              gammaBar first = gammaBar second ∧
                qDelta first = qDelta second := by
        constructor
        · intro h
          exact
            ⟨congrArg (fun value : Key => value.1) h,
              congrArg (fun value : Key => value.2.1) h,
              congrArg (fun value : Key => value.2.2) h⟩
        · rintro ⟨hpsi, hgamma, hq⟩
          simp [key, hpsi, hgamma, hq]
      rw [if_congr hkey rfl rfl]
      by_cases hpsi : psi first = psi second <;>
        by_cases hgamma : gammaBar first = gammaBar second <;>
          by_cases hq : qDelta first = qDelta second <;>
            simp [weight, hpsi, hgamma, hq]
    _ = ∑ characterKey : Key,
        (∑ frequency : Complete,
          weight frequency *
            if key frequency = characterKey then 1 else 0) ^ 2 := by
      rw [regroup]
      apply Finset.sum_congr rfl
      intro characterKey _
      rw [pow_two]
    _ = _ := by
      rfl

end Grassmann.Pseudorandom
