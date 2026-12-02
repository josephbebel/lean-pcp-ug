import Grassmann.Pseudorandom.Eq30.FourthSquare.GammaBarSquare
import Grassmann.Pseudorandom.Eq30.FourthSquare.PhysicalSquarePairs

/-!
# GammaBar orthogonality for the M₄ square

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), in the `Term₂` half (which pairs `M₄` with `M₂`):
the step of §7 that averages over the `GammaBar` coordinates `u_{Γ̄}` (the pure-left `u`
variables outside the `A₁₂` pivots `Γ`). `MainTheorem.Eq30.fourthPhysicalSquareMass` is the `M₄`
square mass: the average over the private-`Q` batch (the static coordinates `q_{Δ_{[2:m]}}`)
and the `Psi7b` batch (the coordinates `z_{Ψ₇b}` of `A₇b`) of the squared `M₄` coefficient at a
fixed live frequency (a frequency on the `K` variables of §7). Expanding the square gives a sum
over pairs of fourth-row (`M₄`) frequencies.

Grouping by complete fourth sources (an `M₄` coefficient vector written as its `K₄` part and its
static part) is convenient for reading individual fourth-row coordinates, but the equation-(30)
frequency shear acts on the original row frequencies.  The first part of the file therefore
averages over `GammaBar` on ordered pairs of row frequencies, where orthogonality gives the
indicator that the semantic static `GammaBar` frequencies of the pair (those on the `Γ̄` block
before Step 3 of §5.5 re-splits `u`) sum to zero
(`avg_gammaBar_fourthPhysicalSquareMass_eq_guardedPairs`). The second part does the same on
ordered pairs of complete sources (`avg_fourthPhysicalSquareMass_eq_completeGammaGuarded`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- For an ordered pair of fourth-row frequencies, the entire `GammaBar`
dependence is the character of the sum of their semantic static
frequencies. -/
theorem MainTheorem.Eq30.fourthRowSourceAmplitude_pair_gammaBar_factor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : MainTheorem.Eq30.StaticOuter data V)
    (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
    (deltaQ : MainTheorem.Eq30.StaticDelta data V)
    (first second : Fin idx.1 → V) :
    MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 0 deltaQ) first *
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
          (data.paperRows hnormal) 3
          (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
            gammaBarValues 0 0 deltaQ) second =
      hCharacter B
          (MainTheorem.Eq30.staticGammaBarFrequency data
            (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 first +
              MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 second))
          gammaBarValues *
        (MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              0 0 0 deltaQ) first *
          MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              0 0 0 deltaQ) second) := by
  unfold MainTheorem.Eq30.paperRowSourceAmplitude
  simp_rw [MainTheorem.Eq30.hCharacter_staticAssignmentOfBatches]
  simp_rw [MainTheorem.Eq30.staticBatchCharacter_gammaBar]
  change _ =
    hCharacter B
        (MainTheorem.Eq30.staticGammaBarFrequency data
            (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 first) +
          MainTheorem.Eq30.staticGammaBarFrequency data
            (MainTheorem.Eq30.paperRowSourceStaticFrequency data
              (data.paperRows hnormal) 3 second))
        gammaBarValues * _
  have hchar :
      hCharacter B
          (MainTheorem.Eq30.staticGammaBarFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 first) +
            MainTheorem.Eq30.staticGammaBarFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 second))
          gammaBarValues =
        hCharacter B
            (MainTheorem.Eq30.staticGammaBarFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 first))
            gammaBarValues *
          hCharacter B
            (MainTheorem.Eq30.staticGammaBarFrequency data
              (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                (data.paperRows hnormal) 3 second))
            gammaBarValues := by
    exact hCharacter_add B _ _ gammaBarValues
  rw [hchar]
  simp [hCharacter, walsh]
  ring

/-- Averaging the M4 square mass over `GammaBar` gives a sum over ordered pairs of fourth-row
frequencies in which each term is multiplied by the indicator that the sum of their semantic
static `GammaBar` frequencies vanishes. The indicators that both live frequencies equal `target`
and that the `Psi7b` frequencies agree remain in the sum, for the later `Term₂` role shear. -/
theorem MainTheorem.Eq30.avg_gammaBar_fourthPhysicalSquareMass_eq_guardedPairs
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
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      MainTheorem.Eq30.fourthPhysicalSquareMass
        data hnormal B F outer gammaBarValues target) =
      ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
        (if ∀ i,
            MainTheorem.Eq30.staticGammaBarFrequency data
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 3 first +
                  MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 3 second) i = (0 : V)
          then 1 else 0) *
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            MainTheorem.Eq30.paperRowSourceAmplitude data B F
                  (data.paperRows hnormal) 3
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    0 0 0 deltaQ) first *
                MainTheorem.Eq30.paperRowSourceAmplitude data B F
                  (data.paperRows hnormal) 3
                  (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                    0 0 0 deltaQ) second *
              (if MainTheorem.Eq30.paperRowSourceLiveFrequency data
                    (data.paperRows hnormal) 3 first = target
                then 1 else 0) *
            (if MainTheorem.Eq30.paperRowSourceLiveFrequency data
                  (data.paperRows hnormal) 3 second = target
              then 1 else 0) *
            if MainTheorem.Eq30.staticPsiFrequency data
                  (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 3 first) =
                MainTheorem.Eq30.staticPsiFrequency data
                  (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                    (data.paperRows hnormal) 3 second)
              then 1 else 0) := by
  classical
  simp_rw [MainTheorem.Eq30.fourthPhysicalSquareMass_eq_guardedSourcePairs
    data hnormal B hB F]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  let gammaFrequency :=
    MainTheorem.Eq30.staticGammaBarFrequency data
      (MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 first +
        MainTheorem.Eq30.paperRowSourceStaticFrequency data
          (data.paperRows hnormal) 3 second)
  let liveFirst :=
    MainTheorem.Eq30.paperRowSourceLiveFrequency data
      (data.paperRows hnormal) 3 first
  let liveSecond :=
    MainTheorem.Eq30.paperRowSourceLiveFrequency data
      (data.paperRows hnormal) 3 second
  let psiFirst :=
    MainTheorem.Eq30.staticPsiFrequency data
      (MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 first)
  let psiSecond :=
    MainTheorem.Eq30.staticPsiFrequency data
      (MainTheorem.Eq30.paperRowSourceStaticFrequency data
        (data.paperRows hnormal) 3 second)
  let c :=
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              0 0 0 deltaQ) first *
          MainTheorem.Eq30.paperRowSourceAmplitude data B F
            (data.paperRows hnormal) 3
            (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
              0 0 0 deltaQ) second *
        (if liveFirst = target then 1 else 0) *
      (if liveSecond = target then 1 else 0) *
      if psiFirst = psiSecond then 1 else 0)
  have hfactor (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V) :
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 0 deltaQ) first *
            MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 0 deltaQ) second *
          (if liveFirst = target then 1 else 0) *
        (if liveSecond = target then 1 else 0) *
        if psiFirst = psiSecond then 1 else 0) =
        hCharacter B gammaFrequency gammaBarValues * c := by
    simp_rw [MainTheorem.Eq30.fourthRowSourceAmplitude_pair_gammaBar_factor
      data hnormal B F outer gammaBarValues]
    unfold c Probability.avg
    rw [← mul_div_assoc]
    apply congrArg (fun value : ℝ => value / _)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro deltaQ _
    ring
  have havg := congrArg Probability.avg (funext hfactor)
  rw [havg]
  change Probability.avg (fun gammaBarValues :
      MainTheorem.Eq30.StaticGammaBar data V =>
    hCharacter B gammaFrequency gammaBarValues * c) =
      (if ∀ i, gammaFrequency i = 0 then 1 else 0) * c
  rw [show Probability.avg (fun gammaBarValues :
        MainTheorem.Eq30.StaticGammaBar data V =>
      hCharacter B gammaFrequency gammaBarValues * c) =
        Probability.avg (fun gammaBarValues :
          MainTheorem.Eq30.StaticGammaBar data V =>
            hCharacter B gammaFrequency gammaBarValues) * c by
    unfold Probability.avg
    rw [← Finset.sum_mul]
    ring]
  rw [avg_hCharacter_eq_if_forall_eq_zero B hB]
  split_ifs <;> rfl

end Grassmann.Pseudorandom
/-!
## GammaBar orthogonality on complete-source pairs

Here the M4 square is grouped by ordered pairs of complete sources.  Averaging it over
`GammaBar` imposes equality of the two complete sources' `GammaBar` frequencies, alongside the
live-frequency and `Psi7b` indicators.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean

universe v

/-- The complete-source pair mass after the `GammaBar` average: the sum over ordered pairs of
complete fourth frequencies of the private-`Q` average of the product of their fiber values at
`GammaBar = 0`, times the indicators that both live frequencies equal `target`, that the
`Psi7b` frequencies agree and that the `GammaBar` frequencies agree. -/
noncomputable def MainTheorem.Eq30.completeGammaGuardedFourthSquareMass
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
  exact ∑ first : Complete, ∑ second : Complete,
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      coefficient deltaQ first * coefficient deltaQ second *
          (if live first = target then 1 else 0) *
        (if live second = target then 1 else 0) *
        (if psi first = psi second then 1 else 0) *
      if gammaBar first = gammaBar second then 1 else 0)

/-- Averaging the M4 square mass `fourthPhysicalSquareMass` over `GammaBar` gives
`completeGammaGuardedFourthSquareMass`, the complete-source pair mass with the additional
indicator of equal `GammaBar` frequencies. -/
theorem MainTheorem.Eq30.avg_fourthPhysicalSquareMass_eq_completeGammaGuarded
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
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      MainTheorem.Eq30.fourthPhysicalSquareMass
        data hnormal B F outer gammaBarValues target) =
      MainTheorem.Eq30.completeGammaGuardedFourthSquareMass
        data hnormal B F outer target := by
  classical
  let := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  let Complete := MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V
  let coefficient :=
    fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        fun frequency : Complete =>
          deltaFiberValue
            (MainTheorem.Eq30.paperRowSourceAmplitude data B F
              (data.paperRows hnormal) 3
              (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                gammaBarValues 0 0 deltaQ))
            (MainTheorem.Eq30.Canonical.fourthSource data hnormal) frequency
  let live : Complete → (data.source.simultaneousLiveIndex → V) :=
    data.source.fourthLiveFrequency A hnormal data.hUsup
  let psi : Complete → (Fin data.source.a7KernelCount → V) :=
    data.source.fourthPsiFrequency A hnormal data.hUsup
  let gammaFrequency : Complete →
      MainTheorem.Eq30.StaticGammaBar data V :=
    data.source.fourthGammaBarFrequency A hnormal data.hUsup
  have hcoefficient
      (gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V)
      (deltaQ : MainTheorem.Eq30.StaticDelta data V)
      (frequency : Complete) :
      coefficient gammaBarValues deltaQ frequency =
        hCharacter B (gammaFrequency frequency) gammaBarValues *
          coefficient 0 deltaQ frequency := by
    exact MainTheorem.Eq30.fourthRowFiber_gammaBar_factor
      data hnormal B F outer gammaBarValues 0 0 deltaQ frequency
  simp_rw [
    MainTheorem.Eq30.fourthPhysicalSquareMass_eq_completeGuardedPairs
      data hnormal B hB F outer]
  unfold MainTheorem.Eq30.completeGuardedFourthSquareMass
    MainTheorem.Eq30.completeGammaGuardedFourthSquareMass
  change
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
      ∑ first : Complete, ∑ second : Complete,
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          coefficient gammaBarValues deltaQ first *
              coefficient gammaBarValues deltaQ second *
            (if live first = target then 1 else 0) *
            (if live second = target then 1 else 0) *
            if psi first = psi second then 1 else 0)) =
      ∑ first : Complete, ∑ second : Complete,
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          coefficient 0 deltaQ first * coefficient 0 deltaQ second *
              (if live first = target then 1 else 0) *
            (if live second = target then 1 else 0) *
            (if psi first = psi second then 1 else 0) *
            if gammaFrequency first = gammaFrequency second then 1 else 0)
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro second _
  rw [Probability.avg_avg_comm]
  apply congrArg Probability.avg
  funext deltaQ
  let constant :=
    coefficient 0 deltaQ first * coefficient 0 deltaQ second *
        (if live first = target then 1 else 0) *
      (if live second = target then 1 else 0) *
      if psi first = psi second then 1 else 0
  calc
    Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
        coefficient gammaBarValues deltaQ first *
            coefficient gammaBarValues deltaQ second *
          (if live first = target then 1 else 0) *
          (if live second = target then 1 else 0) *
          if psi first = psi second then 1 else 0) =
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          (hCharacter B (gammaFrequency first) gammaBarValues *
            coefficient 0 deltaQ first) *
            (hCharacter B (gammaFrequency second) gammaBarValues *
              coefficient 0 deltaQ second) *
            (if live first = target then 1 else 0) *
            (if live second = target then 1 else 0) *
            if psi first = psi second then 1 else 0) := by
        apply congrArg Probability.avg
        funext gammaBarValues
        rw [hcoefficient gammaBarValues deltaQ first,
          hcoefficient gammaBarValues deltaQ second]
    _ =
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          constant *
            (hCharacter B (gammaFrequency first) gammaBarValues *
              hCharacter B (gammaFrequency second) gammaBarValues)) := by
      apply congrArg Probability.avg
      funext gammaBarValues
      unfold constant
      ring
    _ = constant *
        Probability.avg (fun gammaBarValues : MainTheorem.Eq30.StaticGammaBar data V =>
          hCharacter B (gammaFrequency first) gammaBarValues *
            hCharacter B (gammaFrequency second) gammaBarValues) := by
      exact Probability.avg_mul_left _ _
    _ = _ := by
      rw [avg_hCharacter_mul_eq_if_eq B hB]

end Grassmann.Pseudorandom
