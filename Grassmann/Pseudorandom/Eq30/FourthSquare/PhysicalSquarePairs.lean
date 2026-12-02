import Grassmann.Pseudorandom.Eq30.Physical.DeltaCauchy

/-!
# Guarded source pairs for the physical fourth square

Part of the proof of equation (30) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), §7. The fourth restricted coefficient (the Fourier
coefficient of the `M₄` factor `λ₄` at fixed static coordinates) is kept whole through the
private-`Δ` Cauchy–Schwarz step of equation (30), the average over the static batches
`p_{Δ_{[2:m]}}` and `q_{Δ_{[2:m]}}`. This file expands its square as a sum over ordered pairs of
complete `K4 ⊕ Static` coefficient sources (an `M₄` coefficient vector written as its `K₄` part
and its static part). The expansion keeps the two physical-live guards (both live frequencies
equal `target`) and the `Psi7b` equality guard (equal frequencies on the `z_{Ψ₇b}` coordinates of
`A₇b`), which the square-level reindexing by the equation-(29) constraint needs.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- Expansion of the physical M4 square, after the private-Q and `Psi7b` averages, as a sum over
ordered pairs of sources. -/
theorem MainTheorem.Eq30.fourthPhysicalSquareMass_eq_guardedSourcePairs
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
    (target : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.fourthPhysicalSquareMass
        data hnormal B F outer gammaBarValues target =
      ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 deltaQ) first *
              MainTheorem.Eq30.paperRowSourceAmplitude data B F
                (data.paperRows hnormal) 3
                (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
                  gammaBarValues 0 0 deltaQ) second *
            (if MainTheorem.Eq30.paperRowSourceLiveFrequency data
                  (data.paperRows hnormal) 3 first = target then 1 else 0) *
          (if MainTheorem.Eq30.paperRowSourceLiveFrequency data
                (data.paperRows hnormal) 3 second = target then 1 else 0) *
          if MainTheorem.Eq30.staticPsiFrequency data
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 first) =
              MainTheorem.Eq30.staticPsiFrequency data
                (MainTheorem.Eq30.paperRowSourceStaticFrequency data
                  (data.paperRows hnormal) 3 second) then 1 else 0) := by
  classical
  unfold MainTheorem.Eq30.fourthPhysicalSquareMass
  simp_rw [
    MainTheorem.Eq30.avg_fourthBatchCoeff_sq_eq_psiGuardedSourcePairs
      data B hB F (data.paperRows hnormal)]
  rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro first _
  rw [Probability.avg_sum_comm]

/-- The ordered complete-source pair mass of the fourth square: the sum over ordered pairs of
complete fourth frequencies of the private-Q average of the product of their two Delta-fiber
coefficients, guarded by both live frequencies equalling `target` and by equality of their
`Psi7b` frequencies. -/
noncomputable def MainTheorem.Eq30.completeGuardedFourthSquareMass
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
              gammaBarValues 0 0 deltaQ))
          (MainTheorem.Eq30.Canonical.fourthSource data hnormal) frequency
  let live : Complete → (data.source.simultaneousLiveIndex → V) :=
    data.source.fourthLiveFrequency A hnormal data.hUsup
  let psi : Complete → (Fin data.source.a7KernelCount → V) :=
    data.source.fourthPsiFrequency A hnormal data.hUsup
  exact ∑ first : Complete, ∑ second : Complete,
    Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      coefficient deltaQ first * coefficient deltaQ second *
          (if live first = target then 1 else 0) *
        (if live second = target then 1 else 0) *
      if psi first = psi second then 1 else 0)

/-- The physical M4 square equals `completeGuardedFourthSquareMass`: finite Fubini groups each
row frequency by its complete `K4 ⊕ Static` coefficient source. The grouping happens after the
square is formed, so the signed source fibers stay inside the ordered pair rather than being
bounded separately. -/
theorem MainTheorem.Eq30.fourthPhysicalSquareMass_eq_completeGuardedPairs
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
    (target : data.source.simultaneousLiveIndex → V) :
    MainTheorem.Eq30.fourthPhysicalSquareMass
        data hnormal B F outer gammaBarValues target =
      MainTheorem.Eq30.completeGuardedFourthSquareMass
        data hnormal B F outer gammaBarValues target := by
  classical
  let := MainTheorem.Eq30.Canonical.completeFourthFrequencyFintype data V
  let Complete := MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V
  let source : (Fin idx.1 → V) → Complete :=
    MainTheorem.Eq30.Canonical.fourthSource data hnormal
  let amplitude :=
    fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      MainTheorem.Eq30.paperRowSourceAmplitude data B F
        (data.paperRows hnormal) 3
        (MainTheorem.Eq30.staticAssignmentOfBatches data V outer
          gammaBarValues 0 0 deltaQ)
  let coefficient := fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
    fun frequency : Complete => deltaFiberValue (amplitude deltaQ) source frequency
  let live : Complete → (data.source.simultaneousLiveIndex → V) :=
    data.source.fourthLiveFrequency A hnormal data.hUsup
  let psi : Complete → (Fin data.source.a7KernelCount → V) :=
    data.source.fourthPsiFrequency A hnormal data.hUsup
  have hlive (frequency : Fin idx.1 → V) :
      MainTheorem.Eq30.paperRowSourceLiveFrequency data
          (data.paperRows hnormal) 3 frequency =
        live (source frequency) := by
    have hpaperMap :
        data.paperLiveMap (data.paperRows hnormal 3) =
          data.physicalLiveMap hnormal (data.HN.normalForm.C 3) := by
      apply LinearMap.ext
      intro original
      funext target
      exact data.paperLiveMap_paperRow_apply hnormal
        (data.HN.normalForm.C 3) original target
    unfold MainTheorem.Eq30.paperRowSourceLiveFrequency live
      Basis26.Source.fourthLiveFrequency source
      MainTheorem.Eq30.Canonical.fourthSource
    rw [hpaperMap, data.fourthLiveMap_factorization hnormal,
      ← dualFrequencyAction_comp]
  have hpsi (frequency : Fin idx.1 → V) :
      MainTheorem.Eq30.staticPsiFrequency data
          (MainTheorem.Eq30.paperRowSourceStaticFrequency data
            (data.paperRows hnormal) 3 frequency) =
        psi (source frequency) := by
    funext coordinate
    exact data.fourthSourceStaticFrequency_psi hnormal frequency coordinate
  let originalWeight :=
    fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      fun first second : Fin idx.1 → V =>
        amplitude deltaQ first * amplitude deltaQ second *
            (if live (source first) = target then 1 else 0) *
          (if live (source second) = target then 1 else 0) *
        if psi (source first) = psi (source second) then 1 else 0
  let completeWeight :=
    fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
      fun first second : Complete =>
        coefficient deltaQ first * coefficient deltaQ second *
            (if live first = target then 1 else 0) *
          (if live second = target then 1 else 0) *
        if psi first = psi second then 1 else 0
  rw [MainTheorem.Eq30.fourthPhysicalSquareMass_eq_guardedSourcePairs
    data hnormal B hB F outer gammaBarValues target]
  unfold MainTheorem.Eq30.completeGuardedFourthSquareMass
  simp_rw [hlive, hpsi]
  change
    (∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        originalWeight deltaQ first second)) =
      ∑ first : Complete, ∑ second : Complete,
        Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
          completeWeight deltaQ first second)
  have horiginal :
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
          originalWeight deltaQ first second) =
        ∑ first : Fin idx.1 → V, ∑ second : Fin idx.1 → V,
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            originalWeight deltaQ first second) := by
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro first _
    rw [Probability.avg_sum_comm]
  have hcomplete :
      Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
        ∑ first : Complete, ∑ second : Complete,
          completeWeight deltaQ first second) =
        ∑ first : Complete, ∑ second : Complete,
          Probability.avg (fun deltaQ : MainTheorem.Eq30.StaticDelta data V =>
            completeWeight deltaQ first second) := by
    rw [Probability.avg_sum_comm]
    apply Finset.sum_congr rfl
    intro first _
    rw [Probability.avg_sum_comm]
  rw [← horiginal, ← hcomplete]
  apply congrArg Probability.avg
  funext deltaQ
  unfold originalWeight completeWeight
  rw [show
      (∑ first : Complete, ∑ second : Complete,
        coefficient deltaQ first * coefficient deltaQ second *
              (if live first = target then 1 else 0) *
            (if live second = target then 1 else 0) *
          if psi first = psi second then 1 else 0) =
        ∑ first : Complete, coefficient deltaQ first *
          ∑ second : Complete, coefficient deltaQ second *
            ((if live first = target then 1 else 0) *
              (if live second = target then 1 else 0) *
            if psi first = psi second then 1 else 0) by
      apply Finset.sum_congr rfl
      intro first _
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro second _
      ring]
  unfold coefficient
  rw [sum_deltaFiberValue_mul]
  apply Finset.sum_congr rfl
  intro first _
  rw [sum_deltaFiberValue_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro second _
  ring

end Grassmann.Pseudorandom
