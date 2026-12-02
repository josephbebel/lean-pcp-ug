import Grassmann.Pseudorandom.Eq30.Physical.DeltaCauchy
import Grassmann.Pseudorandom.Eq30.Physical.FrequencySupport
import Grassmann.Pseudorandom.Eq30.FourthRow
import Grassmann.Pseudorandom.Eq30.FiniteSupportReindex

/-!
# Support of the square masses in equation (30)

Part of the proof of equation (30) (§7) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). The square masses of the first three rows
produced by the private-`Δ` step (Cauchy–Schwarz over `p_{Δ_{[2:m]}}`, `q_{Δ_{[2:m]}}`) vanish at
live frequencies outside the ranges of the clean maps `k1Map`, `k2Map`, `k3Map` (the `K₁`, `K₂`,
`K₃` parts of the first three rows of (26), with the `σ(·)` terms removed); this is what allows
the frequency sum to be reindexed by clean frequencies
(`MainTheorem.Eq30.sum_postDeltaThreeFrequencyTerm_eq_clean`). The square mass of the fourth row
vanishes outside the live range of the full fourth-row frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The `M₁` square mass vanishes at a live frequency outside the range of `k1Map`. -/
theorem MainTheorem.Eq30.firstPhysicalSquareMass_eq_zero_of_offRange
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
    (target : data.source.simultaneousLiveIndex → V)
    (hoffRange : ¬ ∃ first,
      dualFrequencyAction (Basis26.FirstRow.k1Map data) first = target) :
    MainTheorem.Eq30.firstPhysicalSquareMass
        data hnormal B F outer gammaBarValues target = 0 := by
  classical
  have hoffCanonical : ¬ ∃ source,
      MainTheorem.Eq30.paperRowSourceLiveFrequency
        data (data.paperRows hnormal) 0 source = target := by
    rintro ⟨source, hsource⟩
    obtain ⟨first, hfirst⟩ :=
      MainTheorem.Eq30.firstPaperLiveFrequency_mem_k1Range
        data hnormal source
    exact hoffRange ⟨first, hfirst.trans hsource⟩
  unfold MainTheorem.Eq30.firstPhysicalSquareMass
  unfold Probability.avg
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro deltaP _
  rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_zero_of_not_mem_liveRange
    data B hB F (data.paperRows hnormal) outer gammaBarValues deltaP 0
      0 target 0 hoffCanonical]
  simp

/-- The `M₂` square mass vanishes at a live frequency outside the range of `k2Map`. -/
theorem MainTheorem.Eq30.secondPhysicalSquareMass_eq_zero_of_offRange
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
    (target : data.source.simultaneousLiveIndex → V)
    (hoffRange : ¬ ∃ second,
      dualFrequencyAction (Basis26.SecondRow.k2Map data) second = target) :
    MainTheorem.Eq30.secondPhysicalSquareMass
        data hnormal B F outer gammaBarValues target = 0 := by
  classical
  have hoffCanonical : ¬ ∃ source,
      MainTheorem.Eq30.paperRowSourceLiveFrequency
        data (data.paperRows hnormal) 1 source = target := by
    rintro ⟨source, hsource⟩
    obtain ⟨second, hsecond⟩ :=
      MainTheorem.Eq30.secondPaperLiveFrequency_mem_k2Range
        data hnormal source
    exact hoffRange ⟨second, hsecond.trans hsource⟩
  unfold MainTheorem.Eq30.secondPhysicalSquareMass
  unfold Probability.avg
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro deltaQ _
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro psiValues _
  rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_zero_of_not_mem_liveRange
      data B hB F (data.paperRows hnormal) outer gammaBarValues 0 deltaQ
        1 target psiValues hoffCanonical]
  simp

/-- The `M₃` square mass vanishes at a live frequency outside the range of `k3Map`. -/
theorem MainTheorem.Eq30.thirdPhysicalSquareMass_eq_zero_of_offRange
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
    (target : data.source.simultaneousLiveIndex → V)
    (hoffRange : ¬ ∃ third,
      dualFrequencyAction (Basis26.ThirdRow.k3Map data) third = target) :
    MainTheorem.Eq30.thirdPhysicalSquareMass
        data hnormal B F outer gammaBarValues target = 0 := by
  classical
  have hoffCanonical : ¬ ∃ source,
      MainTheorem.Eq30.paperRowSourceLiveFrequency
        data (data.paperRows hnormal) 2 source = target := by
    rintro ⟨source, hsource⟩
    obtain ⟨third, hthird⟩ :=
      MainTheorem.Eq30.thirdPaperLiveFrequency_mem_k3Range
        data hnormal source
    exact hoffRange ⟨third, hthird.trans hsource⟩
  unfold MainTheorem.Eq30.thirdPhysicalSquareMass
  unfold Probability.avg
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro delta _
  rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_zero_of_not_mem_liveRange
    data B hB F (data.paperRows hnormal) outer gammaBarValues 0 delta
      2 target 0 hoffCanonical]
  simp

/-- The `M₄` square mass vanishes at a live frequency that is not `fourthLiveFrequency` of any
frequency on the full fourth-row index (the σ-corrected fourth-row live range); this range is
not replaced by the range of the clean `K4` map. -/
theorem MainTheorem.Eq30.fourthPhysicalSquareMass_eq_zero_of_offCompleteRange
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
    (target : data.source.simultaneousLiveIndex → V)
    (hoffRange : ¬ ∃ fourth :
        MainTheorem.Eq30.Canonical.CompleteFourthFrequency data V,
      data.source.fourthLiveFrequency A hnormal data.hUsup fourth =
        target) :
    MainTheorem.Eq30.fourthPhysicalSquareMass
        data hnormal B F outer gammaBarValues target = 0 := by
  classical
  have hpaperMap :
      data.paperLiveMap (data.paperRows hnormal 3) =
        data.physicalLiveMap hnormal (data.HN.normalForm.C 3) := by
    apply LinearMap.ext
    intro frequency
    funext live
    exact data.paperLiveMap_paperRow_apply hnormal
      (data.HN.normalForm.C 3) frequency live
  have hoffCanonical : ¬ ∃ source,
      MainTheorem.Eq30.paperRowSourceLiveFrequency
        data (data.paperRows hnormal) 3 source = target := by
    rintro ⟨source, hsource⟩
    apply hoffRange
    refine ⟨dualFrequencyAction
      (data.fourthCoefficientSourceMap hnormal) source, ?_⟩
    calc
      data.source.fourthLiveFrequency A hnormal data.hUsup
          (dualFrequencyAction
            (data.fourthCoefficientSourceMap hnormal) source) =
        dualFrequencyAction
          ((data.source.fourthSourceLiveMap A hnormal data.hUsup).comp
            (data.fourthCoefficientSourceMap hnormal)) source := by
          unfold Basis26.Source.fourthLiveFrequency
          rw [dualFrequencyAction_comp]
      _ = MainTheorem.Eq30.paperRowSourceLiveFrequency
          data (data.paperRows hnormal) 3 source := by
          unfold MainTheorem.Eq30.paperRowSourceLiveFrequency
          rw [← data.fourthLiveMap_factorization hnormal, ← hpaperMap]
      _ = target := hsource
  unfold MainTheorem.Eq30.fourthPhysicalSquareMass
  unfold Probability.avg
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro deltaQ _
  rw [div_eq_zero_iff]
  left
  apply Finset.sum_eq_zero
  intro psiValues _
  rw [MainTheorem.Eq30.paperBatchFourierCoeff_eq_zero_of_not_mem_liveRange
    data B hB F (data.paperRows hnormal) outer gammaBarValues 0 deltaQ
      3 target psiValues hoffCanonical]
  simp

end Grassmann.Pseudorandom
