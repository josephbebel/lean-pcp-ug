import Grassmann.Pseudorandom.Eq30.SourceMass.CompleteSecondFourierSupport
import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoFrequencyReindex

/-!
# Weighted K2 frequency reindexing for Lemma 7.3

The completed M2 coefficient vanishes outside its exact semantic support.
Consequently any weighted sum of M2 coefficients can be reindexed by the
genuine shared/residual K2 frequency coordinates.  Keeping the weight arbitrary
allows the same theorem to serve both Parseval and the translated M4/M2
amplitude.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- A fixed-outer M2 Fourier sum with an arbitrary weight on the full live
frequency. -/
noncomputable def MainTheorem.Eq30.completeOuterSecondWeightedFourierSum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (weight :
      (CompleteForm18Index A construction.removedBlock construction.complement → V) → ℝ) :
    ℝ := by
  classical
  letI := construction.form18Fintype
  exact ∑ liveFrequency,
    MainTheorem.Eq30.completeOuterSecondFourierCoeff
        construction hnormal B F outer liveFrequency *
      weight liveFrequency

/-- The same weighted M2 sum in the genuine shared/residual K2 frequency
coordinates. -/
noncomputable def MainTheorem.Eq30.completeOuterTermTwoWeightedFourierSum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (weight :
      (CompleteForm18Index A construction.removedBlock construction.complement → V) → ℝ) :
    ℝ := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  exact ∑ sharedFrequency, ∑ residualFrequency,
    MainTheorem.Eq30.completeOuterTermTwoFourierCoeff
        construction hnormal B F outer
        (Sum.elim sharedFrequency residualFrequency) *
      weight (MainTheorem.Eq30.completeTermTwoLiveFrequency construction
        (Sum.elim sharedFrequency residualFrequency))

/-- Reindex any fixed-outer weighted M2 Fourier sum by the genuine K2 shared
and residual frequency coordinates. -/
theorem MainTheorem.Eq30.completeOuterSecondFourierSum_reindex
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (weight :
      (CompleteForm18Index A construction.removedBlock construction.complement → V) → ℝ) :
    MainTheorem.Eq30.completeOuterSecondWeightedFourierSum
        construction hnormal B F outer weight =
      MainTheorem.Eq30.completeOuterTermTwoWeightedFourierSum
        construction hnormal B F outer weight := by
  classical
  letI := construction.form18Fintype
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  letI : Fintype
      (CompleteSecondLiveIndex A construction.removedBlock construction.complement) :=
    Fintype.ofFinite _
  let Unsupported :=
    {coordinate : CompleteForm18Index A construction.removedBlock construction.complement //
      ¬NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate}
  letI : Fintype Unsupported := Fintype.ofFinite _
  let joinFrequency :
      (CompleteSecondLiveIndex A construction.removedBlock construction.complement → V) →
        (Unsupported → V) →
          (CompleteForm18Index A construction.removedBlock construction.complement → V) :=
    fun supported unsupported coordinate =>
      if h : NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate then
        supported ⟨coordinate, h⟩
      else
        unsupported ⟨coordinate, h⟩
  let splitFrequency :
      (CompleteForm18Index A construction.removedBlock construction.complement → V) ≃
        (CompleteSecondLiveIndex A construction.removedBlock construction.complement → V) ×
          (Unsupported → V) :=
    (Equiv.arrowCongr
        (Equiv.sumCompl
          (NormalForm.FirstThree.coreTailFullVariableIsSecondRow :
            CompleteForm18Index A construction.removedBlock construction.complement → Prop))
        (Equiv.refl V)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ V)
  have splitFrequency_symm_apply (frequency) :
      splitFrequency.symm frequency = joinFrequency frequency.1 frequency.2 := by
    rcases frequency with ⟨supported, unsupported⟩
    funext coordinate
    by_cases h : NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate
    · simp [splitFrequency, joinFrequency, h]
    · simp [splitFrequency, joinFrequency, h]
  have joinFrequency_zero (frequency) :
      joinFrequency frequency 0 =
        MainTheorem.Eq30.completeSecondLiveFrequencyExtension construction frequency := by
    funext coordinate
    by_cases h : NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate
    · simp [joinFrequency, MainTheorem.Eq30.completeSecondLiveFrequencyExtension, h]
    · simp [joinFrequency, MainTheorem.Eq30.completeSecondLiveFrequencyExtension, h]
  let coefficient := fun liveFrequency =>
    MainTheorem.Eq30.completeOuterSecondFourierCoeff
      construction hnormal B F outer liveFrequency
  have unsupportedSum (frequency) :
      (∑ unsupported : Unsupported → V,
          coefficient (joinFrequency frequency unsupported) *
            weight (joinFrequency frequency unsupported)) =
        coefficient (joinFrequency frequency 0) *
          weight (joinFrequency frequency 0) := by
    rw [Finset.sum_eq_single 0]
    · intro unsupported _ hunsupported
      have hexists : ∃ coordinate, unsupported coordinate ≠ 0 := by
        by_contra hzero
        apply hunsupported
        funext coordinate
        by_contra hcoordinate
        exact hzero ⟨coordinate, hcoordinate⟩
      obtain ⟨coordinate, hcoordinate⟩ := hexists
      unfold coefficient
      rw [MainTheorem.Eq30.completeOuterSecondFourierCoeff_eq_zero_of_not_supported
        construction hnormal B hB F outer (joinFrequency frequency unsupported)
        coordinate.1 coordinate.2]
      · simp
      · change (if h : NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate.1 then
          frequency ⟨coordinate.1, h⟩ else unsupported ⟨coordinate.1, h⟩) ≠ 0
        rw [dite_eq_right coordinate.2]
        exact hcoordinate
    · intro hzero
      simp at hzero
  let summand := fun liveFrequency => coefficient liveFrequency * weight liveFrequency
  unfold MainTheorem.Eq30.completeOuterSecondWeightedFourierSum
    MainTheorem.Eq30.completeOuterTermTwoWeightedFourierSum
  calc
    (∑ liveFrequency, coefficient liveFrequency * weight liveFrequency) =
        ∑ frequency, summand (splitFrequency.symm frequency) := by
      exact (Equiv.sum_comp splitFrequency.symm summand).symm
    _ = ∑ supportedFrequency, ∑ unsupportedFrequency,
          summand (joinFrequency supportedFrequency unsupportedFrequency) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro supportedFrequency _
      apply Finset.sum_congr rfl
      intro unsupportedFrequency _
      rw [splitFrequency_symm_apply]
    _ = ∑ supportedFrequency, summand (joinFrequency supportedFrequency 0) := by
      apply Finset.sum_congr rfl
      intro supportedFrequency _
      exact unsupportedSum supportedFrequency
    _ = ∑ sourceFrequency : construction.fourth.TermTwoSourceIndex → V,
          summand (MainTheorem.Eq30.completeTermTwoLiveFrequency
            construction sourceFrequency) := by
      rw [← Equiv.sum_comp construction.termTwoSupportedFrequencyEquiv]
      apply Finset.sum_congr rfl
      intro sourceFrequency _
      unfold MainTheorem.Eq30.completeTermTwoLiveFrequency
      rw [joinFrequency_zero]
    _ = _ := by
      let sourceSplit := Equiv.sumArrowEquivProdArrow
        construction.fourth.TermTwoSharedIndex
        construction.fourth.TermTwoResidualIndex V
      calc
        _ = ∑ frequency, summand
              (MainTheorem.Eq30.completeTermTwoLiveFrequency construction
                (sourceSplit.symm frequency)) := by
          exact (Equiv.sum_comp sourceSplit.symm fun sourceFrequency =>
            summand (MainTheorem.Eq30.completeTermTwoLiveFrequency
              construction sourceFrequency)).symm
        _ = _ := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro sharedFrequency _
          apply Finset.sum_congr rfl
          intro residualFrequency _
          rfl

end

end Grassmann.Pseudorandom
