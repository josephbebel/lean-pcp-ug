import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoCauchy
import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoFixedShared

/-!
# Affine K2 translation for Lemma 7.3

The combined M1/M3 live target need not lie entirely in the M2 support.
Its K2 projection translates the genuine M2 source frequency, while the
unsupported component remains as a fixed affine offset in the M4 coefficient.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated

universe v

section


variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The embedding of genuine K2 frequencies into completed live frequencies
preserves addition. -/
theorem MainTheorem.Eq30.completeTermTwoLiveFrequency_add
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (left right : construction.fourth.TermTwoSourceIndex → V) :
    MainTheorem.Eq30.completeTermTwoLiveFrequency construction (left + right) =
      MainTheorem.Eq30.completeTermTwoLiveFrequency construction left +
        MainTheorem.Eq30.completeTermTwoLiveFrequency construction right := by
  classical
  letI := construction.termTwoSourceFintype
  letI : Fintype
      (CompleteSecondLiveIndex A construction.removedBlock construction.complement) :=
    Fintype.ofFinite _
  have hsupported :
      construction.termTwoSupportedFrequencyEquiv (left + right) =
        construction.termTwoSupportedFrequencyEquiv left +
          construction.termTwoSupportedFrequencyEquiv right := by
    unfold CompleteBasis26.termTwoSupportedFrequencyEquiv
    exact dualFrequencyAction_add
      construction.fourth.termTwoSupportedCoordinateEquiv.toLinearMap left right
  unfold MainTheorem.Eq30.completeTermTwoLiveFrequency
  rw [hsupported]
  unfold MainTheorem.Eq30.completeSecondLiveFrequencyExtension
  funext coordinate
  by_cases hcoordinate :
      NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate
  · simp [hcoordinate]
  · simp [hcoordinate]

/-- The genuine K2 coordinate target contributed by one M1/M3 source pair. -/
noncomputable def MainTheorem.Eq30.completeTermTwoPairTarget
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (firstSource thirdSource : Fin idx.1 → V) :
    construction.fourth.TermTwoSourceIndex → V :=
  dualFrequencyAction (construction.termTwoTargetCoordinateMap hnormal 0) firstSource +
    dualFrequencyAction (construction.termTwoTargetCoordinateMap hnormal 2) thirdSource

/-- The part of the M1/M3 live target outside its embedded K2 projection. -/
noncomputable def MainTheorem.Eq30.completeTermTwoTargetRemainder
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (firstSource thirdSource : Fin idx.1 → V) :
    CompleteForm18Index A construction.removedBlock construction.complement → V :=
  MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 0 firstSource +
    MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 2 thirdSource -
      MainTheorem.Eq30.completeTermTwoLiveFrequency construction
        (MainTheorem.Eq30.completeTermTwoPairTarget
          construction hnormal firstSource thirdSource)

/-- The fixed-outer M4 coefficient on the affine coset determined by an
M1/M3 source pair. -/
noncomputable def MainTheorem.Eq30.completeOuterFourthCosetCoefficient
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (firstSource thirdSource : Fin idx.1 → V)
    (frequency : construction.fourth.TermTwoSourceIndex → V) : ℝ :=
  MainTheorem.Eq30.completeOuterRowFourierCoeff construction hnormal B F 3 outer
    (MainTheorem.Eq30.completeTermTwoLiveFrequency construction frequency +
      MainTheorem.Eq30.completeTermTwoTargetRemainder
        construction hnormal firstSource thirdSource)

/-- Translating a K2 source frequency by the genuine M1/M3 target gives the
actual translated M4 live coefficient, including its fixed unsupported
component. -/
theorem MainTheorem.Eq30.completeOuterFourthCoefficient_translate_pairTarget
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (firstSource thirdSource : Fin idx.1 → V)
    (frequency : construction.fourth.TermTwoSourceIndex → V) :
    MainTheorem.Eq30.completeOuterFourthCosetCoefficient
        construction hnormal B F outer firstSource thirdSource
          (frequency + MainTheorem.Eq30.completeTermTwoPairTarget
            construction hnormal firstSource thirdSource) =
      MainTheorem.Eq30.completeOuterRowFourierCoeff construction hnormal B F 3 outer
        (MainTheorem.Eq30.completeTermTwoLiveFrequency construction frequency +
          (MainTheorem.Eq30.completeRowLiveFrequency
              construction hnormal 0 firstSource +
            MainTheorem.Eq30.completeRowLiveFrequency
              construction hnormal 2 thirdSource)) := by
  unfold MainTheorem.Eq30.completeOuterFourthCosetCoefficient
    MainTheorem.Eq30.completeTermTwoTargetRemainder
  rw [MainTheorem.Eq30.completeTermTwoLiveFrequency_add]
  congr 1
  funext coordinate
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

/-- The M4/M2 residual convolution at one fixed genuine K2 shared
frequency and one M1/M3 source pair. -/
noncomputable def MainTheorem.Eq30.completeTermTwoFixedSharedAmplitude
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    [Fintype construction.fourth.TermTwoResidualIndex]
    [DecidableEq construction.fourth.TermTwoResidualIndex]
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (firstSource thirdSource : Fin idx.1 → V)
    (sharedFrequency : construction.fourth.TermTwoSharedIndex → V) : ℝ :=
  ∑ residualFrequency,
    MainTheorem.Eq30.completeOuterTermTwoFourierCoeff
        construction hnormal B F outer
          (Sum.elim sharedFrequency residualFrequency) *
      MainTheorem.Eq30.completeOuterFourthCosetCoefficient
        construction hnormal B F outer firstSource thirdSource
          (Sum.elim sharedFrequency residualFrequency +
            MainTheorem.Eq30.completeTermTwoPairTarget
              construction hnormal firstSource thirdSource)

/-- The actual M4/M2 convolution summed over the retained K2 shared
frequency, with its residual convolution still visible. -/
noncomputable def MainTheorem.Eq30.completeTermTwoSharedConvolution
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (firstSource thirdSource : Fin idx.1 → V) : ℝ := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  exact ∑ sharedFrequency,
    MainTheorem.Eq30.completeTermTwoFixedSharedAmplitude
      construction hnormal B F outer firstSource thirdSource sharedFrequency

/-- The translated fixed-outer M4/M2 live amplitude is exactly its genuine
K2 shared-frequency sum of residual convolutions. -/
theorem MainTheorem.Eq30.completeFourthSecondLiveAmplitude_eq_sharedConvolution
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (firstSource thirdSource : Fin idx.1 → V) :
    MainTheorem.Eq30.completeFourthSecondLiveAmplitude construction hnormal B F outer
        (MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 0 firstSource +
          MainTheorem.Eq30.completeRowLiveFrequency construction hnormal 2 thirdSource) =
      MainTheorem.Eq30.completeTermTwoSharedConvolution
        construction hnormal B F outer firstSource thirdSource := by
  rw [MainTheorem.Eq30.completeFourthSecondLiveAmplitude_eq_termTwoSum
    construction hnormal B hB F outer]
  unfold MainTheorem.Eq30.completeOuterTermTwoWeightedFourierSum
    MainTheorem.Eq30.completeTermTwoSharedConvolution
    MainTheorem.Eq30.completeTermTwoFixedSharedAmplitude
  apply Finset.sum_congr rfl
  intro sharedFrequency _
  apply Finset.sum_congr rfl
  intro residualFrequency _
  rw [MainTheorem.Eq30.completeOuterFourthCoefficient_translate_pairTarget]

/-- Lemma 7.3 Cauchy--Schwarz for the actual fixed-outer M4/M2 convolution,
with the shared K2 frequency retained and only the residual frequency summed. -/
theorem MainTheorem.Eq30.completeTermTwoFixedSharedAmplitude_sq_le
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    [Fintype construction.fourth.TermTwoResidualIndex]
    [DecidableEq construction.fourth.TermTwoResidualIndex]
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (firstSource thirdSource : Fin idx.1 → V)
    (sharedFrequency : construction.fourth.TermTwoSharedIndex → V) :
    MainTheorem.Eq30.completeTermTwoFixedSharedAmplitude
          construction hnormal B F outer firstSource thirdSource sharedFrequency ^ 2 ≤
      (∑ residualFrequency,
          MainTheorem.Eq30.completeOuterTermTwoFourierCoeff
              construction hnormal B F outer
                (Sum.elim sharedFrequency residualFrequency) ^ 2) *
        ∑ residualFrequency,
          MainTheorem.Eq30.completeOuterFourthCosetCoefficient
              construction hnormal B F outer firstSource thirdSource
              (Sum.elim sharedFrequency
                (residualFrequency + fun index =>
                  MainTheorem.Eq30.completeTermTwoPairTarget
                    construction hnormal firstSource thirdSource (Sum.inr index))) ^ 2 := by
  unfold MainTheorem.Eq30.completeTermTwoFixedSharedAmplitude
    MainTheorem.Eq30.completeTermTwoPairTarget
  apply MainTheorem.Eq30.fixedSharedCauchy
  intro shared
  simp only [Pi.add_apply]
  rw [construction.termTwoTargetFrequency_shared_eq_zero
      hnormal 0 (Or.inl rfl),
    construction.termTwoTargetFrequency_shared_eq_zero
      hnormal 2 (Or.inr rfl)]
  simp

end

end Grassmann.Pseudorandom
