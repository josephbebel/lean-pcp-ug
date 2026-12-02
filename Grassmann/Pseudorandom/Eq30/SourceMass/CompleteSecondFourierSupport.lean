import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteOuterLive

/-!
# Fourier support of the completed second row

The complete M2 row uses exactly the form-(18) coordinates `{v,q,w,z}`.
Every physical M2 source frequency therefore vanishes off that semantic
support, and the corresponding fixed-outer live Fourier coefficient vanishes
whenever its target frequency is nonzero there.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated

universe v

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- A physical M2 source induces zero live frequency outside the semantic
second-row form-(18) support `{v,q,w,z}`. -/
theorem MainTheorem.Eq30.completeSecondLiveFrequency_zero
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (frequency : Fin idx.1 → V)
    (coordinate : CompleteForm18Index A construction.removedBlock construction.complement)
    (hcoordinate : ¬NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate) :
    MainTheorem.Eq30.completeRowLiveFrequency
        construction hnormal 1 frequency coordinate = 0 := by
  unfold MainTheorem.Eq30.completeRowLiveFrequency
  change dualFrequencyAction
      (MainTheorem.Boundary.commonAmbientCoeffMap construction.equation26Rows 1)
      frequency
        (construction.ambientIndexEquiv (Sum.inl (Sum.inl coordinate))) = 0
  apply construction.equation26SecondRow_frequency_zero
  simpa [completeBasis26IsSecondRow, completeQuotientBasisIsSecondRow]

/-- The fixed-outer Fourier coefficient of the completed physical M2 row. -/
noncomputable def MainTheorem.Eq30.completeOuterSecondFourierCoeff
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (liveFrequency : CompleteForm18Index A construction.removedBlock
      construction.complement → V) : ℝ :=
  MainTheorem.Eq30.completeOuterRowFourierCoeff
    construction hnormal B F 1 outer liveFrequency

/-- A fixed-outer M2 live Fourier coefficient vanishes if its target is
nonzero at any coordinate outside the exact M2 support. -/
theorem MainTheorem.Eq30.completeOuterSecondFourierCoeff_eq_zero_of_not_supported
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (liveFrequency : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (coordinate : CompleteForm18Index A construction.removedBlock
      construction.complement)
    (hcoordinate : ¬NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate)
    (hne : liveFrequency coordinate ≠ 0) :
    MainTheorem.Eq30.completeOuterSecondFourierCoeff
      construction hnormal B F outer liveFrequency = 0 := by
  unfold MainTheorem.Eq30.completeOuterSecondFourierCoeff
  rw [MainTheorem.Eq30.completeOuterRowFactor_fourierCoeff_eq_sourceFiber
    construction hnormal B hB F 1 outer]
  unfold MainTheorem.Eq30.completeRowSourceFiber deltaFiberValue
  apply Finset.sum_eq_zero
  intro source _
  rw [ite_eq_right]
  intro heq
  have hvalue := congrFun heq coordinate
  rw [MainTheorem.Eq30.completeSecondLiveFrequency_zero
    construction hnormal source coordinate hcoordinate] at hvalue
  exact hne hvalue.symm

end

end Grassmann.Pseudorandom
