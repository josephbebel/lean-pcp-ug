import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteLiveTargetGrouping
import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteLiveTargetProjection

/-!
# Shared-coordinate support of the signed M1/M3 live target

A nonzero signed M1/M3 target amplitude can occur only at the sum of two
transported outer-row frequencies.  Their genuine K2 projections have zero
shared component, so the target translates only the residual K2 frequency.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

namespace MainTheorem.Eq30

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- A target carrying nonzero signed M1/M3 amplitude has zero projection on
the shared K2 coordinates. -/
theorem firstThirdLiveAmplitude_sharedProjection_eq_zero
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (htarget : construction.firstThirdLiveAmplitude hnormal B F outer target ≠ 0)
    (shared : construction.fourth.TermTwoSharedIndex) :
    liveTargetK2 construction target (Sum.inl shared) = 0 := by
  classical
  letI := construction.form18Fintype
  letI := construction.termTwoSourceFintype
  have hsum :
      (∑ thirdSource : Fin idx.1 → V, ∑ firstSource : Fin idx.1 → V,
        completeRowSourceAmplitude construction hnormal B F 2 outer thirdSource *
          completeRowSourceAmplitude construction hnormal B F 0 outer firstSource *
            completeFirstThirdSourceTargetIndicator construction hnormal
              firstSource thirdSource target) ≠ 0 := by
    rw [← completeFirstThirdLiveAmplitude_eq_sourcePairSum
      construction hnormal B hB F outer target]
    exact htarget
  obtain ⟨thirdSource, _, hthird⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨firstSource, _, hsummand⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero hthird
  have hindicator : completeFirstThirdSourceTargetIndicator construction hnormal
      firstSource thirdSource target ≠ 0 := by
    intro hindicator
    rw [hindicator, mul_zero] at hsummand
    exact hsummand rfl
  have htarget_eq :
      completeRowLiveFrequency construction hnormal 0 firstSource +
        completeRowLiveFrequency construction hnormal 2 thirdSource = target := by
    by_contra hne
    unfold completeFirstThirdSourceTargetIndicator at hindicator
    rw [ite_eq_right hne] at hindicator
    exact hindicator rfl
  rw [← htarget_eq, liveTargetK2_add]
  change projectedRowTarget construction hnormal 0 firstSource (Sum.inl shared) +
      projectedRowTarget construction hnormal 2 thirdSource (Sum.inl shared) = 0
  rw [projectedOuterRowTarget_eq construction hnormal 0 (Or.inl rfl),
    projectedOuterRowTarget_eq construction hnormal 2 (Or.inr rfl)]
  rw [construction.termTwoTargetFrequency_shared_eq_zero hnormal 0 (Or.inl rfl),
    construction.termTwoTargetFrequency_shared_eq_zero hnormal 2 (Or.inr rfl)]
  simp

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
