import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteLiveTargetSupport
import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoTranslation

/-!
# Fixed-shared Cauchy--Schwarz for signed live targets

The genuine K2 projection of a completed target translates the M2 frequency.
The complementary live coordinates remain as a fixed affine M4 offset.  This
is the live-target form of the Lemma 7.3 Cauchy--Schwarz step.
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

/-- The fixed-outer M4 coefficient on the affine K2 coset determined by a
completed live target. -/
noncomputable def fourthAffineCoefficient
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (frequency : construction.fourth.TermTwoSourceIndex → V) : ℝ :=
  completeOuterRowFourierCoeff construction hnormal B F 3 outer
    (completeTermTwoLiveFrequency construction frequency +
      liveTargetRemainder construction target)

/-- Shifting the affine K2 coordinate by a target's projection gives the
actual M4 coefficient translated by the full completed live target. -/
theorem fourthAffineCoefficient_translate
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (frequency : construction.fourth.TermTwoSourceIndex → V) :
    fourthAffineCoefficient construction hnormal B F outer target
        (frequency + liveTargetK2 construction target) =
      completeOuterRowFourierCoeff construction hnormal B F 3 outer
        (completeTermTwoLiveFrequency construction frequency + target) := by
  unfold fourthAffineCoefficient
  rw [completeTermTwoLiveFrequency_add]
  congr 1
  rw [add_assoc, liveTargetK2_add_remainder]

/-- The residual M4/M2 convolution at one fixed genuine K2 shared frequency
and one completed live target. -/
noncomputable def fixedSharedLiveAmplitude
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (sharedFrequency : construction.fourth.TermTwoSharedIndex → V) : ℝ := by
  classical
  letI := construction.termTwoResidualFintype
  exact ∑ residualFrequency,
    completeOuterTermTwoFourierCoeff construction hnormal B F outer
        (Sum.elim sharedFrequency residualFrequency) *
      fourthAffineCoefficient construction hnormal B F outer target
        (Sum.elim sharedFrequency residualFrequency +
          liveTargetK2 construction target)

/-- The full K2 convolution, split into its shared and residual frequencies,
for one completed live target. -/
noncomputable def liveTargetTermTwoConvolution
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) : ℝ := by
  classical
  letI := construction.termTwoSharedFintype
  exact ∑ sharedFrequency,
    fixedSharedLiveAmplitude construction hnormal B F outer target sharedFrequency

/-- The original M4/M2 live amplitude is exactly its genuine K2
shared/residual convolution with the target's affine remainder retained. -/
theorem fourthSecondLiveAmplitude_eq_liveTargetConvolution
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    completeFourthSecondLiveAmplitude construction hnormal B F outer target =
      liveTargetTermTwoConvolution construction hnormal B F outer target := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  rw [completeFourthSecondLiveAmplitude_eq_termTwoSum
    construction hnormal B hB F outer]
  unfold completeOuterTermTwoWeightedFourierSum liveTargetTermTwoConvolution
    fixedSharedLiveAmplitude
  apply Finset.sum_congr rfl
  intro sharedFrequency _
  apply Finset.sum_congr rfl
  intro residualFrequency _
  rw [fourthAffineCoefficient_translate]

/-- The M2 residual square mass at one fixed shared K2 frequency. -/
noncomputable def fixedSharedSecondSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (sharedFrequency : construction.fourth.TermTwoSharedIndex → V) : ℝ := by
  classical
  letI := construction.termTwoResidualFintype
  exact ∑ residualFrequency,
    completeOuterTermTwoFourierCoeff construction hnormal B F outer
      (Sum.elim sharedFrequency residualFrequency) ^ 2

/-- The affine M4 residual square mass at one fixed shared K2 frequency and
completed live target. -/
noncomputable def fixedSharedFourthSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (sharedFrequency : construction.fourth.TermTwoSharedIndex → V) : ℝ := by
  classical
  letI := construction.termTwoResidualFintype
  exact ∑ residualFrequency,
    fourthAffineCoefficient construction hnormal B F outer target
      (Sum.elim sharedFrequency
        (residualFrequency + fun index =>
          liveTargetK2 construction target (Sum.inr index))) ^ 2

/-- The full fixed-outer M2 square mass in genuine K2 coordinates. -/
noncomputable def secondLiveSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.termTwoSharedFintype
  exact ∑ sharedFrequency,
    fixedSharedSecondSquareMass construction hnormal B F outer sharedFrequency

/-- The full fixed-outer affine M4 square mass for one completed live target,
with the K2 shared coordinate retained outside the residual square. -/
noncomputable def fourthLiveSquareMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) : ℝ := by
  classical
  letI := construction.termTwoSharedFintype
  exact ∑ sharedFrequency,
    fixedSharedFourthSquareMass construction hnormal B F outer target sharedFrequency

/-- At a target with zero shared K2 projection, Cauchy--Schwarz acts only on
the residual frequency while the shared frequency remains fixed. -/
theorem fixedSharedLiveAmplitude_sq_le
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (hshared : ∀ shared,
      liveTargetK2 construction target (Sum.inl shared) = 0)
    (sharedFrequency : construction.fourth.TermTwoSharedIndex → V) :
    fixedSharedLiveAmplitude construction hnormal B F outer target
          sharedFrequency ^ 2 ≤
      fixedSharedSecondSquareMass construction hnormal B F outer sharedFrequency *
        fixedSharedFourthSquareMass construction hnormal B F outer target
          sharedFrequency := by
  classical
  letI := construction.termTwoResidualFintype
  unfold fixedSharedLiveAmplitude fixedSharedSecondSquareMass
    fixedSharedFourthSquareMass
  exact fixedSharedCauchy (liveTargetK2 construction target) hshared sharedFrequency
    (completeOuterTermTwoFourierCoeff construction hnormal B F outer)
    (fourthAffineCoefficient construction hnormal B F outer target)

/-- Cauchy--Schwarz over the genuine K2 shared/residual product bounds the
M4/M2 convolution by its exact M2 and affine M4 square masses. -/
theorem liveTargetTermTwoConvolution_sq_le
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (hshared : ∀ shared,
      liveTargetK2 construction target (Sum.inl shared) = 0) :
    liveTargetTermTwoConvolution construction hnormal B F outer target ^ 2 ≤
      secondLiveSquareMass construction hnormal B F outer *
        fourthLiveSquareMass construction hnormal B F outer target := by
  classical
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  unfold liveTargetTermTwoConvolution fixedSharedLiveAmplitude
    secondLiveSquareMass fixedSharedSecondSquareMass fourthLiveSquareMass
    fixedSharedFourthSquareMass
  simp_rw [sumElim_add_of_shared_zero
    (liveTargetK2 construction target) hshared]
  have h := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset
      ((construction.fourth.TermTwoSharedIndex → V) ×
        (construction.fourth.TermTwoResidualIndex → V)))
    (fun frequency =>
      completeOuterTermTwoFourierCoeff construction hnormal B F outer
        (Sum.elim frequency.1 frequency.2))
    (fun frequency =>
      fourthAffineCoefficient construction hnormal B F outer target
        (Sum.elim frequency.1
          (frequency.2 + fun index =>
            liveTargetK2 construction target (Sum.inr index))))
  simpa only [Fintype.sum_prod_type] using h

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
