import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.SourceMass.CompleteSourcePairing
import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoTranslation

/-!
# Shared-frequency form of the Lemma 7.3 source pairing

The signed fixed-outer source pairing is reordered so that the genuine K2
shared frequency is outermost.  The M2/M4 residual convolution can then be
bounded at fixed shared frequency without introducing cross-shared terms.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated
open scoped BigOperators

universe v

namespace MainTheorem.Eq30

/-- Rotate a finite two-source sum past a third finite sum after distributing
the source-dependent scalar factor. -/
theorem sum_sum_mul_sum_rotate
    {First Third Shared : Type*}
    [Fintype First] [Fintype Third] [Fintype Shared]
    (sourceFactor : Third → First → ℝ)
    (sharedFactor : Third → First → Shared → ℝ) :
    (∑ third, ∑ first,
        sourceFactor third first * ∑ shared, sharedFactor third first shared) =
      ∑ shared, ∑ third, ∑ first,
        sourceFactor third first * sharedFactor third first shared := by
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ third, ∑ shared, ∑ first,
        sourceFactor third first * sharedFactor third first shared := by
      apply Finset.sum_congr rfl
      intro third _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

/-- Three-index signed Cauchy--Schwarz, stated in the nested sum order used by
the shared-frequency source pairing. -/
theorem abs_sum_sum_sum_mul_le_sqrt_masses
    {First Third Shared : Type*}
    [Fintype First] [Fintype Third] [Fintype Shared]
    (firstFactor secondFactor : Shared → Third → First → ℝ) :
    |∑ shared, ∑ third, ∑ first,
        firstFactor shared third first * secondFactor shared third first| ≤
      √(∑ shared, ∑ third, ∑ first, firstFactor shared third first ^ 2) *
        √(∑ shared, ∑ third, ∑ first, secondFactor shared third first ^ 2) := by
  have h := two_factor_sum_mul_abs_le_sqrt_sums
    (X := Shared × (Third × First))
    (fun index => firstFactor index.1 index.2.1 index.2.2)
    (fun index => secondFactor index.1 index.2.1 index.2.2)
  simpa only [Fintype.sum_prod_type] using h

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The fixed-outer signed source pairing with the retained K2 shared
frequency exposed as its outer summation variable. -/
noncomputable def sharedSourcePairing
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  exact ∑ sharedFrequency,
    ∑ thirdSource : Fin idx.1 → V, ∑ firstSource : Fin idx.1 → V,
      completeRowSourceAmplitude construction hnormal B F 2 outer thirdSource *
        completeRowSourceAmplitude construction hnormal B F 0 outer firstSource *
          completeTermTwoFixedSharedAmplitude construction hnormal B F outer
            firstSource thirdSource sharedFrequency

/-- The M1/M3 square mass produced by Cauchy--Schwarz on the signed shared
source pairing. -/
noncomputable def firstThirdSourceMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  exact ∑ _sharedFrequency : construction.fourth.TermTwoSharedIndex → V,
    ∑ thirdSource : Fin idx.1 → V, ∑ firstSource : Fin idx.1 → V,
      (completeRowSourceAmplitude construction hnormal B F 2 outer thirdSource *
        completeRowSourceAmplitude construction hnormal B F 0 outer firstSource) ^ 2

/-- The fixed-shared M4/M2 square mass produced by Cauchy--Schwarz on the
signed shared source pairing. -/
noncomputable def fourthSecondSharedMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  exact ∑ sharedFrequency,
    ∑ thirdSource : Fin idx.1 → V, ∑ firstSource : Fin idx.1 → V,
      completeTermTwoFixedSharedAmplitude construction hnormal B F outer
        firstSource thirdSource sharedFrequency ^ 2

/-- Aggregate Cauchy--Schwarz for the actual fixed-outer signed source
pairing, after the genuine K2 shared frequency has been exposed. -/
theorem sharedSourcePairing_abs_le_sqrt_masses
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    |sharedSourcePairing construction hnormal B F outer| ≤
      √(firstThirdSourceMass construction hnormal B F outer) *
        √(fourthSecondSharedMass construction hnormal B F outer) := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  unfold sharedSourcePairing firstThirdSourceMass fourthSecondSharedMass
  exact abs_sum_sum_sum_mul_le_sqrt_masses
    (fun _sharedFrequency thirdSource firstSource =>
      completeRowSourceAmplitude construction hnormal B F 2 outer thirdSource *
        completeRowSourceAmplitude construction hnormal B F 0 outer firstSource)
    (fun sharedFrequency thirdSource firstSource =>
      completeTermTwoFixedSharedAmplitude construction hnormal B F outer
        firstSource thirdSource sharedFrequency)

/-- The residual M2-square times translated M4-square mass obtained after
fixed-shared Cauchy--Schwarz in Lemma 7.3. -/
noncomputable def fourthSecondResidualMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  exact ∑ sharedFrequency,
    ∑ thirdSource : Fin idx.1 → V, ∑ firstSource : Fin idx.1 → V,
      (∑ residualFrequency,
          completeOuterTermTwoFourierCoeff construction hnormal B F outer
            (Sum.elim sharedFrequency residualFrequency) ^ 2) *
        ∑ residualFrequency,
          completeOuterFourthCosetCoefficient construction hnormal B F outer
              firstSource thirdSource
              (Sum.elim sharedFrequency
                (residualFrequency + fun index =>
                  completeTermTwoPairTarget construction hnormal
                    firstSource thirdSource (Sum.inr index))) ^ 2

/-- The M4/M2 square mass in the signed source pairing is bounded by the
paper's residual product mass, with the shared K2 coordinate fixed. -/
theorem fourthSecondSharedMass_le_residualMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    fourthSecondSharedMass construction hnormal B F outer ≤
      fourthSecondResidualMass construction hnormal B F outer := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  unfold fourthSecondSharedMass fourthSecondResidualMass
  apply Finset.sum_le_sum
  intro sharedFrequency _
  apply Finset.sum_le_sum
  intro thirdSource _
  apply Finset.sum_le_sum
  intro firstSource _
  exact completeTermTwoFixedSharedAmplitude_sq_le construction hnormal B F outer
    firstSource thirdSource sharedFrequency

/-- Exact finite Fubini exposing the common K2 shared frequency in the signed
fixed-outer source pairing. -/
theorem completeFixedOuterSourcePairing_eq_sharedSourcePairing
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    completeFixedOuterSourcePairing construction hnormal B F outer =
      sharedSourcePairing construction hnormal B F outer := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  let sourceFactor := fun (thirdSource firstSource : Fin idx.1 → V) =>
      completeRowSourceAmplitude construction hnormal B F 2 outer thirdSource *
        completeRowSourceAmplitude construction hnormal B F 0 outer firstSource
  let sharedFactor := fun (thirdSource firstSource : Fin idx.1 → V)
      (sharedFrequency : construction.fourth.TermTwoSharedIndex → V) =>
    completeTermTwoFixedSharedAmplitude construction hnormal B F outer
      firstSource thirdSource sharedFrequency
  change (∑ thirdSource, ∑ firstSource,
      sourceFactor thirdSource firstSource *
        completeFourthSecondLiveAmplitude construction hnormal B F outer
          (completeRowLiveFrequency construction hnormal 0 firstSource +
            completeRowLiveFrequency construction hnormal 2 thirdSource)) =
    ∑ sharedFrequency, ∑ thirdSource, ∑ firstSource,
      sourceFactor thirdSource firstSource *
        sharedFactor thirdSource firstSource sharedFrequency
  have htarget (thirdSource firstSource : Fin idx.1 → V) :
      completeFourthSecondLiveAmplitude construction hnormal B F outer
          (completeRowLiveFrequency construction hnormal 0 firstSource +
            completeRowLiveFrequency construction hnormal 2 thirdSource) =
        ∑ sharedFrequency, sharedFactor thirdSource firstSource sharedFrequency := by
    rw [completeFourthSecondLiveAmplitude_eq_sharedConvolution
      construction hnormal B hB F outer]
    unfold completeTermTwoSharedConvolution
    rfl
  simp_rw [htarget]
  exact sum_sum_mul_sum_rotate sourceFactor sharedFactor

/-- The actual fixed-outer signed source pairing is bounded by the M1/M3
source mass and the residual fixed-shared M4/M2 mass. -/
theorem completeFixedOuterSourcePairing_abs_le_residualMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    |completeFixedOuterSourcePairing construction hnormal B F outer| ≤
      √(firstThirdSourceMass construction hnormal B F outer) *
        √(fourthSecondResidualMass construction hnormal B F outer) := by
  rw [completeFixedOuterSourcePairing_eq_sharedSourcePairing
    construction hnormal B hB F outer]
  calc
    |sharedSourcePairing construction hnormal B F outer| ≤
        √(firstThirdSourceMass construction hnormal B F outer) *
          √(fourthSecondSharedMass construction hnormal B F outer) :=
      sharedSourcePairing_abs_le_sqrt_masses construction hnormal B F outer
    _ ≤ √(firstThirdSourceMass construction hnormal B F outer) *
          √(fourthSecondResidualMass construction hnormal B F outer) := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.sqrt_le_sqrt
          (fourthSecondSharedMass_le_residualMass construction hnormal B F outer)
      · exact Real.sqrt_nonneg _

/-- The complete equation-(30) correlation is bounded by the outer average
of the M1/M3 source mass and fixed-shared residual M4/M2 mass. -/
theorem completeCorrelation_abs_le_sourceResidualAverage
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    |completeCorrelation construction F| ≤
      Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        √(firstThirdSourceMass construction hnormal B F outer) *
          √(fourthSecondResidualMass construction hnormal B F outer)) := by
  calc
    |completeCorrelation construction F| ≤
        Probability.avg (fun outer : HVertex construction.OuterIndex V =>
          |completeFixedOuterTargetPairing construction hnormal B F outer|) :=
      completeCorrelation_abs_le_targetPairingAverage
        construction hnormal B hB F hBasis
    _ ≤ _ := by
      apply Probability.avg_le_avg
      intro outer
      rw [completeFixedOuterTargetPairing_eq_sourcePairing
        construction hnormal B hB F outer]
      exact completeFixedOuterSourcePairing_abs_le_residualMass
        construction hnormal B hB F outer

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
