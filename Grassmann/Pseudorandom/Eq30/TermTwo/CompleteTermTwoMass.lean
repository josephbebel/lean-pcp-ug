import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.SourceMass.CompleteRowParseval
import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoReindex

/-!
# K2 square-mass exhaustion for TR18-006 Lemma 7.3

The completed M2 Fourier mass is supported exactly on `{v,q,w,z}`.  The
genuine K2 change of coordinates therefore enumerates that mass exactly as a
nested sum over the shared and residual K2 frequencies.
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

/-- The fixed-outer M2 square mass enumerated in the paper's genuine K2
shared/residual coordinates. -/
noncomputable def MainTheorem.Eq30.completeOuterTermTwoFourierMass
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
  exact ∑ sharedFrequency, ∑ residualFrequency,
    MainTheorem.Eq30.completeOuterTermTwoFourierCoeff
        (A := A) (V := V) construction hnormal B F outer
        (Sum.elim sharedFrequency residualFrequency) ^ 2

/-- At fixed outer coordinates, the full completed M2 Fourier square mass is
exactly exhausted by the shared/residual K2 frequency split. -/
theorem MainTheorem.Eq30.completeOuterSecondFourierMass_eq_termTwoSum
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    MainTheorem.Eq30.completeOuterSecondFourierMass
        (A := A) (V := V) construction hnormal B F outer =
      MainTheorem.Eq30.completeOuterTermTwoFourierMass
        (A := A) (V := V) construction hnormal B F outer := by
  classical
  let weight := fun liveFrequency =>
    MainTheorem.Eq30.completeOuterSecondFourierCoeff
      (A := A) (V := V) construction hnormal B F outer liveFrequency
  have hreindex := MainTheorem.Eq30.completeOuterSecondFourierSum_reindex
    construction hnormal B hB F outer weight
  unfold MainTheorem.Eq30.completeOuterSecondWeightedFourierSum
    MainTheorem.Eq30.completeOuterTermTwoWeightedFourierSum at hreindex
  unfold MainTheorem.Eq30.completeOuterSecondFourierMass
    MainTheorem.Eq30.completeOuterRowFourierMass
    MainTheorem.Eq30.completeOuterTermTwoFourierMass
  simpa only [weight, pow_two,
    MainTheorem.Eq30.completeOuterSecondFourierCoeff,
    MainTheorem.Eq30.completeOuterTermTwoFourierCoeff] using hreindex

/-- Averaging the genuine K2 square mass over the outer H3/H4 coordinates
gives exactly the intrinsic zoom-square mass used in Lemma 7.3. -/
theorem MainTheorem.Eq30.completeOuterTermTwoFourierMass_avg_eq_zoomAvgSq
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        MainTheorem.Eq30.completeOuterTermTwoFourierMass
          construction hnormal B F outer) =
      Probability.avg (fun source : HVertex (Fin idx.1) V =>
        (theorem213ZoomLevelTable F idx source) ^ 2) := by
  calc
    Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        MainTheorem.Eq30.completeOuterTermTwoFourierMass
          construction hnormal B F outer) =
        Probability.avg (fun outer : HVertex construction.OuterIndex V =>
          MainTheorem.Eq30.completeOuterSecondFourierMass
            construction hnormal B F outer) := by
      apply congrArg Probability.avg
      funext outer
      exact (MainTheorem.Eq30.completeOuterSecondFourierMass_eq_termTwoSum
        construction hnormal B hB F outer).symm
    _ = _ := by
      unfold MainTheorem.Eq30.completeOuterSecondFourierMass
      exact MainTheorem.Eq30.completeOuterRowParseval_eq_zoomAvgSq
        construction hnormal B hB F 1

end

end Grassmann.Pseudorandom
