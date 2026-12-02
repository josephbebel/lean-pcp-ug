import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteLiveCorrelation
import Grassmann.Pseudorandom.Eq30.SourceMass.CompleteRowParseval

/-!
# Parseval endpoint for the completed M2 live square mass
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

/-- The genuine K2 M2 square mass is exactly the full supported live Fourier
mass of the completed second row. -/
theorem secondLiveSquareMass_eq_outerSecondFourierMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    secondLiveSquareMass construction hnormal B F outer =
      completeOuterSecondFourierMass construction hnormal B F outer := by
  let coefficient := fun liveFrequency =>
    completeOuterSecondFourierCoeff construction hnormal B F outer liveFrequency
  have hreindex := completeOuterSecondFourierSum_reindex
    construction hnormal B hB F outer coefficient
  unfold completeOuterSecondWeightedFourierSum
    completeOuterTermTwoWeightedFourierSum at hreindex
  unfold secondLiveSquareMass fixedSharedSecondSquareMass
    completeOuterSecondFourierMass completeOuterRowFourierMass
  simpa only [coefficient, completeOuterTermTwoFourierCoeff,
    completeOuterSecondFourierCoeff, pow_two] using hreindex.symm

/-- Averaging the genuine K2 M2 square mass over the fixed outer coordinates
gives the intrinsic zoom-level Fourier square mass. -/
theorem avg_secondLiveSquareMass_eq_zoomAvgSq
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        secondLiveSquareMass construction hnormal B F outer) =
      Probability.avg (fun source : HVertex (Fin idx.1) V =>
        theorem213ZoomLevelTable F idx source ^ 2) := by
  simp_rw [secondLiveSquareMass_eq_outerSecondFourierMass
    construction hnormal B hB F]
  exact completeOuterRowParseval_eq_zoomAvgSq construction hnormal B hB F 1

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
