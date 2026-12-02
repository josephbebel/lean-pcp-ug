import Probability.Average.Basic
import Probability.Average.Lemmas
import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteLiveTargetMass
import Probability.Average.SquareRootCauchy

/-!
# Complete equation-(30) correlation bound at the signed live boundary
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated

universe v

namespace MainTheorem.Eq30

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- Equation (30) is bounded by the outer averages of the signed M1/M3 live
square mass and the exact M2-times-affine-M4 live square mass. -/
theorem completeCorrelation_abs_le_liveMasses
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    |completeCorrelation construction F| ≤
      Real.sqrt
          (Probability.avg (fun outer : HVertex construction.OuterIndex V =>
            firstThirdLiveSquareMass construction hnormal B F outer)) *
        Real.sqrt
          (Probability.avg (fun outer : HVertex construction.OuterIndex V =>
            secondLiveSquareMass construction hnormal B F outer *
              fourthTargetSquareMass construction hnormal B F outer)) := by
  let firstMass := fun outer : HVertex construction.OuterIndex V =>
    firstThirdLiveSquareMass construction hnormal B F outer
  let secondMass := fun outer : HVertex construction.OuterIndex V =>
    secondLiveSquareMass construction hnormal B F outer *
      fourthTargetSquareMass construction hnormal B F outer
  have hfirst (outer) : 0 ≤ firstMass outer := by
    unfold firstMass firstThirdLiveSquareMass
    positivity
  have hsecond (outer) : 0 ≤ secondMass outer := by
    unfold secondMass secondLiveSquareMass fixedSharedSecondSquareMass
      fourthTargetSquareMass fourthLiveSquareMass fixedSharedFourthSquareMass
    positivity
  calc
    |completeCorrelation construction F| ≤
        Probability.avg (fun outer : HVertex construction.OuterIndex V =>
          |completeFixedOuterTargetPairing construction hnormal B F outer|) :=
      completeCorrelation_abs_le_targetPairingAverage
        construction hnormal B hB F hBasis
    _ ≤ Probability.avg (fun outer : HVertex construction.OuterIndex V =>
          Real.sqrt (firstMass outer) * Real.sqrt (secondMass outer)) := by
      apply Probability.avg_le_avg
      intro outer
      exact fixedOuterTargetPairing_abs_le_liveMasses
        construction hnormal B hB F outer
    _ ≤ Real.sqrt (Probability.avg firstMass) * Real.sqrt (Probability.avg secondMass) :=
      Probability.avg_sqrt_mul_sqrt_le_sqrt_avgs firstMass secondMass hfirst hsecond

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
