import Probability.Average.Basic
import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteResidualFiberMass
import Probability.Average.SquareRootCauchy

/-!
# Diagnostic correlation bound after expanding live Fourier fibers

The fixed-outer Section 5 fiber bound is inserted into the actual complete
correlation, and normalized Cauchy--Schwarz separates two source-expanded
masses.  This bound is mathematically valid, but it is not the paper endpoint:
expanding M1/M3 live coefficients before Cauchy--Schwarz loses their signed
fiber cancellation.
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

/-- Diagnostic complete-correlation bound by source-expanded M1/M3 and
Section 5 M4/M2 masses.  The final paper route must remain at live-frequency
level until the M1/M3 Fourier squares have formed. -/
theorem completeCorrelation_abs_le_sqrt_avg_fiberMasses
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    |completeCorrelation construction F| ≤
      √(Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        firstThirdSourceMass construction hnormal B F outer)) *
      √(Probability.avg (fun outer : HVertex construction.OuterIndex V =>
        fourthSecondFiberMass construction hnormal B F outer)) := by
  let firstMass := fun outer : HVertex construction.OuterIndex V =>
    firstThirdSourceMass construction hnormal B F outer
  let secondMass := fun outer : HVertex construction.OuterIndex V =>
    fourthSecondFiberMass construction hnormal B F outer
  have hfirst (outer) : 0 ≤ firstMass outer := by
    unfold firstMass firstThirdSourceMass
    positivity
  have hsecond (outer) : 0 ≤ secondMass outer := by
    unfold secondMass
    rw [← fourthSecondResidualMass_eq_fiberMass construction hnormal B hB F outer]
    unfold fourthSecondResidualMass
    positivity
  calc
    |completeCorrelation construction F| ≤
        Probability.avg (fun outer : HVertex construction.OuterIndex V =>
          √(firstMass outer) *
            √(fourthSecondResidualMass construction hnormal B F outer)) :=
      completeCorrelation_abs_le_sourceResidualAverage
        construction hnormal B hB F hBasis
    _ = Probability.avg (fun outer : HVertex construction.OuterIndex V =>
          √(firstMass outer) * √(secondMass outer)) := by
      apply congrArg Probability.avg
      funext outer
      unfold secondMass
      rw [fourthSecondResidualMass_eq_fiberMass construction hnormal B hB F outer]
    _ ≤ √(Probability.avg firstMass) * √(Probability.avg secondMass) :=
      Probability.avg_sqrt_mul_sqrt_le_sqrt_avgs firstMass secondMass hfirst hsecond

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
