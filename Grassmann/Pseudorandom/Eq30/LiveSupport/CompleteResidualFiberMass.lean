import Grassmann.Pseudorandom.Eq30.SourceMass.CompleteSharedSourcePairing

/-!
# Section 5 fiber form of the Lemma 7.3 residual mass

Each translated M4 square in the fixed-shared residual product is replaced
by its exact completed Section 5 role/static fiber.  The M2 residual square
mass remains coupled to the same genuine K2 shared frequency.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm
open NormalForm.Generated
open scoped BigOperators

universe v

namespace MainTheorem.Eq30

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The fixed-shared residual Term2 mass with each M4 square expressed as
its completed Section 5 role/static fiber. -/
noncomputable def fourthSecondFiberMass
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
          ∑ fourthShared : Eq29.ClearedFrequency.TermTwoShared V
              construction.fourth.n1 construction.fourth.n3 construction.fourth.n5
              (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap)),
            construction.termTwoFourthFiberMass hnormal B F outer fourthShared
              (completeTermTwoLiveFrequency construction
                (Sum.elim sharedFrequency
                  (residualFrequency + fun index =>
                    completeTermTwoPairTarget construction hnormal
                      firstSource thirdSource (Sum.inr index))))
              (completeTermTwoTargetRemainder construction hnormal
                firstSource thirdSource)

/-- Exact replacement of every translated M4 residual square by its completed
Section 5 role/static fiber mass. -/
theorem fourthSecondResidualMass_eq_fiberMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    fourthSecondResidualMass construction hnormal B F outer =
      fourthSecondFiberMass construction hnormal B F outer := by
  classical
  letI := construction.termTwoSourceFintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  unfold fourthSecondResidualMass fourthSecondFiberMass
  apply Finset.sum_congr rfl
  intro sharedFrequency _
  apply Finset.sum_congr rfl
  intro thirdSource _
  apply Finset.sum_congr rfl
  intro firstSource _
  apply congrArg (fun value : ℝ =>
    (∑ residualFrequency,
      completeOuterTermTwoFourierCoeff construction hnormal B F outer
        (Sum.elim sharedFrequency residualFrequency) ^ 2) * value)
  apply Finset.sum_congr rfl
  intro residualFrequency _
  unfold completeOuterFourthCosetCoefficient
  rw [← construction.termTwoFourthFiberMass_eq hnormal B hB F outer]

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
