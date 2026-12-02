import Grassmann.Pseudorandom.Eq30.SourceMass.CompleteSecondMass
import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoFiber

/-!
# Section 5 fiber form of the affine M4 live square mass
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

/-- The affine M4 target mass with every square written as its exact completed
Section 5 role/static fiber. -/
noncomputable def fourthTargetFiberMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) : ℝ := by
  classical
  letI := construction.form18Fintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  exact ∑ target, ∑ sharedFrequency, ∑ residualFrequency,
    ∑ fourthShared : Eq29.ClearedFrequency.TermTwoShared V
        construction.fourth.n1 construction.fourth.n3 construction.fourth.n5
        (Module.finrank F2 (LinearMap.range construction.fourth.a7GraphMap)),
      construction.termTwoFourthFiberMass hnormal B F outer fourthShared
        (completeTermTwoLiveFrequency construction
          (Sum.elim sharedFrequency
            (residualFrequency + fun index =>
              liveTargetK2 construction target (Sum.inr index))))
        (liveTargetRemainder construction target)

/-- Every affine M4 target square is exactly its completed Section 5
role/static fiber mass. -/
theorem fourthTargetSquareMass_eq_fiberMass
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V) :
    fourthTargetSquareMass construction hnormal B F outer =
      fourthTargetFiberMass construction hnormal B F outer := by
  classical
  letI := construction.form18Fintype
  letI := construction.termTwoSharedFintype
  letI := construction.termTwoResidualFintype
  unfold fourthTargetSquareMass fourthLiveSquareMass
    fixedSharedFourthSquareMass fourthTargetFiberMass
  apply Finset.sum_congr rfl
  intro target _
  apply Finset.sum_congr rfl
  intro sharedFrequency _
  apply Finset.sum_congr rfl
  intro residualFrequency _
  unfold fourthAffineCoefficient
  rw [← construction.termTwoFourthFiberMass_eq hnormal B hB F outer]

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
