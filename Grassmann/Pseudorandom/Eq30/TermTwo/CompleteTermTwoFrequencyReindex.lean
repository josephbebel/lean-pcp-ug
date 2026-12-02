import Grassmann.Pseudorandom.Eq30.LiveSupport.CompleteOuterLive
import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.CompleteSecondCoordinateBasis

/-!
# Frequency reindexing for TR18-006 Lemma 7.3

The K2 source basis induces a bijection between arbitrary K2 frequencies and
frequencies on the exact semantic support of the completed M2 row.  This is
the exact finite change of variables used before the shared/residual split.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated

universe v

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The canonical finite structure on genuine K2 source coordinates. -/
@[reducible] noncomputable def NormalForm.Generated.CompleteBasis26.termTwoSourceFintype
    (construction : CompleteBasis26 A) :
    Fintype construction.fourth.TermTwoSourceIndex :=
  FiniteDimensional.fintypeBasisIndex construction.fourth.termTwoSourceBasis

/-- The finite structure on the shared summand induced by the genuine K2
source-coordinate split. -/
@[reducible] noncomputable def NormalForm.Generated.CompleteBasis26.termTwoSharedFintype
    (construction : CompleteBasis26 A) :
    Fintype construction.fourth.TermTwoSharedIndex := by
  letI := construction.termTwoSourceFintype
  exact Fintype.ofInjective
    (Sum.inl : construction.fourth.TermTwoSharedIndex →
      construction.fourth.TermTwoSourceIndex)
    Sum.inl_injective

/-- The finite structure on the residual summand induced by the genuine K2
source-coordinate split. -/
@[reducible] noncomputable def NormalForm.Generated.CompleteBasis26.termTwoResidualFintype
    (construction : CompleteBasis26 A) :
    Fintype construction.fourth.TermTwoResidualIndex := by
  letI := construction.termTwoSourceFintype
  exact Fintype.ofInjective
    (Sum.inr : construction.fourth.TermTwoResidualIndex →
      construction.fourth.TermTwoSourceIndex)
    Sum.inr_injective

/-- The transpose of the genuine K2 coordinate equivalence is a bijection on
frequencies, with no support frequencies omitted or counted twice. -/
noncomputable def NormalForm.Generated.CompleteBasis26.termTwoSupportedFrequencyEquiv
    {V : Type v} [AddCommMonoid V] [Module F2 V]
  (construction : CompleteBasis26 A) :
    (construction.fourth.TermTwoSourceIndex → V) ≃
      (CompleteSecondLiveIndex A construction.removedBlock construction.complement → V) := by
  classical
  letI := construction.form18Fintype
  letI := construction.termTwoSourceFintype
  letI : Fintype
      (CompleteSecondLiveIndex A construction.removedBlock construction.complement) :=
    Fintype.ofFinite _
  let coordinates := construction.fourth.termTwoSupportedCoordinateEquiv
  refine {
    toFun := dualFrequencyAction coordinates.toLinearMap
    invFun := dualFrequencyAction coordinates.symm.toLinearMap
    left_inv := ?_
    right_inv := ?_ }
  · intro frequency
    rw [dualFrequencyAction_comp]
    have hcomp : coordinates.symm.toLinearMap.comp coordinates.toLinearMap =
        (LinearMap.id :
          (construction.fourth.TermTwoSourceIndex → F2) →ₗ[F2]
            (construction.fourth.TermTwoSourceIndex → F2)) := by
      apply LinearMap.ext
      intro coefficients
      exact coordinates.symm_apply_apply coefficients
    rw [hcomp, dualFrequencyAction_id]
  · intro frequency
    rw [dualFrequencyAction_comp]
    have hcomp : coordinates.toLinearMap.comp coordinates.symm.toLinearMap =
        (LinearMap.id :
          (CompleteSecondLiveIndex A construction.removedBlock
            construction.complement → F2) →ₗ[F2]
          (CompleteSecondLiveIndex A construction.removedBlock
            construction.complement → F2)) := by
      apply LinearMap.ext
      intro coefficients
      exact coordinates.apply_symm_apply coefficients
    rw [hcomp, dualFrequencyAction_id]

/-- Extend a frequency on the semantic M2 support by zero to all completed
form-(18) coordinates. -/
noncomputable def MainTheorem.Eq30.completeSecondLiveFrequencyExtension
    {V : Type v} [Zero V] (construction : CompleteBasis26 A)
    (frequency : CompleteSecondLiveIndex A construction.removedBlock
      construction.complement → V) :
    CompleteForm18Index A construction.removedBlock construction.complement → V := by
  classical
  exact fun coordinate =>
    if h : NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate then
      frequency ⟨coordinate, h⟩
    else
      0

/-- A K2 source frequency, transported to the completed form-(18) carrier
and extended by zero outside the M2 support. -/
noncomputable def MainTheorem.Eq30.completeTermTwoLiveFrequency
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (frequency : construction.fourth.TermTwoSourceIndex → V) :
    CompleteForm18Index A construction.removedBlock construction.complement → V :=
  MainTheorem.Eq30.completeSecondLiveFrequencyExtension construction
    (construction.termTwoSupportedFrequencyEquiv frequency)

end

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The fixed-outer M2 Fourier coefficient pulled back to genuine K2
frequency coordinates. -/
noncomputable def MainTheorem.Eq30.completeOuterTermTwoFourierCoeff
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (outer : HVertex construction.OuterIndex V)
    (frequency : construction.fourth.TermTwoSourceIndex → V) : ℝ :=
  MainTheorem.Eq30.completeOuterRowFourierCoeff
    construction hnormal B F 1 outer
    (MainTheorem.Eq30.completeTermTwoLiveFrequency construction frequency)

end

end Grassmann.Pseudorandom
