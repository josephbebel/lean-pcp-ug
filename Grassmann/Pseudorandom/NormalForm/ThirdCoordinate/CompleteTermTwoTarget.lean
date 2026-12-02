import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteFourthAmbientCoordinates
import Grassmann.Pseudorandom.NormalForm.ThirdCoordinate.CompleteTermTwoShared

/-!
# The equation-(29) target in the complete K2 basis

The M2 coordinates retained after the complete quotient reduction are its
`z` tail and its interactive `{v,q,w}` core.  This file restricts the full
form-(18) coefficients to that carrier and proves that vectors from M1 or M3
have no coordinate on the shared K2 rows.  Thus their equation-(29)
translation is supported entirely on the residual K2 coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- Embed the semantic second-row core `{v,q,w}` into the full form-(18)
index, independently of any concrete quotient realization. -/
def FirstThree.secondCoreCoordinate
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    {row0 row1 core : Submodule K E} {α : Type*} :
    FirstThree.SecondCoreForm18Index row0 row1 core →
      FirstThree.CoreTailFullVariableIndex row0 row1 core α
  | Sum.inl index => Sum.inr (Sum.inl (Sum.inl index))
  | Sum.inr (Sum.inl index) =>
      Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl index))))
  | Sum.inr (Sum.inr index) =>
      Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr index))))

theorem FirstThree.secondCoreCoordinate_injective
    {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    {row0 row1 core : Submodule K E} {α : Type*} :
    Function.Injective
      (FirstThree.secondCoreCoordinate (row0 := row0) (row1 := row1)
        (core := core) (α := α)) := by
  intro x y hxy
  rcases x with x | (x | x) <;> rcases y with y | (y | y)
  all_goals simp [FirstThree.secondCoreCoordinate] at hxy
  all_goals subst y
  all_goals rfl

/-- Restrict full form-(18) coefficients to M2's `z` tail and `{v,q,w}` core. -/
noncomputable def completeSecondLiveProjection
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :
    (CompleteForm18Index A removedBlock complement →₀ F2) →ₗ[F2]
      CompleteSecondLiveCoefficients (A := A) (removedBlock := removedBlock) :=
  let row0 := completeThreeWiseQuotientRows A removedBlock 0
  let row1 := completeThreeWiseQuotientRows A removedBlock 1
  let core := completeForm18Core A removedBlock
  let α := Module.Basis.ofVectorSpaceIndex F2 complement
  let keepZ := Finsupp.lcomapDomain (R := F2) (M := F2)
    (FirstThree.zIndex row0 row1 core α)
    (fun _ _ h ↦ by simpa [FirstThree.zIndex] using h)
  let keepCore := Finsupp.lcomapDomain (R := F2) (M := F2)
    (FirstThree.secondCoreCoordinate (row0 := row0) (row1 := row1)
      (core := core) (α := α))
    FirstThree.secondCoreCoordinate_injective
  keepZ.prod keepCore

/-- The transported M1/M3 target has no coordinate on any retained shared K2
row; its equation-(29) translation is supported on `TermTwoResidualIndex`. -/
theorem CompleteBasis26.termTwoTarget_repr_shared_eq_zero
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (row : Fin 4) (hrow : row = 0 ∨ row = 2)
    (x : GeneratedAmbient A) (hx : x ∈ Assembly.generatedFactorRowSpace A row)
    (index : construction.fourth.TermTwoSharedIndex) :
    construction.fourth.termTwoSourceBasis.repr
        (completeSecondLiveProjection construction.removedBlock construction.complement
          (construction.ambientForm18Coefficients hnormal x))
        (Sum.inl index) = 0 := by
  apply construction.fourth.termTwoSourceBasis_repr_shared_eq_zero
  ext zIndex
  change construction.ambientForm18Coefficients hnormal x
    (Sum.inr (Sum.inr (Sum.inr zIndex))) = 0
  exact construction.ambientForm18Coefficients_z_eq_zero hnormal row hrow x hx zIndex

/-- Express a physical row in the genuine K2 source coordinates after the
complete quotient reduction.  For rows M1 and M3 this is the equation-(29)
translation seen by the M2 frequency. -/
noncomputable def CompleteBasis26.termTwoTargetCoordinateMap
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (row : Fin 4) :
    (Fin i → F2) →ₗ[F2] (construction.fourth.TermTwoSourceIndex → F2) :=
  LinearMap.pi fun index =>
    (Finsupp.lapply index).comp
      (construction.fourth.termTwoSourceBasis.repr.toLinearMap.comp
        ((completeSecondLiveProjection construction.removedBlock construction.complement).comp
          ((construction.ambientForm18Coefficients hnormal).comp
            ((FullRowRankMap.fourRowSpaceFactorMap A row :
                FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
              (Fin i → F2) →ₗ[F2] GeneratedAmbient A))))

/-- The actual V-valued M1/M3 translation in K2 source coordinates has zero
shared component.  Hence equation (29) translates only the residual K2
frequency while the shared `(W,Z,P,Q)` frequency remains fixed. -/
theorem CompleteBasis26.termTwoTargetFrequency_shared_eq_zero
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    {V : Type*} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (row : Fin 4) (hrow : row = 0 ∨ row = 2)
    (frequency : Fin i → V) (index : construction.fourth.TermTwoSharedIndex) :
    dualFrequencyAction (construction.termTwoTargetCoordinateMap hnormal row)
        frequency (Sum.inl index) = 0 := by
  classical
  unfold dualFrequencyAction
  apply Finset.sum_eq_zero
  intro source _
  have hx :
      ((FullRowRankMap.fourRowSpaceFactorMap A row :
          FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
        (Fin i → F2) →ₗ[F2] GeneratedAmbient A) (Pi.single source 1) ∈
          Assembly.generatedFactorRowSpace A row :=
    ⟨Pi.single source 1, rfl⟩
  have hzero := construction.termTwoTarget_repr_shared_eq_zero hnormal row hrow
    (((FullRowRankMap.fourRowSpaceFactorMap A row :
        FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
      (Fin i → F2) →ₗ[F2] GeneratedAmbient A) (Pi.single source 1)) hx index
  unfold CompleteBasis26.termTwoTargetCoordinateMap
  change construction.fourth.termTwoSourceBasis.repr
      (completeSecondLiveProjection construction.removedBlock construction.complement
        (construction.ambientForm18Coefficients hnormal
          (((FullRowRankMap.fourRowSpaceFactorMap A row :
              FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
            (Fin i → F2) →ₗ[F2] GeneratedAmbient A) (Pi.single source 1))))
        (Sum.inl index) • frequency source = 0
  rw [hzero]
  simp

end

end Grassmann.Pseudorandom.NormalForm.Generated
