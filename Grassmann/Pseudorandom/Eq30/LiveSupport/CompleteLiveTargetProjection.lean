import Grassmann.Pseudorandom.Eq30.TermTwo.CompleteTermTwoFrequencyReindex
import Grassmann.Pseudorandom.NormalForm.ThirdCoordinate.CompleteTermTwoTarget

/-!
# Projection of completed live targets onto genuine K2 coordinates

An arbitrary completed form-(18) frequency is restricted to M2's exact
semantic support and pulled back through the genuine K2 coordinate
equivalence.  The complementary coordinates remain as an affine M4 offset.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated

universe v

namespace MainTheorem.Eq30

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- Restrict a completed live frequency to the exact semantic M2 support. -/
def restrictToSecondSupport
    {V : Type v} (construction : CompleteBasis26 A)
    (frequency : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    CompleteSecondLiveIndex A construction.removedBlock construction.complement → V :=
  fun coordinate => frequency coordinate.1

/-- The genuine K2 source coordinates of the M2-supported part of an
arbitrary completed live target. -/
noncomputable def liveTargetK2
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    construction.fourth.TermTwoSourceIndex → V :=
  construction.termTwoSupportedFrequencyEquiv.symm
    (restrictToSecondSupport construction target)

/-- The complementary live coordinates left after removing the embedded K2
projection of a target. -/
noncomputable def liveTargetRemainder
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    CompleteForm18Index A construction.removedBlock construction.complement → V :=
  target - completeTermTwoLiveFrequency construction
    (liveTargetK2 construction target)

/-- Embedding the genuine K2 projection is exactly extension by zero of the
target restricted to M2's semantic support. -/
theorem completeTermTwoLiveFrequency_liveTargetK2
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    completeTermTwoLiveFrequency construction (liveTargetK2 construction target) =
      completeSecondLiveFrequencyExtension construction
        (restrictToSecondSupport construction target) := by
  unfold liveTargetK2 completeTermTwoLiveFrequency
  rw [Equiv.apply_symm_apply]

/-- On every semantic M2 coordinate, the embedded K2 projection agrees with
the original completed live target. -/
theorem completeTermTwoLiveFrequency_liveTargetK2_apply
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (coordinate : CompleteForm18Index A construction.removedBlock
      construction.complement)
    (hcoordinate : NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate) :
    completeTermTwoLiveFrequency construction (liveTargetK2 construction target) coordinate =
      target coordinate := by
  rw [completeTermTwoLiveFrequency_liveTargetK2]
  unfold completeSecondLiveFrequencyExtension restrictToSecondSupport
  rw [dite_eq_left hcoordinate]

/-- Outside M2's semantic support, the embedded K2 projection is zero. -/
theorem completeTermTwoLiveFrequency_liveTargetK2_eq_zero
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V)
    (coordinate : CompleteForm18Index A construction.removedBlock
      construction.complement)
    (hcoordinate : ¬NormalForm.FirstThree.coreTailFullVariableIsSecondRow coordinate) :
    completeTermTwoLiveFrequency construction (liveTargetK2 construction target) coordinate =
      0 := by
  rw [completeTermTwoLiveFrequency_liveTargetK2]
  unfold completeSecondLiveFrequencyExtension
  rw [dite_eq_right hcoordinate]

/-- Projection onto genuine K2 coordinates is additive on completed live
frequencies. -/
theorem liveTargetK2_add
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (first second : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    liveTargetK2 construction (first + second) =
      liveTargetK2 construction first + liveTargetK2 construction second := by
  classical
  letI := construction.form18Fintype
  letI : Fintype
      (CompleteSecondLiveIndex A construction.removedBlock construction.complement) :=
    Fintype.ofFinite _
  unfold liveTargetK2
  change dualFrequencyAction
      construction.fourth.termTwoSupportedCoordinateEquiv.symm.toLinearMap
        (restrictToSecondSupport construction (first + second)) =
    dualFrequencyAction
        construction.fourth.termTwoSupportedCoordinateEquiv.symm.toLinearMap
          (restrictToSecondSupport construction first) +
      dualFrequencyAction
        construction.fourth.termTwoSupportedCoordinateEquiv.symm.toLinearMap
          (restrictToSecondSupport construction second)
  rw [show restrictToSecondSupport construction (first + second) =
      restrictToSecondSupport construction first +
        restrictToSecondSupport construction second by rfl]
  exact dualFrequencyAction_add
    construction.fourth.termTwoSupportedCoordinateEquiv.symm.toLinearMap
      (restrictToSecondSupport construction first)
      (restrictToSecondSupport construction second)

/-- Every completed live target is the sum of its embedded genuine K2
projection and its complementary affine remainder. -/
theorem liveTargetK2_add_remainder
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (target : CompleteForm18Index A construction.removedBlock
      construction.complement → V) :
    completeTermTwoLiveFrequency construction (liveTargetK2 construction target) +
        liveTargetRemainder construction target = target := by
  unfold liveTargetRemainder
  funext coordinate
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

/-- Evaluating the final finite paper coordinate at a relabelled semantic
basis index recovers the corresponding ambient-basis coefficient. -/
theorem CompleteBasis26.paperCoordinateEquiv_apply_ambientIndex
    (construction : CompleteBasis26 A) (x : GeneratedAmbient A)
    (coordinate : construction.AmbientIndex) :
    construction.paperCoordinateEquiv x
        (construction.ambientIndexEquiv coordinate) =
      construction.ambientBasis.repr x coordinate := by
  unfold CompleteBasis26.paperCoordinateEquiv
    CompleteBasis26.ambientCoordinateEquiv
  simp only [LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply,
    LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Equiv.symm_apply_apply]

/-- Converting restricted form-(18) coefficients to the genuine K2 basis and
back to semantic `{v,q,w,z}` coordinates recovers the original restriction. -/
theorem termTwoSupportedCoordinateEquiv_repr_projection
    (construction : CompleteBasis26 A)
    (coefficients : CompleteForm18Index A construction.removedBlock
      construction.complement →₀ F2)
    (coordinate : CompleteSecondLiveIndex A construction.removedBlock
      construction.complement) :
    construction.fourth.termTwoSupportedCoordinateEquiv
        (fun index => construction.fourth.termTwoSourceBasis.repr
          (completeSecondLiveProjection construction.removedBlock
            construction.complement coefficients) index) coordinate =
      coefficients coordinate.1 := by
  classical
  letI := construction.form18Fintype
  letI := construction.termTwoSourceFintype
  let projected := completeSecondLiveProjection construction.removedBlock
    construction.complement coefficients
  unfold CompleteFourthNormalForm.termTwoSupportedCoordinateEquiv
  simp only [LinearEquiv.trans_apply]
  have hsource :
      (fun index => construction.fourth.termTwoSourceBasis.repr projected index) =
        construction.fourth.termTwoSourceBasis.equivFun projected := by
    rfl
  rw [hsource, LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  rcases coordinate with ⟨coordinate, hcoordinate⟩
  rcases coordinate with a | ((v | ((p | u) | (q | w))) | (y | z))
  all_goals simp [NormalForm.FirstThree.coreTailFullVariableIsSecondRow] at hcoordinate ⊢
  all_goals unfold projected completeSecondLiveProjection
  all_goals simp [completeSecondLiveCoordinateBasis,
    completeSecondLiveIndexEquiv, FirstThree.secondRowSupportEquiv,
    FirstThree.secondCoreCoordinate]
  all_goals rfl

end

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The genuine K2 projection of a physical row's completed live frequency. -/
noncomputable def projectedRowTarget
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (row : Fin 4) (frequency : Fin idx.1 → V) :
    construction.fourth.TermTwoSourceIndex → V :=
  liveTargetK2 construction
    (completeRowLiveFrequency construction hnormal row frequency)

/-- Projecting a completed M1 or M3 live frequency onto genuine K2
coordinates gives exactly its equation-(29) target. -/
theorem projectedOuterRowTarget_eq
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (row : Fin 4) (hrow : row = 0 ∨ row = 2)
    (frequency : Fin idx.1 → V) :
    projectedRowTarget construction hnormal row frequency =
      dualFrequencyAction
        (construction.termTwoTargetCoordinateMap hnormal row) frequency := by
  classical
  letI := construction.form18Fintype
  letI := construction.termTwoSourceFintype
  have hphysical : construction.physicalEquation26Rows hnormal row =
      construction.equation26Rows row := by
    rcases hrow with hrow | hrow <;> subst row <;> rfl
  apply construction.termTwoSupportedFrequencyEquiv.injective
  unfold projectedRowTarget liveTargetK2
  rw [Equiv.apply_symm_apply]
  funext coordinate
  change _ = dualFrequencyAction
    construction.fourth.termTwoSupportedCoordinateEquiv.toLinearMap
      (dualFrequencyAction
        (construction.termTwoTargetCoordinateMap hnormal row) frequency) coordinate
  rw [dualFrequencyAction_comp]
  unfold restrictToSecondSupport completeRowLiveFrequency dualFrequencyAction
  apply Finset.sum_congr rfl
  intro source _
  congr 1
  let x : GeneratedAmbient A :=
    ((FullRowRankMap.fourRowSpaceFactorMap A row :
        FullRowRankMap (Fin idx.1) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
      (Fin idx.1 → F2) →ₗ[F2] GeneratedAmbient A) (Pi.single source 1)
  have hleft :
      (MainTheorem.Boundary.commonAmbientCoeffMap
          (construction.physicalEquation26Rows hnormal) row)
          (Pi.single source 1)
          ((construction.ambientIndexEquiv.symm.trans construction.outerLiveEquiv).symm
            (Sum.inr coordinate.1)) =
        construction.ambientForm18Coefficients hnormal x coordinate.1 := by
    rw [show
      (construction.ambientIndexEquiv.symm.trans construction.outerLiveEquiv).symm
          (Sum.inr coordinate.1) =
        construction.ambientIndexEquiv (Sum.inl (Sum.inl coordinate.1)) by rfl]
    unfold MainTheorem.Boundary.commonAmbientCoeffMap
    rw [hphysical]
    unfold CompleteBasis26.equation26Rows
    simp only [FullRowRankMap.coe_codomainLinEquivAction, LinearMap.comp_apply]
    change construction.paperCoordinateEquiv x
        (construction.ambientIndexEquiv (Sum.inl (Sum.inl coordinate.1))) = _
    exact (CompleteBasis26.paperCoordinateEquiv_apply_ambientIndex construction x
      (Sum.inl (Sum.inl coordinate.1))).trans
        (construction.ambient_form18Coordinate hnormal x coordinate.1)
  rw [hleft]
  unfold CompleteBasis26.termTwoTargetCoordinateMap
  simp only [LinearMap.comp_apply]
  change construction.ambientForm18Coefficients hnormal x coordinate.1 =
    construction.fourth.termTwoSupportedCoordinateEquiv
      (fun index => construction.fourth.termTwoSourceBasis.repr
        (completeSecondLiveProjection construction.removedBlock
          construction.complement
          (construction.ambientForm18Coefficients hnormal x)) index) coordinate
  exact (termTwoSupportedCoordinateEquiv_repr_projection construction
    (construction.ambientForm18Coefficients hnormal x) coordinate).symm

end

end MainTheorem.Eq30

end Grassmann.Pseudorandom
