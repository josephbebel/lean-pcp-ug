import Grassmann.Pseudorandom.NormalForm.CoordinateBases.CompletePaperRows
import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.CompleteSecondRowFrequency
import Grassmann.Pseudorandom.Theorem215.CommonAmbientCorrelation
import Grassmann.Pseudorandom.Theorem215.Boundary.LevelCorrelationReduction

/-!
# Equation (30) correlation from the complete Section 5 construction

The simultaneous ambient basis is relabelled to the finite carrier used by the
common-ambient Fourier API.  The original fourth row is then replaced by the
completed semantic basis-(20) row using the proved rowspace equality.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open NormalForm.Generated

universe v

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- Relabel the semantic simultaneous-basis index by the canonical finite
carrier of the generated ambient dimension. -/
noncomputable def NormalForm.Generated.CompleteBasis26.ambientIndexEquiv
    (construction : CompleteBasis26 A) :
    construction.AmbientIndex ≃ Fin (FullRowRankMap.fourRowSpaceDim A) := by
  letI : Fintype construction.AmbientIndex :=
    FiniteDimensional.fintypeBasisIndex construction.ambientBasis
  apply Fintype.equivOfCardEq
  have hdim : Module.finrank F2 (GeneratedAmbient A) =
      FullRowRankMap.fourRowSpaceDim A := by
    simp [GeneratedAmbient]
  exact (Module.finrank_eq_card_basis construction.ambientBasis).symm.trans
    (hdim.trans (Fintype.card_fin _).symm)

/-- The complete ambient coordinate equivalence with the finite codomain used
by the common-ambient correlation. -/
noncomputable def NormalForm.Generated.CompleteBasis26.paperCoordinateEquiv
    (construction : CompleteBasis26 A) :
    GeneratedAmbient A ≃ₗ[F2] (Fin (FullRowRankMap.fourRowSpaceDim A) → F2) :=
  construction.ambientCoordinateEquiv.trans
    (LinearEquiv.funCongrLeft F2 F2 construction.ambientIndexEquiv.symm)

/-- Equation (26): all four original rows in the completed simultaneous basis,
on the finite ambient carrier used by Section 7. -/
noncomputable def NormalForm.Generated.CompleteBasis26.equation26Rows
    (construction : CompleteBasis26 A) :
    Fin 4 → FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)) :=
  fun row => FullRowRankMap.codomainLinEquivAction construction.paperCoordinateEquiv
    (FullRowRankMap.fourRowSpaceFactorMap A row)

/-- The finite equation-(26) rows are exactly the semantic ambient-index rows
followed by the final index relabelling. -/
theorem NormalForm.Generated.CompleteBasis26.equation26Rows_eq_relabelled
    (construction : CompleteBasis26 A) :
    construction.equation26Rows = fun row =>
      FullRowRankMap.codomainEquivAction construction.ambientIndexEquiv
        (construction.paperRows row) := by
  funext row
  exact FullRowRankMap.codomainLinEquivAction_trans
    construction.ambientCoordinateEquiv
    (LinearEquiv.funCongrLeft F2 F2 construction.ambientIndexEquiv.symm)
    (FullRowRankMap.fourRowSpaceFactorMap A row)

/-- On the finite equation-(30) carrier, every dual M2 frequency vanishes
outside the relabelled exact semantic support of the second row. -/
theorem NormalForm.Generated.CompleteBasis26.equation26SecondRow_frequency_zero
    (construction : CompleteBasis26 A)
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (frequency : Fin i → V)
    (coordinate : Fin (FullRowRankMap.fourRowSpaceDim A))
    (hcoordinate : ¬completeBasis26IsSecondRow A construction.removedBlock
      construction.complement (construction.ambientIndexEquiv.symm coordinate)) :
    dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap construction.equation26Rows 1)
        frequency coordinate = 0 := by
  classical
  unfold dualFrequencyAction
  apply Finset.sum_eq_zero
  intro source _
  have hrow :
      ((FullRowRankMap.fourRowSpaceFactorMap A 1 :
          FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
        (Fin i → F2) →ₗ[F2] GeneratedAmbient A)
          (Pi.single source 1) ∈ Assembly.generatedFactorRowSpace A 1 :=
    ⟨Pi.single source 1, rfl⟩
  have hzero := construction.secondRow_coordinate_zero
    (((FullRowRankMap.fourRowSpaceFactorMap A 1 :
        FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
      (Fin i → F2) →ₗ[F2] GeneratedAmbient A) (Pi.single source 1))
    hrow (construction.ambientIndexEquiv.symm coordinate) hcoordinate
  change construction.ambientBasis.repr
      (((FullRowRankMap.fourRowSpaceFactorMap A 1 :
          FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A))) :
        (Fin i → F2) →ₗ[F2] GeneratedAmbient A) (Pi.single source 1))
        (construction.ambientIndexEquiv.symm coordinate) • frequency source = 0
  rw [hzero]
  simp

/-- The completed semantic fourth row on the same finite ambient carrier as
`equation26Rows`. -/
noncomputable def NormalForm.Generated.CompleteBasis26.equation26FourthRow
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)) :=
  FullRowRankMap.codomainEquivAction construction.ambientIndexEquiv
    (construction.physicalFourthFinRow hnormal)

/-- The original and completed M4 presentations have equal rowspaces after the
final finite ambient relabelling. -/
theorem NormalForm.Generated.CompleteBasis26.equation26FourthRow_rowSpace
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    (construction.equation26Rows 3).rowSpace =
      (construction.equation26FourthRow hnormal).rowSpace := by
  rw [congrFun construction.equation26Rows_eq_relabelled 3]
  unfold CompleteBasis26.equation26FourthRow
  rw [FullRowRankMap.rowSpace_codomainEquivAction,
    FullRowRankMap.rowSpace_codomainEquivAction,
    construction.paperRows_fourth_rowSpace hnormal]

/-- The equation-(26) row family with its fourth row replaced by the completed
semantic basis-(20) presentation. -/
noncomputable def NormalForm.Generated.CompleteBasis26.physicalEquation26Rows
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    Fin 4 → FullRowRankMap (Fin i) (Fin (FullRowRankMap.fourRowSpaceDim A)) :=
  Fin.cases (construction.equation26Rows 0)
    (Fin.cases (construction.equation26Rows 1)
      (Fin.cases (construction.equation26Rows 2)
        (fun _ => construction.equation26FourthRow hnormal)))

/-- Replacing M4 by the completed equation-(26) presentation preserves every
one of the four rowspaces. -/
theorem NormalForm.Generated.CompleteBasis26.physicalEquation26Rows_rowSpace
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    ∀ row, (construction.equation26Rows row).rowSpace =
      (construction.physicalEquation26Rows hnormal row).rowSpace := by
  intro row
  fin_cases row
  · rfl
  · rfl
  · rfl
  · exact construction.equation26FourthRow_rowSpace hnormal

/-- The M4 dual frequency in equation (26) is the sum over the actual
basis-(20) source rows, with every row evaluated in the semantic ambient
basis-(26) coordinates. -/
theorem NormalForm.Generated.CompleteBasis26.equation26Fourth_frequency
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (frequency : Fin i → V) :
    dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap
          (construction.physicalEquation26Rows hnormal) 3)
        frequency =
      fun coordinate ↦
        ∑ index : construction.fourth.PhysicalFourthIndex,
          construction.physicalFourthRowVector hnormal index
              (construction.ambientIndexEquiv.symm coordinate) •
            frequency (construction.physicalFourthIndexEquiv hnormal index) := by
  classical
  funext coordinate
  unfold dualFrequencyAction MainTheorem.Boundary.commonAmbientCoeffMap
  change (∑ source : Fin i,
      (construction.equation26FourthRow hnormal :
        (Fin i → F2) →ₗ[F2]
          (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
          (Pi.single source 1) coordinate • frequency source) = _
  have hrow (source : Fin i) :
      (construction.equation26FourthRow hnormal :
        (Fin i → F2) →ₗ[F2]
          (Fin (FullRowRankMap.fourRowSpaceDim A) → F2))
          (Pi.single source 1) coordinate =
        construction.physicalFourthRowVector hnormal
          ((construction.physicalFourthIndexEquiv hnormal).symm source)
          (construction.ambientIndexEquiv.symm coordinate) := by
    change (construction.physicalFourthFinRow hnormal :
      (Fin i → F2) →ₗ[F2] (construction.AmbientIndex → F2))
        (Pi.single source 1) (construction.ambientIndexEquiv.symm coordinate) = _
    rw [CompleteBasis26.physicalFourthFinRow]
    rw [FullRowRankMap.ofRows_apply_single]
  simp_rw [hrow]
  have hsum := Equiv.sum_comp (construction.physicalFourthIndexEquiv hnormal).symm
    (fun index ↦
      construction.physicalFourthRowVector hnormal index
          (construction.ambientIndexEquiv.symm coordinate) •
        frequency (construction.physicalFourthIndexEquiv hnormal index))
  simp only [Equiv.apply_symm_apply] at hsum
  exact hsum

/-- At a form-(18) ambient coordinate, the M4 dual frequency is exactly the
sum of that coordinate over the final Section 5.5 coefficient basis.  The H3
and common-H4 source branches contribute zero. -/
theorem NormalForm.Generated.CompleteBasis26.equation26Fourth_frequency_form18
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (frequency : Fin i → V)
    (coordinate : CompleteForm18Index A construction.removedBlock construction.complement) :
    dualFrequencyAction
        (MainTheorem.Boundary.commonAmbientCoeffMap
          (construction.physicalEquation26Rows hnormal) 3)
        frequency (construction.ambientIndexEquiv (Sum.inl (Sum.inl coordinate))) =
      ∑ index : construction.fourth.FinalSection5Index,
        (construction.fourth.finalSection5Basis index :
          CompleteForm18Index A construction.removedBlock construction.complement →₀ F2)
            coordinate •
          frequency (construction.physicalFourthIndexEquiv hnormal
            (Sum.inl (Sum.inl index))) := by
  classical
  have hremoved
      (index : ThreeWisePresentIndex construction.removedBlock 3) :
      construction.physicalFourthRowVector hnormal (Sum.inl (Sum.inr index))
          (Sum.inl (Sum.inl coordinate)) = 0 := by
    let physical : Assembly.generatedFactorRowSpace A 3 :=
      construction.fourth.physicalFourthBasis hnormal construction.presentInRow
        construction.omittedDisjoint construction.core_sup_complement
        (Sum.inl (Sum.inr index))
    have hH4 : fourthH4RowProjection (A := A) physical =
        construction.fourth.fourthH3Basis hnormal construction.presentInRow
          construction.omittedDisjoint construction.core_sup_complement
          (Sum.inr index) := by
      apply Subtype.ext
      exact construction.fourth.physicalFourthBasis_quotient hnormal
        construction.presentInRow construction.omittedDisjoint
        construction.core_sup_complement (Sum.inr index)
    have hH3 : fourthH3RowProjection (A := A)
        (removedBlock := construction.removedBlock)
        (construction.fourth.fourthH3Basis hnormal construction.presentInRow
          construction.omittedDisjoint construction.core_sup_complement
          (Sum.inr index)) = 0 := by
      apply Subtype.ext
      change (threeWiseRemovedSpace construction.removedBlock).mkQ
          (construction.fourth.fourthH3Basis hnormal construction.presentInRow
            construction.omittedDisjoint construction.core_sup_complement
            (Sum.inr index) : FourwiseQuotientAmbient A) = 0
      rw [construction.fourth.fourthH3Basis_presentBlock hnormal
        construction.presentInRow construction.omittedDisjoint
        construction.core_sup_complement]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (le_iSup construction.removedBlock index.1.1)
        (threeWiseRemovedBlockBasis construction.removedBlock
          index.1.1 index.1.2).2
    unfold CompleteBasis26.physicalFourthRowVector
    change construction.ambientBasis.repr (physical : GeneratedAmbient A)
        (Sum.inl (Sum.inl coordinate)) = 0
    rw [construction.ambient_form18Coordinate hnormal]
    rw [construction.ambientForm18Coefficients_fourth hnormal]
    unfold physicalFourthCoefficientReadout
    simp only [LinearMap.comp_apply]
    rw [hH4, hH3]
    simp
  have hcommon
      (index : Fin (Module.finrank F2
        (Assembly.generatedFactorFourwiseIntersection A))) :
      construction.physicalFourthRowVector hnormal (Sum.inr index)
          (Sum.inl (Sum.inl coordinate)) = 0 := by
    let physical : Assembly.generatedFactorRowSpace A 3 :=
      construction.fourth.physicalFourthBasis hnormal construction.presentInRow
        construction.omittedDisjoint construction.core_sup_complement (Sum.inr index)
    have hH4 : fourthH4RowProjection (A := A) physical = 0 := by
      apply Subtype.ext
      change (Assembly.generatedFactorFourwiseIntersection A).mkQ
          (physical : GeneratedAmbient A) = 0
      change (Assembly.generatedFactorFourwiseIntersection A).mkQ
          (construction.fourth.physicalFourthBasis hnormal construction.presentInRow
            construction.omittedDisjoint construction.core_sup_complement
            (Sum.inr index) : GeneratedAmbient A) = 0
      rw [construction.fourth.physicalFourthBasis_common hnormal
        construction.presentInRow construction.omittedDisjoint
        construction.core_sup_complement]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (Module.finBasisOfFinrankEq F2
        (Assembly.generatedFactorFourwiseIntersection A) rfl index).2
    unfold CompleteBasis26.physicalFourthRowVector
    change construction.ambientBasis.repr (physical : GeneratedAmbient A)
        (Sum.inl (Sum.inl coordinate)) = 0
    rw [construction.ambient_form18Coordinate hnormal]
    rw [construction.ambientForm18Coefficients_fourth hnormal]
    unfold physicalFourthCoefficientReadout
    simp only [LinearMap.comp_apply]
    rw [hH4]
    simp
  rw [construction.equation26Fourth_frequency hnormal frequency]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type,
    construction.physicalFourthRowVector_form18Coordinate hnormal,
    hremoved, hcommon, zero_smul, Finset.sum_const_zero, add_zero]

end

section

variable {l : ℕ} {idx : Fin (l + 1)}
variable {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- The equation-(30) four-correlation supplied by the complete Section 5
construction. -/
noncomputable def MainTheorem.Eq30.completeCorrelation
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (construction : CompleteBasis26 A) (F : HVertex (Fin l) V → ℝ) : ℝ :=
  MainTheorem.Boundary.commonAmbientCorrelation F idx construction.equation26Rows

/-- Expressing the original generated rows in the complete equation-(26)
coordinates preserves their four-correlation exactly. -/
theorem MainTheorem.Eq30.generatedCorrelation_eq_completeCorrelation
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommMonoid V] [Module F2 V]
    (construction : CompleteBasis26 A) (F : HVertex (Fin l) V → ℝ) :
    MainTheorem.Boundary.commonAmbientCorrelation F idx
        (fun row => FullRowRankMap.fourRowSpaceFactorMap A row) =
      MainTheorem.Eq30.completeCorrelation construction F := by
  unfold MainTheorem.Eq30.completeCorrelation CompleteBasis26.equation26Rows
  exact MainTheorem.Boundary.commonAmbientCorrelation_eq_codomainLinEquivAction
    F idx (fun row => FullRowRankMap.fourRowSpaceFactorMap A row)
      construction.paperCoordinateEquiv

/-- Basis invariance permits the completed semantic M4 row to replace the
transported original M4 row inside the equation-(30) correlation. -/
theorem MainTheorem.Eq30.completeCorrelation_eq_physicalRows
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F) :
    MainTheorem.Eq30.completeCorrelation construction F =
      MainTheorem.Boundary.commonAmbientCorrelation F idx
        (construction.physicalEquation26Rows hnormal) := by
  unfold MainTheorem.Eq30.completeCorrelation
  exact MainTheorem.Boundary.commonAmbientCorrelation_eq_of_pointwise_rowSpace_eq
    hBasis idx construction.equation26Rows (construction.physicalEquation26Rows hnormal)
      (construction.physicalEquation26Rows_rowSpace hnormal)

end

end Grassmann.Pseudorandom
