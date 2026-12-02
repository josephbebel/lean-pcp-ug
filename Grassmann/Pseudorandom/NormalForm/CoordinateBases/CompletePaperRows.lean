import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteFourthAmbientCoordinates
import Grassmann.Pseudorandom.Theorem215.CommonAmbientFactor
import Grassmann.Pseudorandom.RowSpace.Pairwise

/-!
# The complete equation-(26) row presentation

The four generated rowspaces are transported into the simultaneous ambient
basis.  The completed semantic M4 basis is then reindexed to the original row
dimension and proved to have exactly the same rowspace as the transported
fourth row.  This is the basis-invariant replacement used in equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

universe v

section


variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The semantic index of the simultaneous complete ambient basis. -/
abbrev CompleteBasis26.AmbientIndex (construction : CompleteBasis26 A) :=
  CompleteBasis26Index A construction.removedBlock construction.complement

/-- The four original row maps expressed in the simultaneous basis-(26)
coordinates. -/
noncomputable def CompleteBasis26.paperRows
    (construction : CompleteBasis26 A) :
    Fin 4 → FullRowRankMap (Fin i) construction.AmbientIndex :=
  fun row => FullRowRankMap.codomainLinEquivAction construction.ambientCoordinateEquiv
    (FullRowRankMap.fourRowSpaceFactorMap A row)

/-- Each transported paper row has the corresponding generated rowspace mapped
through the simultaneous ambient coordinate equivalence. -/
theorem CompleteBasis26.paperRows_rowSpace
    (construction : CompleteBasis26 A) (row : Fin 4) :
    (construction.paperRows row).rowSpace =
      (Assembly.generatedFactorRowSpace A row).map
        construction.ambientCoordinateEquiv.toLinearMap := by
  change LinearMap.range
      (construction.ambientCoordinateEquiv.toLinearMap.comp
        (FullRowRankMap.fourRowSpaceFactorMap A row :
          (Fin i → F2) →ₗ[F2] GeneratedAmbient A)) = _
  rw [LinearMap.range_comp]
  rfl

/-- The semantic basis-(20) index has the original M4 row dimension.  The
equivalence records the finite reindexing explicitly so semantic indices remain
available to the coordinate theorems. -/
noncomputable def CompleteBasis26.physicalFourthIndexEquiv
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    construction.fourth.PhysicalFourthIndex ≃ Fin i := by
  let physicalBasis := construction.fourth.physicalFourthBasis hnormal
    construction.presentInRow construction.omittedDisjoint
    construction.core_sup_complement
  letI : Fintype construction.fourth.PhysicalFourthIndex :=
    FiniteDimensional.fintypeBasisIndex physicalBasis
  apply Fintype.equivOfCardEq
  exact (Module.finrank_eq_card_basis physicalBasis).symm.trans
    ((Assembly.generatedFactorRowSpace_finrank A 3).trans (Fintype.card_fin i).symm)

/-- The completed semantic M4 row, reindexed to the original `Fin i` row
carrier while retaining the explicit semantic index equivalence. -/
noncomputable def CompleteBasis26.physicalFourthFinRow
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    FullRowRankMap (Fin i) construction.AmbientIndex :=
  FullRowRankMap.ofRows
    (fun row => construction.physicalFourthRowVector hnormal
      ((construction.physicalFourthIndexEquiv hnormal).symm row))
    ((construction.physicalFourthRowVector_linearIndependent hnormal).comp
      (construction.physicalFourthIndexEquiv hnormal).symm
      (construction.physicalFourthIndexEquiv hnormal).symm.injective)

/-- Reindexing the semantic M4 basis does not change its transported physical
rowspace. -/
theorem CompleteBasis26.physicalFourthFinRow_rowSpace
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    (construction.physicalFourthFinRow hnormal).rowSpace =
      (Assembly.generatedFactorRowSpace A 3).map
        construction.ambientCoordinateEquiv.toLinearMap := by
  rw [CompleteBasis26.physicalFourthFinRow, FullRowRankMap.rowSpace_ofRows]
  have hrange : Set.range (fun row => construction.physicalFourthRowVector hnormal
      ((construction.physicalFourthIndexEquiv hnormal).symm row)) =
      Set.range (construction.physicalFourthRowVector hnormal) := by
    ext x
    constructor
    · rintro ⟨row, rfl⟩
      exact ⟨(construction.physicalFourthIndexEquiv hnormal).symm row, rfl⟩
    · rintro ⟨index, rfl⟩
      exact ⟨construction.physicalFourthIndexEquiv hnormal index, by simp⟩
  rw [hrange]
  let physicalBasis := construction.fourth.physicalFourthBasis hnormal
    construction.presentInRow construction.omittedDisjoint
    construction.core_sup_complement
  have hrange' : Set.range (construction.physicalFourthRowVector hnormal) =
      construction.ambientCoordinateEquiv.toLinearMap ''
        Set.range (fun index => (physicalBasis index : GeneratedAmbient A)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange', ← Submodule.map_span]
  rw [span_submodule_basis_coe
    (Assembly.generatedFactorRowSpace A 3) physicalBasis]

/-- The transported original fourth row and the completed semantic fourth row
have exactly the same rowspace in basis-(26) coordinates. -/
theorem CompleteBasis26.paperRows_fourth_rowSpace
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    (construction.paperRows 3).rowSpace =
      (construction.physicalFourthFinRow hnormal).rowSpace := by
  rw [construction.paperRows_rowSpace 3]
  exact (construction.physicalFourthFinRow_rowSpace hnormal).symm

/-- Equation (26), M4 coordinate formula on the original finite row carrier. -/
theorem CompleteBasis26.physicalFourthFinRow_form18Coordinate
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (index : construction.fourth.FinalSection5Index)
    (coordinate : CompleteForm18Index A construction.removedBlock construction.complement) :
    (construction.physicalFourthFinRow hnormal :
        (Fin i → F2) →ₗ[F2]
          (construction.AmbientIndex → F2))
        (Pi.single (construction.physicalFourthIndexEquiv hnormal
          (Sum.inl (Sum.inl index))) 1)
        (Sum.inl (Sum.inl coordinate)) =
      (construction.fourth.finalSection5Basis index :
        CompleteForm18Index A construction.removedBlock construction.complement →₀ F2)
        coordinate := by
  rw [CompleteBasis26.physicalFourthFinRow]
  rw [FullRowRankMap.ofRows_apply_single]
  rw [(construction.physicalFourthIndexEquiv hnormal).symm_apply_apply]
  exact construction.physicalFourthRowVector_form18Coordinate hnormal index coordinate

/-- A basis-invariant row function cannot distinguish the transported original
M4 row from the completed equation-(26) M4 presentation. -/
theorem CompleteBasis26.basisInvariant_paperRows_fourth_eq_physicalFourth
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    [Fintype construction.AmbientIndex] [DecidableEq construction.AmbientIndex]
    {V : Type v} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (F : HVertex (Fin i) V → ℝ) (hF : BasisInvariant F)
    (x : HVertex construction.AmbientIndex V) :
    F (tupleLinearMapAction
        (construction.paperRows 3 :
          (Fin i → F2) →ₗ[F2]
            (construction.AmbientIndex → F2)) x) =
      F (tupleLinearMapAction
        (construction.physicalFourthFinRow hnormal :
          (Fin i → F2) →ₗ[F2]
            (construction.AmbientIndex → F2)) x) := by
  exact FullRowRankMap.basisInvariant_tupleLinearMapAction_of_rowSpace_eq hF
    (construction.paperRows 3) (construction.physicalFourthFinRow hnormal)
    (construction.paperRows_fourth_rowSpace hnormal) x

end

end Grassmann.Pseudorandom.NormalForm.Generated
