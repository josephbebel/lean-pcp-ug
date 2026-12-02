import Grassmann.Pseudorandom.NormalForm.CoordinateBases.CompletePaperRows
import Grassmann.Pseudorandom.NormalForm.FirstCoordinate.GeneratedFirstRow

/-!
# The physical first-row basis

The complete basis-(26) coordinates selected by the exact M1 predicate form a
basis of the physical first rowspace.  Reindexing this basis to the original
row carrier gives the semantic M1 presentation required by Lemma 7.2.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The complete basis-(26) coordinates carried by the physical first row. -/
abbrev CompleteBasis26.FirstIndex (construction : CompleteBasis26 A) :=
  {coordinate : construction.AmbientIndex //
    completeBasis26IsFirstRow A construction.removedBlock
      construction.complement coordinate}

/-- A selected basis-(26) vector, regarded as a vector in the physical M1 rowspace. -/
noncomputable def CompleteBasis26.firstBasisVector
    (construction : CompleteBasis26 A) (coordinate : construction.FirstIndex) :
    Assembly.generatedFactorRowSpace A 0 := by
  refine ⟨construction.ambientBasis coordinate.1, ?_⟩
  have hmem : construction.ambientBasis coordinate.1 ∈
      Submodule.span F2
        (construction.ambientBasis ''
          {index | completeBasis26IsFirstRow A construction.removedBlock
            construction.complement index}) :=
    Submodule.subset_span ⟨coordinate.1, coordinate.2, rfl⟩
  rw [completeBasis26FirstRow_span_eq A construction.removedBlock
    construction.presentInRow construction.omittedDisjoint
    (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
      construction.tripleIntersectionVanishes)
    construction.complement construction.ambientBasis construction.form18Quotient
    construction.removedQuotient construction.form18RowLaws construction.commonRows] at hmem
  exact hmem

/-- The selected complete basis vectors remain independent inside M1. -/
theorem CompleteBasis26.firstBasisVector_linearIndependent
    (construction : CompleteBasis26 A) :
    LinearIndependent F2 construction.firstBasisVector := by
  apply LinearIndependent.of_comp (Assembly.generatedFactorRowSpace A 0).subtype
  change LinearIndependent F2 (fun coordinate : construction.FirstIndex =>
    construction.ambientBasis coordinate.1)
  exact construction.ambientBasis.linearIndependent.comp Subtype.val
    Subtype.val_injective

/-- The selected complete basis vectors span all of the physical M1 rowspace. -/
theorem CompleteBasis26.firstBasisVector_span
    (construction : CompleteBasis26 A) :
    Submodule.span F2 (Set.range construction.firstBasisVector) = ⊤ := by
  let row := Assembly.generatedFactorRowSpace A 0
  apply Submodule.map_injective_of_injective row.subtype_injective
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
  have hrange : Set.range (row.subtype ∘ construction.firstBasisVector) =
      construction.ambientBasis ''
        {index | completeBasis26IsFirstRow A construction.removedBlock
          construction.complement index} := by
    ext x
    constructor
    · rintro ⟨coordinate, rfl⟩
      exact ⟨coordinate.1, coordinate.2, rfl⟩
    · rintro ⟨coordinate, hcoordinate, rfl⟩
      exact ⟨⟨coordinate, hcoordinate⟩, rfl⟩
  rw [hrange]
  exact completeBasis26FirstRow_span_eq A construction.removedBlock
    construction.presentInRow construction.omittedDisjoint
    (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
      construction.tripleIntersectionVanishes)
    construction.complement construction.ambientBasis construction.form18Quotient
    construction.removedQuotient construction.form18RowLaws construction.commonRows

/-- The exact semantic basis of the physical M1 rowspace. -/
noncomputable def CompleteBasis26.physicalFirstBasis
    (construction : CompleteBasis26 A) :
    Module.Basis construction.FirstIndex F2
      (Assembly.generatedFactorRowSpace A 0) :=
  Module.Basis.mk construction.firstBasisVector_linearIndependent
    (by rw [construction.firstBasisVector_span])

/-- The semantic M1 basis has the original row dimension. -/
noncomputable def CompleteBasis26.physicalFirstIndexEquiv
    (construction : CompleteBasis26 A) : construction.FirstIndex ≃ Fin i := by
  letI : Fintype construction.AmbientIndex :=
    FiniteDimensional.fintypeBasisIndex construction.ambientBasis
  letI : Fintype construction.FirstIndex := Fintype.ofFinite _
  apply Fintype.equivOfCardEq
  exact (Module.finrank_eq_card_basis construction.physicalFirstBasis).symm.trans
    ((Assembly.generatedFactorRowSpace_finrank A 0).trans (Fintype.card_fin i).symm)

/-- One semantic M1 basis vector in the simultaneous basis-(26) coordinates. -/
noncomputable def CompleteBasis26.physicalFirstRowVector
    (construction : CompleteBasis26 A) (coordinate : construction.FirstIndex) :
    construction.AmbientIndex → F2 :=
  construction.ambientCoordinateEquiv
    (construction.physicalFirstBasis coordinate : GeneratedAmbient A)

/-- A semantic M1 basis vector is its unit coordinate in the complete ambient basis. -/
theorem CompleteBasis26.physicalFirstRowVector_eq_single
    (construction : CompleteBasis26 A) [DecidableEq construction.AmbientIndex]
    (coordinate : construction.FirstIndex) :
    construction.physicalFirstRowVector coordinate = Pi.single coordinate.1 1 := by
  classical
  unfold CompleteBasis26.physicalFirstRowVector CompleteBasis26.physicalFirstBasis
    CompleteBasis26.ambientCoordinateEquiv
  rw [Module.Basis.mk_apply, LinearEquiv.trans_apply]
  unfold CompleteBasis26.firstBasisVector
  rw [construction.ambientBasis.repr_self, Finsupp.linearEquivFunOnFinite_single]

/-- The semantic M1 row on the original finite row carrier. -/
noncomputable def CompleteBasis26.physicalFirstFinRow
    (construction : CompleteBasis26 A) :
    FullRowRankMap (Fin i) construction.AmbientIndex :=
  FullRowRankMap.ofRows
    (fun row => construction.physicalFirstRowVector
      (construction.physicalFirstIndexEquiv.symm row))
    ((construction.physicalFirstBasis.linearIndependent.map'
        (Assembly.generatedFactorRowSpace A 0).subtype (Submodule.ker_subtype _)).map'
      construction.ambientCoordinateEquiv.toLinearMap (by simp) |>.comp
        construction.physicalFirstIndexEquiv.symm
        construction.physicalFirstIndexEquiv.symm.injective)

-- Identifying the row space of `physicalFirstFinRow` with the paper row
-- requires aligning the additive structure on the coordinate space used
-- by `ambientCoordinateEquiv.toLinearMap` and `FullRowRankMap.rowSpace_ofRows`.

end

end Grassmann.Pseudorandom.NormalForm.Generated
