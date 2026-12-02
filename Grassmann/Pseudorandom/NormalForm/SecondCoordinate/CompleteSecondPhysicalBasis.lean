import Grassmann.Pseudorandom.NormalForm.CoordinateBases.CompletePaperRows
import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.GeneratedSecondRow

/-!
# The physical second-row basis

The basis-(26) coordinates selected by the exact M2 support predicate form a
basis of the physical second rowspace.  Reindexing this basis to the original
row carrier gives the semantic M2 presentation needed by Lemma 7.3.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The basis-(26) coordinates carried by the physical second row. -/
abbrev CompleteBasis26.SecondIndex (construction : CompleteBasis26 A) :=
  {coordinate : construction.AmbientIndex //
    completeBasis26IsSecondRow A construction.removedBlock
      construction.complement coordinate}

/-- A selected basis-(26) vector, regarded as a vector in the physical M2
rowspace. -/
noncomputable def CompleteBasis26.secondBasisVector
    (construction : CompleteBasis26 A) (coordinate : construction.SecondIndex) :
    Assembly.generatedFactorRowSpace A 1 := by
  refine ⟨construction.ambientBasis coordinate.1, ?_⟩
  have hmem : construction.ambientBasis coordinate.1 ∈
      Submodule.span F2
        (construction.ambientBasis ''
          {index | completeBasis26IsSecondRow A construction.removedBlock
            construction.complement index}) :=
    Submodule.subset_span ⟨coordinate.1, coordinate.2, rfl⟩
  rw [completeBasis26SecondRow_span_eq A construction.removedBlock
    construction.presentInRow construction.omittedDisjoint
    (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
      construction.tripleIntersectionVanishes)
    construction.complement construction.complement_le construction.ambientBasis
    construction.form18Quotient construction.removedQuotient construction.form18RowLaws
    construction.commonRows] at hmem
  exact hmem

/-- The selected basis-(26) vectors are linearly independent inside M2. -/
theorem CompleteBasis26.secondBasisVector_linearIndependent
    (construction : CompleteBasis26 A) :
    LinearIndependent F2 construction.secondBasisVector := by
  apply LinearIndependent.of_comp (Assembly.generatedFactorRowSpace A 1).subtype
  change LinearIndependent F2 (fun coordinate : construction.SecondIndex =>
    construction.ambientBasis coordinate.1)
  exact construction.ambientBasis.linearIndependent.comp Subtype.val
    Subtype.val_injective

/-- The selected basis-(26) vectors span all of the physical M2 rowspace. -/
theorem CompleteBasis26.secondBasisVector_span
    (construction : CompleteBasis26 A) :
    Submodule.span F2 (Set.range construction.secondBasisVector) = ⊤ := by
  let row := Assembly.generatedFactorRowSpace A 1
  apply Submodule.map_injective_of_injective row.subtype_injective
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
  have hrange : Set.range (row.subtype ∘ construction.secondBasisVector) =
      construction.ambientBasis ''
        {index | completeBasis26IsSecondRow A construction.removedBlock
          construction.complement index} := by
    ext x
    constructor
    · rintro ⟨coordinate, rfl⟩
      exact ⟨coordinate.1, coordinate.2, rfl⟩
    · rintro ⟨coordinate, hcoordinate, rfl⟩
      exact ⟨⟨coordinate, hcoordinate⟩, rfl⟩
  rw [hrange]
  exact completeBasis26SecondRow_span_eq A construction.removedBlock
    construction.presentInRow construction.omittedDisjoint
    (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
      construction.tripleIntersectionVanishes)
    construction.complement construction.complement_le construction.ambientBasis
    construction.form18Quotient construction.removedQuotient construction.form18RowLaws
    construction.commonRows

/-- The exact semantic basis of the physical M2 rowspace. -/
noncomputable def CompleteBasis26.physicalSecondBasis
    (construction : CompleteBasis26 A) :
    Module.Basis construction.SecondIndex F2
      (Assembly.generatedFactorRowSpace A 1) :=
  Module.Basis.mk construction.secondBasisVector_linearIndependent
    (by rw [construction.secondBasisVector_span])

/-- The semantic M2 basis has the original row dimension. -/
noncomputable def CompleteBasis26.physicalSecondIndexEquiv
    (construction : CompleteBasis26 A) : construction.SecondIndex ≃ Fin i := by
  letI : Fintype construction.AmbientIndex :=
    FiniteDimensional.fintypeBasisIndex construction.ambientBasis
  letI : Fintype construction.SecondIndex := Fintype.ofFinite _
  apply Fintype.equivOfCardEq
  exact (Module.finrank_eq_card_basis construction.physicalSecondBasis).symm.trans
    ((Assembly.generatedFactorRowSpace_finrank A 1).trans (Fintype.card_fin i).symm)

/-- One semantic M2 basis vector in the simultaneous basis-(26) coordinates. -/
noncomputable def CompleteBasis26.physicalSecondRowVector
    (construction : CompleteBasis26 A) (coordinate : construction.SecondIndex) :
    construction.AmbientIndex → F2 :=
  construction.ambientCoordinateEquiv
    (construction.physicalSecondBasis coordinate : GeneratedAmbient A)

/-- A semantic M2 basis vector is the corresponding unit coordinate in the
simultaneous basis (26). -/
theorem CompleteBasis26.physicalSecondRowVector_eq_single
    (construction : CompleteBasis26 A) [DecidableEq construction.AmbientIndex]
    (coordinate : construction.SecondIndex) :
    construction.physicalSecondRowVector coordinate =
      Pi.single coordinate.1 1 := by
  classical
  unfold CompleteBasis26.physicalSecondRowVector
    CompleteBasis26.physicalSecondBasis
    CompleteBasis26.ambientCoordinateEquiv
  rw [Module.Basis.mk_apply, LinearEquiv.trans_apply]
  unfold CompleteBasis26.secondBasisVector
  rw [construction.ambientBasis.repr_self, Finsupp.linearEquivFunOnFinite_single]

/-- The semantic M2 row on the original finite row carrier. -/
noncomputable def CompleteBasis26.physicalSecondFinRow
    (construction : CompleteBasis26 A) :
    FullRowRankMap (Fin i) construction.AmbientIndex :=
  FullRowRankMap.ofRows
    (fun row => construction.physicalSecondRowVector
      (construction.physicalSecondIndexEquiv.symm row))
    ((construction.physicalSecondBasis.linearIndependent.map'
        (Assembly.generatedFactorRowSpace A 1).subtype (Submodule.ker_subtype _)).map'
      construction.ambientCoordinateEquiv.toLinearMap (by simp) |>.comp
        construction.physicalSecondIndexEquiv.symm
        construction.physicalSecondIndexEquiv.symm.injective)

-- Technical limitation: transporting the rowspace through `physicalSecondFinRow`
-- encounters distinct `AddCommMonoid (construction.AmbientIndex → F2)` instance
-- paths: the independence proof uses `Pi.addCommGroup.toAddCommMonoid`, while
-- `FullRowRankMap.ofRows_apply_single` and `rowSpace_ofRows` use
-- `Pi.addCommMonoid`.  The definitions above remain available; this module
-- does not provide the corresponding transported basis and rowspace theorems.

end

end Grassmann.Pseudorandom.NormalForm.Generated
