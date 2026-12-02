import Grassmann.Pseudorandom.NormalForm.ThirdCoordinate.CompleteThirdForm18

/-!
# Pulling the physical third-row basis across H3

The diagonal form-(18) basis of the third complete quotient row is lifted to
the fourwise quotient row and completed by exactly the three H3 blocks present
in M3.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section


variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The semantic M3 coordinates after pulling the form-(18) family across H3. -/
abbrev CompleteBasis26.ThirdH3Index (construction : CompleteBasis26 A) :=
  construction.ThirdForm18Index ⊕
    ThreeWisePresentIndex construction.removedBlock 2

/-- A diagonal form-(18) M3 row, viewed in the physical third row after H4. -/
noncomputable def CompleteBasis26.thirdForm18Row
    (construction : CompleteBasis26 A) (index : construction.ThirdForm18Index) :
    fourwiseQuotientRows A 2 :=
  ⟨(Assembly.generatedFactorFourwiseIntersection A).mkQ
      (construction.thirdForm18Vector index),
    ⟨construction.thirdForm18Vector index,
      construction.thirdForm18Vector_mem index, rfl⟩⟩

/-- A semantic H3 basis row carried by M3. -/
def CompleteBasis26.thirdPresentH3Row
    (construction : CompleteBasis26 A)
    (index : ThreeWisePresentIndex construction.removedBlock 2) :
    fourwiseQuotientRows A 2 :=
  ⟨threeWiseRemovedRow construction.removedBlock index.1,
    construction.presentInRow index.1.1 2 index.2.symm
      (threeWiseRemovedBlockBasis construction.removedBlock index.1.1 index.1.2).2⟩

/-- The diagonal form-(18) rows have the canonical M3 image after H3. -/
theorem CompleteBasis26.thirdForm18Row_quotient
    (construction : CompleteBasis26 A) (index : construction.ThirdForm18Index) :
    ((threeWiseRemovedSpace construction.removedBlock).mkQ.comp
        (fourwiseQuotientRows A 2).subtype)
        (construction.thirdForm18Row index) =
      FirstThree.coreTailThirdRowForm18Family
        (completeForm18Core_le_pairSpan A construction.removedBlock)
        construction.pair_inf_form18Core_eq_bot
        (Module.Basis.ofVectorSpace F2 construction.complement) index :=
  construction.thirdForm18Vector_quotient index

/-- The Section 5 M3 family after restoring its three present H3 blocks. -/
noncomputable def CompleteBasis26.thirdH3Basis
    (construction : CompleteBasis26 A) :
    Module.Basis construction.ThirdH3Index F2 (fourwiseQuotientRows A 2) := by
  let row := fourwiseQuotientRows A 2
  let removed := threeWiseRemovedSpace construction.removedBlock
  let formRows := construction.thirdForm18Row
  let presentRows := construction.thirdPresentH3Row
  have hformIndependent : LinearIndependent F2
      ((removed.mkQ.comp row.subtype) ∘ formRows) := by
    have hmap : (removed.mkQ.comp row.subtype) ∘ formRows =
        FirstThree.coreTailThirdRowForm18Family
          (completeForm18Core_le_pairSpan A construction.removedBlock)
          construction.pair_inf_form18Core_eq_bot
          (Module.Basis.ofVectorSpace F2 construction.complement) := by
      funext index
      exact construction.thirdForm18Row_quotient index
    rw [hmap]
    have hdisjoint : Disjoint (completeForm18Core A construction.removedBlock)
        construction.complement :=
      construction.complement_disjoint.mono
        (completeForm18Core_le_pairSpan A construction.removedBlock) le_rfl
    exact FirstThree.coreTailThirdRowForm18Family_linearIndependent
      (completeForm18Core_le_pairSpan A construction.removedBlock)
      construction.pair_inf_form18Core_eq_bot hdisjoint
      (Module.Basis.ofVectorSpace F2 construction.complement)
  have hformSpan :
      (Submodule.span F2 (Set.range formRows)).map
          (removed.mkQ.comp row.subtype) = row.map removed.mkQ := by
    rw [Submodule.map_span, ← Set.range_comp]
    have hmap : (removed.mkQ.comp row.subtype) ∘ formRows =
        FirstThree.coreTailThirdRowForm18Family
          (completeForm18Core_le_pairSpan A construction.removedBlock)
          construction.pair_inf_form18Core_eq_bot
          (Module.Basis.ofVectorSpace F2 construction.complement) := by
      funext index
      exact construction.thirdForm18Row_quotient index
    rw [hmap]
    change Submodule.span F2
        (Set.range (FirstThree.coreTailThirdRowForm18Family
          (completeForm18Core_le_pairSpan A construction.removedBlock)
          construction.pair_inf_form18Core_eq_bot
          (Module.Basis.ofVectorSpace F2 construction.complement))) =
      completeThreeWiseQuotientRows A construction.removedBlock 2
    exact FirstThree.coreTailThirdRowForm18Family_span
      (completeForm18Core_le_pairSpan A construction.removedBlock)
      construction.pair_inf_form18Core_eq_bot construction.core_sup_complement
      (Module.Basis.ofVectorSpace F2 construction.complement)
  have hblocks := threeWiseRemovedBlocks_iSupIndep
    (fourwiseQuotientRows A) construction.removedBlock
    construction.presentInRow construction.omittedDisjoint
  have hpresentIndependent : LinearIndependent F2 presentRows := by
    apply LinearIndependent.of_comp row.subtype
    exact (threeWiseRemovedRows_linearIndependent construction.removedBlock hblocks).comp
      Subtype.val Subtype.val_injective
  have hpresentSpan : Submodule.span F2 (Set.range presentRows) =
      removed.comap row.subtype := by
    apply Submodule.map_injective_of_injective row.subtype_injective
    rw [Submodule.map_span, Submodule.map_comap_subtype]
    have himage : row.subtype '' Set.range presentRows =
        threeWiseRemovedRow construction.removedBlock ''
          {index | (2 : Fin 4) ≠ index.1} := by
      ext x
      constructor
      · rintro ⟨_, ⟨index, rfl⟩, rfl⟩
        exact ⟨index.1, index.2, rfl⟩
      · rintro ⟨index, hindex, rfl⟩
        exact ⟨presentRows ⟨index, hindex⟩, ⟨⟨index, hindex⟩, rfl⟩, rfl⟩
    rw [himage, span_threeWisePresentRows_eq construction.removedBlock 2,
      inf_comm, threeWiseRemovedSpace_inf_rowSpace
        (fourwiseQuotientRows A) construction.removedBlock
        construction.presentInRow construction.omittedDisjoint 2]
  exact PullbackBasis.submoduleQuotientPullbackCompletionBasis
    row removed formRows presentRows hformIndependent hformSpan
    hpresentIndependent hpresentSpan

/-- The H3-pullback basis retains every diagonal form-(18) row exactly. -/
theorem CompleteBasis26.thirdH3Basis_form18
    (construction : CompleteBasis26 A) (index : construction.ThirdForm18Index) :
    (construction.thirdH3Basis (Sum.inl index) : FourwiseQuotientAmbient A) =
      (Assembly.generatedFactorFourwiseIntersection A).mkQ
        (construction.thirdForm18Vector index) := by
  simp [CompleteBasis26.thirdH3Basis,
    PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    PullbackBasis.pullbackCompletionBasis, CompleteBasis26.thirdForm18Row]

/-- The kernel part of the H3-pullback basis is exactly the H3 row displayed
by its semantic index. -/
theorem CompleteBasis26.thirdH3Basis_present
    (construction : CompleteBasis26 A)
    (index : ThreeWisePresentIndex construction.removedBlock 2) :
    (construction.thirdH3Basis (Sum.inr index) : FourwiseQuotientAmbient A) =
      threeWiseRemovedRow construction.removedBlock index.1 := by
  simp [CompleteBasis26.thirdH3Basis,
    PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    PullbackBasis.pullbackCompletionBasis, CompleteBasis26.thirdPresentH3Row]

end

end Grassmann.Pseudorandom.NormalForm.Generated
