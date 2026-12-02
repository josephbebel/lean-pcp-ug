import Grassmann.Pseudorandom.NormalForm.ThirdCoordinate.CompleteThirdH3Basis

/-!
# The physical third-row basis

The M3 basis after H3 removal is lifted through the common H4 quotient by its
actual complete-basis vectors and completed by the common-intersection rows.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section


variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The final semantic source index for physical M3. -/
abbrev CompleteBasis26.PhysicalThirdIndex (construction : CompleteBasis26 A) :=
  construction.ThirdH3Index ⊕
    Fin (Module.finrank F2 (Assembly.generatedFactorFourwiseIntersection A))

/-- The actual complete ambient vectors lifting the M3 basis after H3. -/
noncomputable def CompleteBasis26.thirdH4Vector
    (construction : CompleteBasis26 A) :
    construction.ThirdH3Index → Assembly.generatedFactorRowSpace A 2
  | Sum.inl index =>
      ⟨construction.thirdForm18Vector index,
        construction.thirdForm18Vector_mem index⟩
  | Sum.inr index => by
      let vector := construction.ambientBasis (Sum.inl (Sum.inr index.1))
      refine ⟨vector, ?_⟩
      have hquotient :
          (Assembly.generatedFactorFourwiseIntersection A).mkQ vector ∈
            fourwiseQuotientRows A 2 :=
        (construction.removedSupport index.1 2).2 index.2
      rcases hquotient with ⟨rowVector, hrowVector, heq⟩
      have hdifference : vector - rowVector ∈
          Assembly.generatedFactorFourwiseIntersection A :=
        (Submodule.Quotient.eq
          (Assembly.generatedFactorFourwiseIntersection A)).mp heq.symm
      have hcommon : Assembly.generatedFactorFourwiseIntersection A ≤
          Assembly.generatedFactorRowSpace A 2 := fun _ hx => hx.1.2
      have hsum : vector = (vector - rowVector) + rowVector := by abel
      rw [hsum]
      exact (Assembly.generatedFactorRowSpace A 2).add_mem
        (hcommon hdifference) hrowVector

/-- The actual complete ambient common row, regarded inside physical M3. -/
def CompleteBasis26.thirdCommonRow
    (construction : CompleteBasis26 A)
    (index : Fin (Module.finrank F2
      (Assembly.generatedFactorFourwiseIntersection A))) :
    Assembly.generatedFactorRowSpace A 2 :=
  ⟨construction.ambientBasis (Sum.inr index), by
    rw [construction.commonRows]
    exact (Module.finBasisOfFinrankEq F2
      (Assembly.generatedFactorFourwiseIntersection A) rfl index).2.1.2⟩

/-- Each actual ambient lift has the prescribed M3 image after H4. -/
theorem CompleteBasis26.thirdH4Vector_quotient
    (construction : CompleteBasis26 A) (index : construction.ThirdH3Index) :
    ((Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
        (Assembly.generatedFactorRowSpace A 2).subtype)
        (construction.thirdH4Vector index) = construction.thirdH3Basis index := by
  cases index with
  | inl formIndex =>
      exact (construction.thirdH3Basis_form18 formIndex).symm
  | inr presentIndex =>
      change (Assembly.generatedFactorFourwiseIntersection A).mkQ
          (construction.ambientBasis (Sum.inl (Sum.inr presentIndex.1))) = _
      rw [construction.removedQuotient, construction.thirdH3Basis_present]

/-- The Section 5 physical basis of M3, retaining its diagonal form-(18), H3,
and common H4 rows exactly. -/
noncomputable def CompleteBasis26.physicalThirdBasis
    (construction : CompleteBasis26 A) :
    Module.Basis construction.PhysicalThirdIndex F2
      (Assembly.generatedFactorRowSpace A 2) := by
  let row := Assembly.generatedFactorRowSpace A 2
  let common := Assembly.generatedFactorFourwiseIntersection A
  let lift := construction.thirdH4Vector
  let commonRows := construction.thirdCommonRow
  have hliftIndependent : LinearIndependent F2
      ((common.mkQ.comp row.subtype) ∘ lift) := by
    have hmap : (common.mkQ.comp row.subtype) ∘ lift =
        fun index => (construction.thirdH3Basis index : FourwiseQuotientAmbient A) := by
      funext index
      exact construction.thirdH4Vector_quotient index
    rw [hmap]
    exact construction.thirdH3Basis.linearIndependent.map'
      (fourwiseQuotientRows A 2).subtype (Submodule.ker_subtype _)
  have hliftSpan :
      (Submodule.span F2 (Set.range lift)).map (common.mkQ.comp row.subtype) =
        row.map common.mkQ := by
    rw [Submodule.map_span, ← Set.range_comp]
    have hmap : (common.mkQ.comp row.subtype) ∘ lift =
        fun index => (construction.thirdH3Basis index : FourwiseQuotientAmbient A) := by
      funext index
      exact construction.thirdH4Vector_quotient index
    rw [hmap]
    exact span_submodule_basis_coe (fourwiseQuotientRows A 2)
      construction.thirdH3Basis
  have hcommonIndependent : LinearIndependent F2 commonRows := by
    apply LinearIndependent.of_comp row.subtype
    change LinearIndependent F2 (fun index => construction.ambientBasis (Sum.inr index))
    exact construction.ambientBasis.linearIndependent.comp Sum.inr Sum.inr_injective
  have hcommonSpan : Submodule.span F2 (Set.range commonRows) =
      common.comap row.subtype := by
    apply Submodule.map_injective_of_injective row.subtype_injective
    rw [Submodule.map_span, Submodule.map_comap_subtype]
    have himage : row.subtype '' Set.range commonRows =
        Set.range (commonFourwiseRow A) := by
      ext x
      constructor
      · rintro ⟨_, ⟨index, rfl⟩, rfl⟩
        exact ⟨index, (construction.commonRows index).symm⟩
      · rintro ⟨index, rfl⟩
        exact ⟨commonRows index, ⟨index, rfl⟩, construction.commonRows index⟩
    rw [himage]
    change Submodule.span F2
        (Set.range fun index =>
          ((Module.finBasisOfFinrankEq F2 common rfl index : common) :
            GeneratedAmbient A)) =
      row ⊓ common
    rw [span_submodule_basis_coe common
      (Module.finBasisOfFinrankEq F2 common rfl), inf_eq_right.mpr]
    exact fun _ hx => hx.1.2
  exact PullbackBasis.submoduleQuotientPullbackCompletionBasis
    row common lift commonRows hliftIndependent hliftSpan
    hcommonIndependent hcommonSpan

/-- The physical M3 basis retains every post-H3 basis vector under H4. -/
theorem CompleteBasis26.physicalThirdBasis_quotient
    (construction : CompleteBasis26 A) (index : construction.ThirdH3Index) :
    (Assembly.generatedFactorFourwiseIntersection A).mkQ
        (construction.physicalThirdBasis (Sum.inl index) : GeneratedAmbient A) =
      construction.thirdH3Basis index := by
  change ((Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
      (Assembly.generatedFactorRowSpace A 2).subtype)
      (construction.physicalThirdBasis (Sum.inl index)) = _
  rw [show construction.physicalThirdBasis (Sum.inl index) =
      construction.thirdH4Vector index by
    simp [CompleteBasis26.physicalThirdBasis,
      PullbackBasis.submoduleQuotientPullbackCompletionBasis,
      PullbackBasis.pullbackCompletionBasis]]
  exact construction.thirdH4Vector_quotient index

/-- The form-(18) branch of the physical M3 basis is the actual diagonal
ambient row, including `p+q` on every mixed index. -/
theorem CompleteBasis26.physicalThirdBasis_form18
    (construction : CompleteBasis26 A) (index : construction.ThirdForm18Index) :
    (construction.physicalThirdBasis (Sum.inl (Sum.inl index)) :
      GeneratedAmbient A) = construction.thirdForm18Vector index := by
  simp [CompleteBasis26.physicalThirdBasis,
    PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    PullbackBasis.pullbackCompletionBasis, CompleteBasis26.thirdH4Vector]

/-- The H3 branch of the physical M3 basis is the actual complete ambient
coordinate belonging to the displayed removed row. -/
theorem CompleteBasis26.physicalThirdBasis_present
    (construction : CompleteBasis26 A)
    (index : ThreeWisePresentIndex construction.removedBlock 2) :
    (construction.physicalThirdBasis (Sum.inl (Sum.inr index)) :
      GeneratedAmbient A) =
      construction.ambientBasis (Sum.inl (Sum.inr index.1)) := by
  simp [CompleteBasis26.physicalThirdBasis,
    PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    PullbackBasis.pullbackCompletionBasis, CompleteBasis26.thirdH4Vector]

/-- The last branch of the physical M3 basis is exactly the common H4 row. -/
theorem CompleteBasis26.physicalThirdBasis_common
    (construction : CompleteBasis26 A)
    (index : Fin (Module.finrank F2
      (Assembly.generatedFactorFourwiseIntersection A))) :
    (construction.physicalThirdBasis (Sum.inr index) : GeneratedAmbient A) =
      construction.ambientBasis (Sum.inr index) := by
  simp [CompleteBasis26.physicalThirdBasis,
    PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    PullbackBasis.pullbackCompletionBasis, CompleteBasis26.thirdCommonRow]

end

end Grassmann.Pseudorandom.NormalForm.Generated
