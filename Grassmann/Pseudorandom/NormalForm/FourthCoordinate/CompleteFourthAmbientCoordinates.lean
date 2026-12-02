import Grassmann.Pseudorandom.NormalForm.CoordinateBases.CompleteBasis26
import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteFourthPhysicalBasis

/-!
# Ambient coordinates of the completed fourth-row basis

The complete ambient basis and the normalized fourth-row basis are constructed
through the same two quotient layers.  This file proves their exact coordinate
compatibility: the form-(18) coordinates of a physical fourth-row vector in
the ambient basis are precisely its coefficients after removing H4 and H3.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- Form-(18) coefficients of an arbitrary generated-ambient vector after the
two quotient maps. -/
noncomputable def CompleteBasis26.ambientForm18Coefficients
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    GeneratedAmbient A →ₗ[F2]
      (CompleteForm18Index A construction.removedBlock construction.complement →₀ F2) :=
  let quotient : GeneratedAmbient A →ₗ[F2]
      CompleteThreeWiseQuotientAmbient A construction.removedBlock :=
    (threeWiseRemovedSpace construction.removedBlock).mkQ.comp
      (Assembly.generatedFactorFourwiseIntersection A).mkQ
  let quotientInSpan : GeneratedAmbient A →ₗ[F2]
      completeForm18Span (A := A) (removedBlock := construction.removedBlock)
        (htriple := construction.tripleIntersectionVanishes)
        (complement := construction.complement) :=
    quotient.codRestrict _ fun _ => by
      rw [completeForm18Span_eq_top hnormal construction.core_sup_complement]
      exact Submodule.mem_top
  (completeForm18SpanBasis (A := A) (removedBlock := construction.removedBlock)
      (htriple := construction.tripleIntersectionVanishes)
      (complement := construction.complement)
      (hdisjoint := construction.complement_disjoint)).repr.toLinearMap.comp
    quotientInSpan

/-- Every generated-ambient vector has the same form-(18) coordinates in the
complete ambient basis as after the two paper quotient maps. -/
theorem CompleteBasis26.ambient_form18Coordinate
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (x : GeneratedAmbient A)
    (index : CompleteForm18Index A construction.removedBlock construction.complement) :
    construction.ambientBasis.repr (x : GeneratedAmbient A)
        (Sum.inl (Sum.inl index)) =
      construction.ambientForm18Coefficients hnormal x index := by
  let quotient : GeneratedAmbient A →ₗ[F2]
      CompleteThreeWiseQuotientAmbient A construction.removedBlock :=
    (threeWiseRemovedSpace construction.removedBlock).mkQ.comp
      (Assembly.generatedFactorFourwiseIntersection A).mkQ
  let quotientInSpan : GeneratedAmbient A →ₗ[F2]
      completeForm18Span (A := A) (removedBlock := construction.removedBlock)
        (htriple := construction.tripleIntersectionVanishes)
        (complement := construction.complement) :=
    quotient.codRestrict _ fun y => by
        rw [completeForm18Span_eq_top hnormal construction.core_sup_complement]
        exact Submodule.mem_top
  let left : GeneratedAmbient A →ₗ[F2] F2 :=
    (Finsupp.lapply (Sum.inl (Sum.inl index))).comp
      construction.ambientBasis.repr.toLinearMap
  let spanBasis := completeForm18SpanBasis (A := A)
    (removedBlock := construction.removedBlock)
    (htriple := construction.tripleIntersectionVanishes)
    (complement := construction.complement)
    (hdisjoint := construction.complement_disjoint)
  let right : GeneratedAmbient A →ₗ[F2] F2 :=
    (Finsupp.lapply index).comp
      (spanBasis.repr.toLinearMap.comp quotientInSpan)
  have hmaps : left = right := construction.ambientBasis.ext fun basisIndex => by
    rcases basisIndex with ((form18 | removed) | common)
    · dsimp only [left, right, LinearMap.comp_apply, Finsupp.lapply_apply]
      have hrepr := congrArg (fun c => c (Sum.inl (Sum.inl index)))
        (construction.ambientBasis.repr_self (Sum.inl (Sum.inl form18)))
      change construction.ambientBasis.repr
          (construction.ambientBasis (Sum.inl (Sum.inl form18)))
            (Sum.inl (Sum.inl index)) = _
      rw [hrepr]
      have hspan : quotientInSpan
          (construction.ambientBasis (Sum.inl (Sum.inl form18))) =
            spanBasis form18 := by
        apply Subtype.ext
        change (threeWiseRemovedSpace construction.removedBlock).mkQ
            ((Assembly.generatedFactorFourwiseIntersection A).mkQ
              (construction.ambientBasis (Sum.inl (Sum.inl form18)))) = _
        rw [construction.form18Quotient]
        exact (linearIndependentSpanBasis_coe_apply _ _ form18).symm
      have hspanRepr := congrArg (fun c => c index) (spanBasis.repr_self form18)
      rw [hspan]
      change (Finsupp.single (Sum.inl (Sum.inl form18)) 1)
          (Sum.inl (Sum.inl index)) = spanBasis.repr (spanBasis form18) index
      rw [hspanRepr]
      exact Finsupp.single_apply_left
        (Sum.inl_injective.comp Sum.inl_injective) form18 index 1
    · have hremoved : threeWiseRemovedRow construction.removedBlock removed ∈
          threeWiseRemovedSpace construction.removedBlock :=
        (le_iSup construction.removedBlock removed.1)
          (threeWiseRemovedBlockBasis construction.removedBlock removed.1 removed.2).2
      dsimp only [left, right, LinearMap.comp_apply, Finsupp.lapply_apply]
      have hrepr := congrArg (fun c => c (Sum.inl (Sum.inl index)))
        (construction.ambientBasis.repr_self (Sum.inl (Sum.inr removed)))
      change construction.ambientBasis.repr
          (construction.ambientBasis (Sum.inl (Sum.inr removed)))
            (Sum.inl (Sum.inl index)) = _
      rw [hrepr]
      have hspan : quotientInSpan
          (construction.ambientBasis (Sum.inl (Sum.inr removed))) = 0 := by
        apply Subtype.ext
        change (threeWiseRemovedSpace construction.removedBlock).mkQ
            ((Assembly.generatedFactorFourwiseIntersection A).mkQ
              (construction.ambientBasis (Sum.inl (Sum.inr removed)))) = 0
        rw [construction.removedQuotient]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hremoved
      rw [hspan]
      simp
    · have hcommon : commonFourwiseRow A common ∈
          Assembly.generatedFactorFourwiseIntersection A :=
        (Module.finBasisOfFinrankEq F2
          (Assembly.generatedFactorFourwiseIntersection A) rfl common).2
      dsimp only [left, right, LinearMap.comp_apply, Finsupp.lapply_apply]
      have hrepr := congrArg (fun c => c (Sum.inl (Sum.inl index)))
        (construction.ambientBasis.repr_self (Sum.inr common))
      change construction.ambientBasis.repr (construction.ambientBasis (Sum.inr common))
          (Sum.inl (Sum.inl index)) = _
      rw [hrepr]
      have hspan : quotientInSpan (construction.ambientBasis (Sum.inr common)) = 0 := by
        apply Subtype.ext
        change (threeWiseRemovedSpace construction.removedBlock).mkQ
            ((Assembly.generatedFactorFourwiseIntersection A).mkQ
              (construction.ambientBasis (Sum.inr common))) = 0
        rw [construction.commonRows]
        have hzero : (Assembly.generatedFactorFourwiseIntersection A).mkQ
            (commonFourwiseRow A common) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hcommon
        rw [hzero, map_zero]
      rw [hspan]
      simp
  have hx := LinearMap.congr_fun hmaps (x : GeneratedAmbient A)
  change left (x : GeneratedAmbient A) = _
  rw [hx]
  rfl

/-- Vectors from M1 or M3 have no coordinate in the M2-only `z` tail after
the complete quotient reduction. -/
theorem CompleteBasis26.ambientForm18Coefficients_z_eq_zero
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (row : Fin 4) (hrow : row = 0 ∨ row = 2)
    (x : GeneratedAmbient A) (hx : x ∈ Assembly.generatedFactorRowSpace A row)
    (index : CompleteForm18ZIndex A construction.removedBlock) :
    construction.ambientForm18Coefficients hnormal x
        (Sum.inr (Sum.inr (Sum.inr index))) = 0 := by
  let quotient : GeneratedAmbient A →ₗ[F2]
      CompleteThreeWiseQuotientAmbient A construction.removedBlock :=
    (threeWiseRemovedSpace construction.removedBlock).mkQ.comp
      (Assembly.generatedFactorFourwiseIntersection A).mkQ
  let family := completeForm18FullVariableFamily A construction.removedBlock
    (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
      construction.tripleIntersectionVanishes)
    construction.complement
  have hindependent : LinearIndependent F2 family :=
    FirstThree.coreTailFullVariableFamily_linearIndependent
      (FirstThree.thirdRowInPairSpan_le_pairSpan
        (completeThreeWiseQuotientRows A construction.removedBlock 0)
        (completeThreeWiseQuotientRows A construction.removedBlock 1)
        (completeThreeWiseQuotientRows A construction.removedBlock 2))
      (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot
        (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
          construction.tripleIntersectionVanishes))
      construction.complement_disjoint
      (Module.Basis.ofVectorSpace F2 construction.complement)
  have hquotient : quotient x ∈
      completeThreeWiseQuotientRows A construction.removedBlock row := by
    refine ⟨(Assembly.generatedFactorFourwiseIntersection A).mkQ x, ?_, rfl⟩
    exact ⟨x, hx, rfl⟩
  have hspan : quotient x ∈ Submodule.span F2 (Set.range family) := by
    change quotient x ∈ completeForm18Span
      (A := A) (removedBlock := construction.removedBlock)
        (htriple := construction.tripleIntersectionVanishes)
        (complement := construction.complement)
    rw [completeForm18Span_eq_top hnormal construction.core_sup_complement]
    exact Submodule.mem_top
  have hselected : quotient x ∈ Submodule.span F2
      (family '' {coordinate |
        FirstThree.coreTailFullVariableIsFirstRow coordinate}) ∨
      quotient x ∈ Submodule.span F2
        (family '' {coordinate |
          FirstThree.coreTailFullVariableIsThirdRow coordinate}) := by
    rcases hrow with rfl | rfl
    · exact Or.inl (by
        dsimp [family, completeForm18FullVariableFamily]
        rw [FirstThree.coreTailFullVariableFamily_image_isFirstRow_span]
        exact hquotient)
    · apply Or.inr
      apply FirstThree.coreTailFullVariableFamily_isThirdRow_span_ge
        (FirstThree.thirdRowInPairSpan_le_pairSpan
          (completeThreeWiseQuotientRows A construction.removedBlock 0)
          (completeThreeWiseQuotientRows A construction.removedBlock 1)
          (completeThreeWiseQuotientRows A construction.removedBlock 2))
        (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot
          (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
            construction.tripleIntersectionVanishes))
        construction.core_sup_complement
        (Module.Basis.ofVectorSpace F2 construction.complement)
        hquotient
  rcases hselected with hfirst | hthird
  · apply linearIndependentSpanBasis_repr_eq_zero_of_mem_span_image
      family hindependent _ (quotient x) hspan hfirst
    exact fun h => h
  · apply linearIndependentSpanBasis_repr_eq_zero_of_mem_span_image
      family hindependent _ (quotient x) hspan hthird
    exact fun h => h

/-- On the physical fourth row, the ambient coefficient map is the existing
fourth-row coefficient readout. -/
theorem CompleteBasis26.ambientForm18Coefficients_fourth
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (x : Assembly.generatedFactorRowSpace A 3) :
    construction.ambientForm18Coefficients hnormal (x : GeneratedAmbient A) =
      physicalFourthCoefficientReadout
        (htriple := construction.tripleIntersectionVanishes)
        (hdisjoint := construction.complement_disjoint)
        hnormal construction.core_sup_complement x := by
  rfl

/-- Every normalized Section 5.5 fourth-row basis vector has exactly its final
coefficient-basis coordinates in the simultaneous ambient basis. -/
theorem CompleteBasis26.physicalFourthBasis_form18Coordinate
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (index : construction.fourth.FinalSection5Index)
    (coordinate : CompleteForm18Index A construction.removedBlock construction.complement) :
    construction.ambientBasis.repr
        (construction.fourth.physicalFourthBasis hnormal construction.presentInRow
          construction.omittedDisjoint construction.core_sup_complement
          (Sum.inl (Sum.inl index)) : GeneratedAmbient A)
        (Sum.inl (Sum.inl coordinate)) =
      (construction.fourth.finalSection5Basis index :
        CompleteForm18Index A construction.removedBlock construction.complement →₀ F2)
        coordinate := by
  rw [construction.ambient_form18Coordinate hnormal]
  rw [construction.ambientForm18Coefficients_fourth hnormal]
  rw [construction.fourth.physicalFourthBasis_coefficients hnormal
    construction.presentInRow construction.omittedDisjoint
    construction.core_sup_complement]

/-- The complete ambient basis representation, with finite-support coordinates
viewed as ordinary functions. -/
noncomputable def CompleteBasis26.ambientCoordinateEquiv
    (construction : CompleteBasis26 A) :
    GeneratedAmbient A ≃ₗ[F2]
      (CompleteBasis26Index A construction.removedBlock construction.complement → F2) :=
  construction.ambientBasis.repr.trans
    (Finsupp.linearEquivFunOnFinite F2 F2
      (CompleteBasis26Index A construction.removedBlock construction.complement))

/-- One semantic basis-(20) row expressed in the simultaneous ambient
coordinates of equation (26). -/
noncomputable def CompleteBasis26.physicalFourthRowVector
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (index : construction.fourth.PhysicalFourthIndex) :
    CompleteBasis26Index A construction.removedBlock construction.complement → F2 :=
  construction.ambientCoordinateEquiv
    (construction.fourth.physicalFourthBasis hnormal construction.presentInRow
      construction.omittedDisjoint construction.core_sup_complement index :
        GeneratedAmbient A)

/-- The semantic basis-(20) row vectors remain linearly independent after the
simultaneous ambient coordinate change. -/
theorem CompleteBasis26.physicalFourthRowVector_linearIndependent
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    LinearIndependent F2 (construction.physicalFourthRowVector hnormal) := by
  let physicalBasis := construction.fourth.physicalFourthBasis hnormal
    construction.presentInRow construction.omittedDisjoint
    construction.core_sup_complement
  have hphysical : LinearIndependent F2
      (fun index => (physicalBasis index : GeneratedAmbient A)) :=
    physicalBasis.linearIndependent.map'
      (Assembly.generatedFactorRowSpace A 3).subtype (Submodule.ker_subtype _)
  exact hphysical.map' construction.ambientCoordinateEquiv.toLinearMap (by simp)

/-- The completed physical fourth-row basis, expressed in the simultaneous
ambient coordinates, is a full-row-rank paper presentation of M4. -/
noncomputable def CompleteBasis26.physicalFourthRow
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    FullRowRankMap construction.fourth.PhysicalFourthIndex
      (CompleteBasis26Index A construction.removedBlock construction.complement) := by
  let physicalBasis := construction.fourth.physicalFourthBasis hnormal
    construction.presentInRow construction.omittedDisjoint
    construction.core_sup_complement
  letI : Fintype construction.fourth.PhysicalFourthIndex :=
    FiniteDimensional.fintypeBasisIndex physicalBasis
  exact FullRowRankMap.ofRows (construction.physicalFourthRowVector hnormal)
    (construction.physicalFourthRowVector_linearIndependent hnormal)

/-- The semantic paper presentation has exactly the physical M4 rowspace,
transported into simultaneous ambient coordinates. -/
theorem CompleteBasis26.physicalFourthRow_rowSpace
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    (construction.physicalFourthRow hnormal).rowSpace =
      (Assembly.generatedFactorRowSpace A 3).map
        construction.ambientCoordinateEquiv.toLinearMap := by
  let physicalBasis := construction.fourth.physicalFourthBasis hnormal
    construction.presentInRow construction.omittedDisjoint
    construction.core_sup_complement
  letI : Fintype construction.fourth.PhysicalFourthIndex :=
    FiniteDimensional.fintypeBasisIndex physicalBasis
  rw [CompleteBasis26.physicalFourthRow, FullRowRankMap.rowSpace_ofRows]
  have hrange : Set.range (construction.physicalFourthRowVector hnormal) =
      construction.ambientCoordinateEquiv.toLinearMap ''
        Set.range (fun index => (physicalBasis index : GeneratedAmbient A)) := by
    rw [← Set.range_comp]
    rfl
  rw [hrange, ← Submodule.map_span]
  rw [span_submodule_basis_coe
    (Assembly.generatedFactorRowSpace A 3) physicalBasis]

/-- Equation (26), M4 row formula: every semantic Section 5.5 row vector has
its final form-(18) coefficient vector in the simultaneous ambient basis. -/
theorem CompleteBasis26.physicalFourthRowVector_form18Coordinate
    (construction : CompleteBasis26 A)
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (index : construction.fourth.FinalSection5Index)
    (coordinate : CompleteForm18Index A construction.removedBlock construction.complement) :
    construction.physicalFourthRowVector hnormal (Sum.inl (Sum.inl index))
        (Sum.inl (Sum.inl coordinate)) =
      (construction.fourth.finalSection5Basis index :
        CompleteForm18Index A construction.removedBlock construction.complement →₀ F2)
        coordinate := by
  unfold CompleteBasis26.physicalFourthRowVector
  change construction.ambientBasis.repr
      (construction.fourth.physicalFourthBasis hnormal construction.presentInRow
        construction.omittedDisjoint construction.core_sup_complement
        (Sum.inl (Sum.inl index)) : GeneratedAmbient A)
      (Sum.inl (Sum.inl coordinate)) = _
  exact construction.physicalFourthBasis_form18Coordinate hnormal index coordinate

end

end Grassmann.Pseudorandom.NormalForm.Generated
