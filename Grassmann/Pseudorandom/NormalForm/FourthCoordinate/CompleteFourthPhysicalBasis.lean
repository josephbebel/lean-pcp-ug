import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteFourthH3Basis

/-!
# The physical normalized fourth-row basis

The normalized fourth-row basis after H3 removal is pulled back across the
common H4 quotient and completed by the actual common-intersection basis.  The
result is the Section 5.5 basis inside the physical generated fourth rowspace.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section


variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
variable {htriple : ∀ missing,
  complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
variable {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
variable {hdisjoint : Disjoint
  (completeThreeWiseQuotientRows A removedBlock 0 ⊔
    completeThreeWiseQuotientRows A removedBlock 1)
  complement}
variable (fourth : CompleteFourthNormalForm
  A removedBlock htriple complement hdisjoint)

/-- Restrict the common-H4 quotient map to the physical fourth row and its
actual fourth quotient row. -/
noncomputable def fourthH4RowProjection :
    Assembly.generatedFactorRowSpace A 3 →ₗ[F2] fourwiseQuotientRows A 3 :=
  ((Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
      (Assembly.generatedFactorRowSpace A 3).subtype).codRestrict
    (fourwiseQuotientRows A 3) fun x => by
      change (Assembly.generatedFactorFourwiseIntersection A).mkQ
          (x : GeneratedAmbient A) ∈
        (Assembly.generatedFactorRowSpace A 3).map
          (Assembly.generatedFactorFourwiseIntersection A).mkQ
      exact ⟨x, x.2, rfl⟩

/-- Restrict the complete-H3 quotient map to the fourth fourwise-quotient row
and its final fourth quotient row. -/
noncomputable def fourthH3RowProjection :
    fourwiseQuotientRows A 3 →ₗ[F2] completeThreeWiseQuotientRows A removedBlock 3 :=
  ((threeWiseRemovedSpace removedBlock).mkQ.comp
      (fourwiseQuotientRows A 3).subtype).codRestrict
    (completeThreeWiseQuotientRows A removedBlock 3) fun x => by
      change (threeWiseRemovedSpace removedBlock).mkQ
          (x : FourwiseQuotientAmbient A) ∈
        (fourwiseQuotientRows A 3).map (threeWiseRemovedSpace removedBlock).mkQ
      exact ⟨x, x.2, rfl⟩

/-- Read a physical fourth-row vector all the way down to its final Section 5
form-(18) coefficients. -/
noncomputable def physicalFourthCoefficientReadout
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    Assembly.generatedFactorRowSpace A 3 →ₗ[F2]
      completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
  (completeFourthRowCoefficientEquiv (htriple := htriple)
      (hdisjoint := hdisjoint) hnormal hsup).toLinearMap.comp
    ((fourthH3RowProjection (A := A) (removedBlock := removedBlock)).comp
      (fourthH4RowProjection (A := A)))

/-- The final physical fourth-row coordinate index. -/
abbrev CompleteFourthNormalForm.PhysicalFourthIndex :=
  fourth.FourthH3Index ⊕
    Fin (Module.finrank F2 (Assembly.generatedFactorFourwiseIntersection A))

/-- Physical M4 representatives of the normalized post-H3 basis. -/
noncomputable def CompleteFourthNormalForm.fourthH4Lift
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    fourth.FourthH3Index → Assembly.generatedFactorRowSpace A 3 :=
  submoduleQuotientFamilyLift
    (Assembly.generatedFactorRowSpace A 3)
    (Assembly.generatedFactorFourwiseIntersection A)
    (fun index ↦ (fourth.fourthH3Basis hnormal hpresent homitted hsup index :
      FourwiseQuotientAmbient A))
    (fun index ↦ (fourth.fourthH3Basis hnormal hpresent homitted hsup index).2)

/-- Each physical M4 representative maps to its normalized post-H3 basis
vector. -/
theorem CompleteFourthNormalForm.fourthH4Lift_mkQ
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (index : fourth.FourthH3Index) :
    ((Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
        (Assembly.generatedFactorRowSpace A 3).subtype)
        (fourth.fourthH4Lift hnormal hpresent homitted hsup index) =
      fourth.fourthH3Basis hnormal hpresent homitted hsup index := by
  exact submoduleQuotientFamilyLift_mkQ
    (Assembly.generatedFactorRowSpace A 3)
    (Assembly.generatedFactorFourwiseIntersection A)
    (fun j ↦ (fourth.fourthH3Basis hnormal hpresent homitted hsup j :
      FourwiseQuotientAmbient A))
    (fun j ↦ (fourth.fourthH3Basis hnormal hpresent homitted hsup j).2) index

/-- The common fourwise-intersection basis, regarded inside physical M4. -/
def fourthCommonRows (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Fin (Module.finrank F2 (Assembly.generatedFactorFourwiseIntersection A)) →
      Assembly.generatedFactorRowSpace A 3 :=
  fun index ↦ ⟨commonFourwiseRow A index,
    (Module.finBasisOfFinrankEq F2
      (Assembly.generatedFactorFourwiseIntersection A) rfl index).2.2⟩

/-- The displayed common rows form a basis family of the H4 quotient kernel
inside physical M4. -/
theorem fourthCommonRows_linearIndependent_and_span
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    LinearIndependent F2 (fourthCommonRows A) ∧
      Submodule.span F2 (Set.range (fourthCommonRows A)) =
        (Assembly.generatedFactorFourwiseIntersection A).comap
          (Assembly.generatedFactorRowSpace A 3).subtype := by
  let common := Assembly.generatedFactorFourwiseIntersection A
  let row := Assembly.generatedFactorRowSpace A 3
  let commonBasis := Module.finBasisOfFinrankEq F2 common rfl
  let rows := fourthCommonRows A
  have hcommonLe : common ≤ row := fun _ hx ↦ hx.2
  have hrowsIndependent : LinearIndependent F2 rows := by
    apply LinearIndependent.of_comp row.subtype
    simpa [rows, fourthCommonRows, commonFourwiseRow, row, commonBasis,
      Function.comp_def] using
        commonBasis.linearIndependent.map' common.subtype (Submodule.ker_subtype _)
  refine ⟨hrowsIndependent, ?_⟩
  apply Submodule.map_injective_of_injective row.subtype_injective
  rw [Submodule.map_span, Submodule.map_comap_subtype]
  have himage : row.subtype '' Set.range rows =
      Set.range (commonFourwiseRow A) := by
    ext x
    constructor
    · rintro ⟨_, ⟨index, rfl⟩, rfl⟩
      exact ⟨index, rfl⟩
    · rintro ⟨index, rfl⟩
      exact ⟨rows index, ⟨index, rfl⟩, rfl⟩
  rw [himage]
  change Submodule.span F2
      (Set.range fun index ↦ ((commonBasis index : common) : GeneratedAmbient A)) =
    row ⊓ common
  rw [span_submodule_basis_coe common commonBasis, inf_eq_right.mpr hcommonLe]

/-- The Section 5.5 normalized basis of the physical generated fourth
rowspace. -/
noncomputable def CompleteFourthNormalForm.physicalFourthBasis
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    Module.Basis fourth.PhysicalFourthIndex F2
      (Assembly.generatedFactorRowSpace A 3) := by
  let quotient := fourth.fourthH3Basis hnormal hpresent homitted hsup
  let lift := fourth.fourthH4Lift hnormal hpresent homitted hsup
  let commonRows := fourthCommonRows A
  have hliftIndependent : LinearIndependent F2
      (((Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
        (Assembly.generatedFactorRowSpace A 3).subtype) ∘ lift) := by
    have hmap :
        ((Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
            (Assembly.generatedFactorRowSpace A 3).subtype) ∘ lift =
          fun index ↦ (quotient index : FourwiseQuotientAmbient A) := by
      funext index
      exact fourth.fourthH4Lift_mkQ hnormal hpresent homitted hsup index
    rw [hmap]
    exact quotient.linearIndependent.map' (fourwiseQuotientRows A 3).subtype
      (Submodule.ker_subtype _)
  have hliftSpan :
      (Submodule.span F2 (Set.range lift)).map
          ((Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
            (Assembly.generatedFactorRowSpace A 3).subtype) =
        (Assembly.generatedFactorRowSpace A 3).map
          (Assembly.generatedFactorFourwiseIntersection A).mkQ := by
    exact submoduleQuotientFamilyLift_image_span
      (Assembly.generatedFactorRowSpace A 3)
      (Assembly.generatedFactorFourwiseIntersection A)
      (fun index ↦ (quotient index : FourwiseQuotientAmbient A))
      (fun index ↦ (quotient index).2)
      (span_submodule_basis_coe (fourwiseQuotientRows A 3) quotient)
  have hcommon := fourthCommonRows_linearIndependent_and_span A
  exact PullbackBasis.submoduleQuotientPullbackCompletionBasis
    (Assembly.generatedFactorRowSpace A 3)
    (Assembly.generatedFactorFourwiseIntersection A)
    lift commonRows hliftIndependent hliftSpan hcommon.1 hcommon.2

/-- The physical M4 basis retains the complete H3-pullback basis under the H4
quotient. -/
theorem CompleteFourthNormalForm.physicalFourthBasis_quotient
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (index : fourth.FourthH3Index) :
    (Assembly.generatedFactorFourwiseIntersection A).mkQ
        (fourth.physicalFourthBasis hnormal hpresent homitted hsup (Sum.inl index) :
          GeneratedAmbient A) =
      fourth.fourthH3Basis hnormal hpresent homitted hsup index := by
  change ((Assembly.generatedFactorFourwiseIntersection A).mkQ.comp
      (Assembly.generatedFactorRowSpace A 3).subtype)
      (fourth.physicalFourthBasis hnormal hpresent homitted hsup (Sum.inl index)) = _
  rw [show fourth.physicalFourthBasis hnormal hpresent homitted hsup (Sum.inl index) =
      fourth.fourthH4Lift hnormal hpresent homitted hsup index by
    simp [CompleteFourthNormalForm.physicalFourthBasis,
      PullbackBasis.submoduleQuotientPullbackCompletionBasis,
      PullbackBasis.pullbackCompletionBasis]]
  exact fourth.fourthH4Lift_mkQ hnormal hpresent homitted hsup index

/-- The last branch of the physical M4 basis is exactly the paper's common
`g` block. -/
theorem CompleteFourthNormalForm.physicalFourthBasis_common
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (index : Fin (Module.finrank F2
      (Assembly.generatedFactorFourwiseIntersection A))) :
    (fourth.physicalFourthBasis hnormal hpresent homitted hsup (Sum.inr index) :
      GeneratedAmbient A) = commonFourwiseRow A index := by
  simp [CompleteFourthNormalForm.physicalFourthBasis,
    PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    PullbackBasis.pullbackCompletionBasis, fourthCommonRows]

/-- The physical basis-(20) coefficient branch reads out as exactly the final
Section 5.5 coefficient basis, including the cleared A11 rows. -/
theorem CompleteFourthNormalForm.physicalFourthBasis_coefficients
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (index : fourth.FinalSection5Index) :
    physicalFourthCoefficientReadout hnormal hsup
        (fourth.physicalFourthBasis hnormal hpresent homitted hsup
          (Sum.inl (Sum.inl index))) =
      fourth.finalSection5Basis index := by
  let physical := fourth.physicalFourthBasis hnormal hpresent homitted hsup
    (Sum.inl (Sum.inl index))
  let afterH4 := fourth.fourthH3Basis hnormal hpresent homitted hsup (Sum.inl index)
  let afterH3 := fourth.fourthQuotientBasis hnormal hsup index
  have hH4 : fourthH4RowProjection (A := A) physical = afterH4 := by
    apply Subtype.ext
    exact fourth.physicalFourthBasis_quotient
      hnormal hpresent homitted hsup (Sum.inl index)
  have hH3 : fourthH3RowProjection (A := A) (removedBlock := removedBlock) afterH4 =
      afterH3 := by
    apply Subtype.ext
    exact fourth.fourthH3Basis_quotient hnormal hpresent homitted hsup index
  change completeFourthRowCoefficientEquiv (htriple := htriple)
      (hdisjoint := hdisjoint) hnormal hsup
      (fourthH3RowProjection (A := A) (removedBlock := removedBlock)
        (fourthH4RowProjection (A := A) physical)) = _
  rw [hH4, hH3]
  exact fourth.fourthQuotientBasis_coefficients hnormal hsup index

/-- The physical basis-(20) realizes the final Step 3 split: rows added to A12
carry the chosen residual-image coordinates, while the retained A11 rows have
zero residual coordinate. -/
theorem CompleteFourthNormalForm.physicalFourthBasis_finalSection5Readout
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    (∀ index : Fin (Module.finrank F2 (LinearMap.range fourth.a11GraphMap)),
      completeUProjection A removedBlock complement
          (physicalFourthCoefficientReadout (htriple := htriple)
            (hdisjoint := hdisjoint) hnormal hsup
            (fourth.physicalFourthBasis hnormal hpresent homitted hsup
              (Sum.inl (Sum.inl (Sum.inl (Sum.inr index)))))) =
        completeA11ResidualSection (A := A) (removedBlock := removedBlock)
          (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)
          (fourth.a11ImageBasis index)) ∧
      ∀ index : Fin (Module.finrank F2 (LinearMap.ker fourth.a11GraphMap)),
        completeUProjection A removedBlock complement
            (physicalFourthCoefficientReadout (htriple := htriple)
              (hdisjoint := hdisjoint) hnormal hsup
              (fourth.physicalFourthBasis hnormal hpresent homitted hsup
                (Sum.inl (Sum.inl (Sum.inr index))))) = 0 := by
  constructor
  · intro index
    calc
      completeUProjection A removedBlock complement
          (physicalFourthCoefficientReadout (htriple := htriple)
            (hdisjoint := hdisjoint) hnormal hsup
            (fourth.physicalFourthBasis hnormal hpresent homitted hsup
              (Sum.inl (Sum.inl (Sum.inl (Sum.inr index)))))) =
        completeUProjection A removedBlock complement
          (fourth.finalSection5Basis (Sum.inl (Sum.inr index))) :=
        congrArg (fun x : completeForm18Coefficients
            A removedBlock htriple complement hdisjoint =>
          completeUProjection A removedBlock complement
            (x : CompleteForm18Index A removedBlock complement →₀ F2))
          (fourth.physicalFourthBasis_coefficients hnormal hpresent homitted hsup
            (Sum.inl (Sum.inr index)))
      _ = completeUProjection A removedBlock complement
          (fourth.a11ClearedCoefficient (Sum.inl index)) :=
        congrArg (fun x : completeForm18Coefficients
            A removedBlock htriple complement hdisjoint =>
          completeUProjection A removedBlock complement
            (x : CompleteForm18Index A removedBlock complement →₀ F2))
          (fourth.finalSection5Basis_a12Extension index)
      _ = _ := fourth.uProjection_a11ClearedCoefficient_image index
  · intro index
    calc
      completeUProjection A removedBlock complement
          (physicalFourthCoefficientReadout (htriple := htriple)
            (hdisjoint := hdisjoint) hnormal hsup
            (fourth.physicalFourthBasis hnormal hpresent homitted hsup
              (Sum.inl (Sum.inl (Sum.inr index))))) =
        completeUProjection A removedBlock complement
          (fourth.finalSection5Basis (Sum.inr index)) :=
        congrArg (fun x : completeForm18Coefficients
            A removedBlock htriple complement hdisjoint =>
          completeUProjection A removedBlock complement
            (x : CompleteForm18Index A removedBlock complement →₀ F2))
          (fourth.physicalFourthBasis_coefficients hnormal hpresent homitted hsup
            (Sum.inr index))
      _ = completeUProjection A removedBlock complement
          (fourth.a11ClearedCoefficient (Sum.inr index)) :=
        congrArg (fun x : completeForm18Coefficients
            A removedBlock htriple complement hdisjoint =>
          completeUProjection A removedBlock complement
            (x : CompleteForm18Index A removedBlock complement →₀ F2))
          (fourth.finalSection5Basis_a11 index)
      _ = 0 := fourth.uProjection_a11ClearedCoefficient_kernel index

end

end Grassmann.Pseudorandom.NormalForm.Generated
