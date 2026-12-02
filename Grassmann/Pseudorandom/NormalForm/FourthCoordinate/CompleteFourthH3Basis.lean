import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteFourthQuotientBasis

/-!
# Pulling the normalized fourth-row basis across H3

The normalized basis of the fourth complete quotient row is lifted back to the
fourwise quotient rowspace and completed by exactly the three H3 blocks present
in the fourth row.  This is the first physical pullback in Section 5.5.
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

/-- The normalized fourth-row coordinates after pulling back across H3. -/
abbrev CompleteFourthNormalForm.FourthH3Index :=
  fourth.FinalSection5Index ⊕ ThreeWisePresentIndex removedBlock 3

/-- Chosen fourth-row representatives of the normalized quotient basis. -/
noncomputable def CompleteFourthNormalForm.fourthQuotientLift
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    fourth.FinalSection5Index → fourwiseQuotientRows A 3 :=
  submoduleQuotientFamilyLift
    (fourwiseQuotientRows A 3) (threeWiseRemovedSpace removedBlock)
    (fun index ↦ (fourth.fourthQuotientBasis hnormal hsup index :
      CompleteThreeWiseQuotientAmbient A removedBlock))
    (fun index ↦ (fourth.fourthQuotientBasis hnormal hsup index).2)

/-- Each chosen fourth-row representative maps to its normalized quotient
basis vector. -/
theorem CompleteFourthNormalForm.fourthQuotientLift_mkQ
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (index : fourth.FinalSection5Index) :
    ((threeWiseRemovedSpace removedBlock).mkQ.comp
        (fourwiseQuotientRows A 3).subtype)
        (fourth.fourthQuotientLift hnormal hsup index) =
      fourth.fourthQuotientBasis hnormal hsup index := by
  exact submoduleQuotientFamilyLift_mkQ
    (fourwiseQuotientRows A 3) (threeWiseRemovedSpace removedBlock)
    (fun j ↦ (fourth.fourthQuotientBasis hnormal hsup j :
      CompleteThreeWiseQuotientAmbient A removedBlock))
    (fun j ↦ (fourth.fourthQuotientBasis hnormal hsup j).2) index

/-- The three complete H3 blocks carried by the fourth row, as fourth-row
vectors. -/
def fourthPresentH3Rows
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present) :
    ThreeWisePresentIndex removedBlock 3 → fourwiseQuotientRows A 3 :=
  fun index ↦ ⟨threeWiseRemovedRow removedBlock index.1,
    hpresent index.1.1 3 index.2.symm
      (threeWiseRemovedBlockBasis removedBlock index.1.1 index.1.2).2⟩

/-- The three semantic H3 blocks present in M4 form a basis family of the
part of the removed H3 space lying in the fourth row. -/
theorem fourthPresentH3Rows_linearIndependent_and_span
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing)) :
    LinearIndependent F2 (fourthPresentH3Rows (A := A) hpresent) ∧
      Submodule.span F2 (Set.range (fourthPresentH3Rows (A := A) hpresent)) =
        (threeWiseRemovedSpace removedBlock).comap
          (fourwiseQuotientRows A 3).subtype := by
  let row := fourwiseQuotientRows A 3
  let presentRows := fourthPresentH3Rows (A := A) hpresent
  have hblocks := threeWiseRemovedBlocks_iSupIndep
    (fourwiseQuotientRows A) removedBlock hpresent homitted
  have hfull := threeWiseRemovedRows_linearIndependent removedBlock hblocks
  have hpresentIndependent : LinearIndependent F2 presentRows := by
    apply LinearIndependent.of_comp row.subtype
    simpa [presentRows, fourthPresentH3Rows, row, Function.comp_def] using
      hfull.comp Subtype.val Subtype.val_injective
  refine ⟨hpresentIndependent, ?_⟩
  apply Submodule.map_injective_of_injective row.subtype_injective
  rw [Submodule.map_span, Submodule.map_comap_subtype]
  have himage : row.subtype '' Set.range presentRows =
      threeWiseRemovedRow removedBlock '' {index | (3 : Fin 4) ≠ index.1} := by
    ext x
    constructor
    · rintro ⟨_, ⟨index, rfl⟩, rfl⟩
      exact ⟨index.1, index.2, rfl⟩
    · rintro ⟨index, hindex, rfl⟩
      exact ⟨presentRows ⟨index, hindex⟩, ⟨⟨index, hindex⟩, rfl⟩, rfl⟩
  rw [himage, span_threeWisePresentRows_eq removedBlock 3,
    inf_comm, threeWiseRemovedSpace_inf_rowSpace
      (fourwiseQuotientRows A) removedBlock hpresent homitted 3]

/-- The normalized basis of the actual fourth row after pulling back across
the complete H3 quotient. -/
noncomputable def CompleteFourthNormalForm.fourthH3Basis
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    Module.Basis fourth.FourthH3Index F2 (fourwiseQuotientRows A 3) := by
  let quotient := fourth.fourthQuotientBasis hnormal hsup
  let lift := fourth.fourthQuotientLift hnormal hsup
  let presentRows := fourthPresentH3Rows (A := A) hpresent
  have hliftIndependent : LinearIndependent F2
      (((threeWiseRemovedSpace removedBlock).mkQ.comp
        (fourwiseQuotientRows A 3).subtype) ∘ lift) := by
    have hmap :
        ((threeWiseRemovedSpace removedBlock).mkQ.comp
            (fourwiseQuotientRows A 3).subtype) ∘ lift =
          fun index ↦ (quotient index : CompleteThreeWiseQuotientAmbient A removedBlock) := by
      funext index
      exact fourth.fourthQuotientLift_mkQ hnormal hsup index
    rw [hmap]
    exact quotient.linearIndependent.map'
      (completeThreeWiseQuotientRows A removedBlock 3).subtype
      (Submodule.ker_subtype _)
  have hliftSpan :
      (Submodule.span F2 (Set.range lift)).map
          ((threeWiseRemovedSpace removedBlock).mkQ.comp
            (fourwiseQuotientRows A 3).subtype) =
        (fourwiseQuotientRows A 3).map
          (threeWiseRemovedSpace removedBlock).mkQ := by
    exact submoduleQuotientFamilyLift_image_span
      (fourwiseQuotientRows A 3) (threeWiseRemovedSpace removedBlock)
      (fun index ↦ (quotient index : CompleteThreeWiseQuotientAmbient A removedBlock))
      (fun index ↦ (quotient index).2)
      (span_submodule_basis_coe
        (completeThreeWiseQuotientRows A removedBlock 3) quotient)
  have hpresent := fourthPresentH3Rows_linearIndependent_and_span
    (A := A) hpresent homitted
  exact PullbackBasis.submoduleQuotientPullbackCompletionBasis
    (fourwiseQuotientRows A 3) (threeWiseRemovedSpace removedBlock)
    lift presentRows hliftIndependent hliftSpan hpresent.1 hpresent.2

/-- The H3-pullback basis retains the normalized quotient vectors exactly. -/
theorem CompleteFourthNormalForm.fourthH3Basis_quotient
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (index : fourth.FinalSection5Index) :
    (threeWiseRemovedSpace removedBlock).mkQ
        (fourth.fourthH3Basis hnormal hpresent homitted hsup (Sum.inl index) :
          FourwiseQuotientAmbient A) =
      fourth.fourthQuotientBasis hnormal hsup index := by
  change ((threeWiseRemovedSpace removedBlock).mkQ.comp
      (fourwiseQuotientRows A 3).subtype)
      (fourth.fourthH3Basis hnormal hpresent homitted hsup (Sum.inl index)) = _
  rw [show fourth.fourthH3Basis hnormal hpresent homitted hsup (Sum.inl index) =
      fourth.fourthQuotientLift hnormal hsup index by
    simp [CompleteFourthNormalForm.fourthH3Basis,
      PullbackBasis.submoduleQuotientPullbackCompletionBasis,
      PullbackBasis.pullbackCompletionBasis]]
  exact fourth.fourthQuotientLift_mkQ hnormal hsup index

/-- The kernel part of the H3-pullback basis is exactly the three semantic H3
blocks present in M4. -/
theorem CompleteFourthNormalForm.fourthH3Basis_presentBlock
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (index : ThreeWisePresentIndex removedBlock 3) :
    (fourth.fourthH3Basis hnormal hpresent homitted hsup (Sum.inr index) :
      FourwiseQuotientAmbient A) = threeWiseRemovedRow removedBlock index.1 := by
  simp [CompleteFourthNormalForm.fourthH3Basis,
    PullbackBasis.submoduleQuotientPullbackCompletionBasis,
    PullbackBasis.pullbackCompletionBasis, fourthPresentH3Rows]

end

end Grassmann.Pseudorandom.NormalForm.Generated
