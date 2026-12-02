import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteFourthQuotientBasis

/-!
# The complete basis (26) construction

This file joins the complete Section 5.1 three-wise removal, the form-(18)
ambient pullback, and the fourth-row Appendix A.2/A.3 basis using the same
geometric choices.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The complete paper construction underlying basis (26).  Every proof field
records a geometric property of the displayed basis; no theorem hypothesis is
stored as construction input. -/
structure CompleteBasis26 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) where
  removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)
  omittedDisjoint : ∀ missing,
    Disjoint (removedBlock missing) (fourwiseQuotientRows A missing)
  presentInRow : ∀ missing present, missing ≠ present →
    removedBlock missing ≤ fourwiseQuotientRows A present
  tripleIntersectionVanishes : ∀ missing,
    complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥
  removedCount : ∀ present,
    Module.finrank F2 (threeWiseRemovedSpaceInRow removedBlock present) =
      ∑ missing : { missing : Fin 4 // missing ≠ present },
        threeWiseRemovedCount removedBlock missing
  complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)
  complement_le : complement ≤ completeThreeWiseQuotientRows A removedBlock 2
  complement_disjoint : Disjoint
    (completeThreeWiseQuotientRows A removedBlock 0 ⊔
      completeThreeWiseQuotientRows A removedBlock 1)
    complement
  core_sup_complement : completeForm18Core A removedBlock ⊔ complement =
    completeThreeWiseQuotientRows A removedBlock 2
  ambientBasis : Module.Basis (CompleteBasis26Index A removedBlock complement) F2
    (GeneratedAmbient A)
  form18Quotient : ∀ index,
    (threeWiseRemovedSpace removedBlock).mkQ
        ((Assembly.generatedFactorFourwiseIntersection A).mkQ
          (ambientBasis (Sum.inl (Sum.inl index)))) =
      completeForm18FullVariableFamily A removedBlock
        (firstThree_completeThreeWiseQuotient_eq_bot A removedBlock
          tripleIntersectionVanishes)
        complement index
  removedQuotient : ∀ index,
    (Assembly.generatedFactorFourwiseIntersection A).mkQ
        (ambientBasis (Sum.inl (Sum.inr index))) =
      threeWiseRemovedRow removedBlock index
  removedSupport : ∀ index present,
    (Assembly.generatedFactorFourwiseIntersection A).mkQ
          (ambientBasis (Sum.inl (Sum.inr index))) ∈
        fourwiseQuotientRows A present ↔
      present ≠ index.1
  form18RowLaws : completeForm18BasisRowLaws A removedBlock complement
    (fun index ↦ ambientBasis (Sum.inl (Sum.inl index)))
  commonRows : ∀ index,
    ambientBasis (Sum.inr index) = commonFourwiseRow A index
  fourth : CompleteFourthNormalForm A removedBlock tripleIntersectionVanishes
    complement complement_disjoint

/-- TR18-006 Section 5, basis (26): the four three-wise-only blocks, the
form-(18) ambient basis, and the complete fourth-row normal form can be chosen
simultaneously. -/
theorem exists_completeBasis26 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing) :
    Nonempty (CompleteBasis26 A) := by
  classical
  obtain ⟨removedBlock, homitted, hpresent, htriple, hcount⟩ :=
    exists_completeThreeWiseReduction A
  obtain ⟨complement, hle, hdisjoint, hsup, ambientBasis,
      hform18, hremoved, hsupport, hrowLaws, hcommon⟩ :=
    exists_completeForm18PullbackBasis A hnormal removedBlock hpresent homitted htriple
  obtain ⟨fourth⟩ :=
    exists_completeFourthNormalForm A removedBlock htriple complement hdisjoint
  exact ⟨{
    removedBlock := removedBlock
    omittedDisjoint := homitted
    presentInRow := hpresent
    tripleIntersectionVanishes := htriple
    removedCount := hcount
    complement := complement
    complement_le := hle
    complement_disjoint := hdisjoint
    core_sup_complement := hsup
    ambientBasis := ambientBasis
    form18Quotient := hform18
    removedQuotient := hremoved
    removedSupport := hsupport
    form18RowLaws := hrowLaws
    commonRows := hcommon
    fourth := fourth }⟩

end Grassmann.Pseudorandom.NormalForm.Generated
