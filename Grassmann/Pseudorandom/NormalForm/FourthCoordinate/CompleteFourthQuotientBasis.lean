import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA11Shear

/-!
# The normalized basis of the fourth complete quotient row

The form-(18) coefficient submodule is not merely bookkeeping: it is linearly
equivalent to the fourth row after the complete H3 quotient.  This file proves
that equivalence and transports the final Section 5.5 coefficient basis to an
actual basis of the fourth quotient rowspace.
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
/-- The complete form-(18) family span before identifying it with the whole
three-wise quotient ambient. -/
noncomputable def completeForm18Span :
    Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock) :=
  Submodule.span F2 (Set.range
    (completeForm18FullVariableFamily A removedBlock
      (firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple)
      complement))

/-- The canonical form-(18) basis of its span. -/
noncomputable def completeForm18SpanBasis :
    Module.Basis (CompleteForm18Index A removedBlock complement) F2
      (completeForm18Span (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement)) :=
  linearIndependentSpanBasis
    (completeForm18FullVariableFamily A removedBlock
      (firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple)
      complement)
    (FirstThree.coreTailFullVariableFamily_linearIndependent
      (FirstThree.thirdRowInPairSpan_le_pairSpan
        (completeThreeWiseQuotientRows A removedBlock 0)
        (completeThreeWiseQuotientRows A removedBlock 1)
        (completeThreeWiseQuotientRows A removedBlock 2))
      (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot
        (firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple))
      hdisjoint (Module.Basis.ofVectorSpace F2 complement))

/-- The fourth quotient row regarded inside the form-(18) family span. -/
noncomputable def completeFourthRowInForm18Span :
    Submodule F2 (completeForm18Span (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement)) :=
  (completeThreeWiseQuotientRows A removedBlock 3).comap
    (completeForm18Span (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement)).subtype

/-- Coordinate map from the fourth row inside the form-(18) span. -/
noncomputable def completeFourthCoefficientMap :
    completeFourthRowInForm18Span (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) →ₗ[F2]
      (CompleteForm18Index A removedBlock complement →₀ F2) :=
  (completeForm18SpanBasis (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement)
      (hdisjoint := hdisjoint)).repr.toLinearMap.comp
    (completeFourthRowInForm18Span (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement)).subtype

/-- The range of the restricted coordinate map is exactly the coefficient
submodule used by the complete fourth normal form. -/
theorem completeFourthCoefficientMap_range :
    LinearMap.range
        (completeFourthCoefficientMap (A := A) (removedBlock := removedBlock)
          (htriple := htriple) (complement := complement)
          (hdisjoint := hdisjoint)) =
      completeForm18Coefficients A removedBlock htriple complement hdisjoint := by
  unfold completeFourthCoefficientMap
  rw [LinearMap.range_comp, Submodule.range_subtype]
  rfl

/-- The fourth row inside the family span is equivalent to its exact
form-(18) coefficient submodule. -/
noncomputable def completeFourthCoefficientEquiv :
    completeFourthRowInForm18Span (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) ≃ₗ[F2]
      completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
  (LinearEquiv.ofInjective
      (completeFourthCoefficientMap (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement)
        (hdisjoint := hdisjoint))
      ((completeForm18SpanBasis (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement)
        (hdisjoint := hdisjoint)).repr.injective.comp
        (completeFourthRowInForm18Span (A := A) (removedBlock := removedBlock)
          (htriple := htriple) (complement := complement)).subtype_injective)).trans
    (LinearEquiv.ofEq _ _ (completeFourthCoefficientMap_range
      (A := A) (removedBlock := removedBlock) (htriple := htriple)
      (complement := complement) (hdisjoint := hdisjoint)))

/-- Under the Section 5 normality hypothesis, the complete form-(18) family
spans the entire three-wise quotient ambient. -/
theorem completeForm18Span_eq_top
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    completeForm18Span (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement) = ⊤ := by
  rw [completeForm18Span, completeForm18FullVariableFamily]
  rw [FirstThree.coreTailFullVariableFamily_span_firstThree
    (FirstThree.thirdRowInPairSpan_le_pairSpan
      (completeThreeWiseQuotientRows A removedBlock 0)
      (completeThreeWiseQuotientRows A removedBlock 1)
      (completeThreeWiseQuotientRows A removedBlock 2))
    (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot
      (firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple))
    hsup]
  exact completeThreeWiseQuotient_firstThree_sup_eq_top A hnormal removedBlock

/-- Once the family span is top, its fourth-row preimage is canonically the
actual fourth complete quotient row. -/
noncomputable def completeSpanRowEquivFourthRow
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    completeFourthRowInForm18Span (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) ≃ₗ[F2]
      completeThreeWiseQuotientRows A removedBlock 3 where
  toFun x := ⟨(x.1 : CompleteThreeWiseQuotientAmbient A removedBlock), x.2⟩
  invFun x := ⟨⟨x, by rw [completeForm18Span_eq_top hnormal hsup]; trivial⟩, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The exact equivalence between fourth-row quotient vectors and their
form-(18) coefficient vectors. -/
noncomputable def completeFourthRowCoefficientEquiv
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    completeThreeWiseQuotientRows A removedBlock 3 ≃ₗ[F2]
      completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
  (completeSpanRowEquivFourthRow hnormal hsup).symm.trans
    (completeFourthCoefficientEquiv (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement)
      (hdisjoint := hdisjoint))

variable (fourth : CompleteFourthNormalForm
  A removedBlock htriple complement hdisjoint)

/-- The normalized Section 5.5 basis of the actual fourth row after complete
H3 removal. -/
noncomputable def CompleteFourthNormalForm.fourthQuotientBasis
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    Module.Basis fourth.FinalSection5Index F2
      (completeThreeWiseQuotientRows A removedBlock 3) :=
  fourth.finalSection5Basis.map
    (completeFourthRowCoefficientEquiv hnormal hsup).symm

/-- The quotient-row basis vectors are precisely the final Section 5.5
coefficient basis transported through the exact fourth-row equivalence. -/
theorem CompleteFourthNormalForm.coe_fourthQuotientBasis
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2) :
    (fourth.fourthQuotientBasis hnormal hsup : fourth.FinalSection5Index →
      completeThreeWiseQuotientRows A removedBlock 3) =
        fun index => (completeFourthRowCoefficientEquiv hnormal hsup).symm
          (fourth.finalSection5Basis index) := by
  funext index
  rw [CompleteFourthNormalForm.fourthQuotientBasis, Module.Basis.map_apply]

/-- Reading a transported quotient-row basis vector back in form-(18)
coordinates gives exactly the final Section 5.5 coefficient basis vector. -/
theorem CompleteFourthNormalForm.fourthQuotientBasis_coefficients
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (hsup : completeForm18Core A removedBlock ⊔ complement =
      completeThreeWiseQuotientRows A removedBlock 2)
    (index : fourth.FinalSection5Index) :
    completeFourthRowCoefficientEquiv hnormal hsup
        (fourth.fourthQuotientBasis hnormal hsup index) =
      fourth.finalSection5Basis index := by
  rw [CompleteFourthNormalForm.fourthQuotientBasis, Module.Basis.map_apply]
  exact (completeFourthRowCoefficientEquiv hnormal hsup).apply_symm_apply _

end


end Grassmann.Pseudorandom.NormalForm.Generated
