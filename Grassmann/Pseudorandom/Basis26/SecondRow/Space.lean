import Grassmann.Pseudorandom.Basis26.SecondRowSupport.Basic

/-!
# The second rowspace in the form-(18) basis

This file proves that the form-(18) variables `g, r, v, q, w, z` of the second row, together with
the two intersection blocks, span exactly the second rowspace (the rowspace of
`FullRowRankMap.fourRowSpaceFactorMap A 1`); see `Basis26.secondRowSpace_eq_span_secondRowBlock`.
This equality, rather than only the inclusion of the second rowspace in that span, is what the
`K2` part of basis (26) uses.
-/

namespace Grassmann.Pseudorandom
open Grassmann.Pseudorandom.Fourier.NormalForm



noncomputable section

universe u v

variable {K : Type u} {E : Type v}
variable [DivisionRing K] [AddCommGroup E] [Module K E]

/-- For `C ≤ A ⊔ B` with `A ⊓ B ⊓ C = ⊥`, the form-(18) variables selected by the second-row
predicate `coreTailFullVariableIsSecondRow` all lie in `B`. -/
theorem NormalForm.FirstThree.coreTailFullVariableFamily_isSecondRow_span_le
    {A B C U : Submodule K E} {alpha : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Module.Basis alpha K U) :
    Submodule.span K
        (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a ''
          {s | NormalForm.FirstThree.coreTailFullVariableIsSecondRow s}) ≤ B := by
  rw [Submodule.span_le]
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  have hAcore : Acore ≤ Bcore ⊔ C :=
    NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
  have hBcore : Bcore ≤ Acore ⊔ C :=
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
  have hCcore : C ≤ Acore ⊔ Bcore :=
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC
  have hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC
  rintro x ⟨s, hs, rfl⟩
  rcases s with aIndex | tailVariable
  · exact False.elim hs
  · rcases tailVariable with core | tail
    · rcases core with shared | sides
      · have hvalue :=
          ThreeRowNormalForm.secondRowBasis_shared_eq_correctedVariable
            hAcore hBcore hCcore hABCcore shared
        change
          ThreeRowNormalForm.correctedVariableFamily
              hAcore hBcore hCcore hABCcore (Sum.inl shared) ∈ B
        rw [← hvalue]
        exact NormalForm.FirstThree.secondInteractiveCore_le A B C
          (Submodule.coe_mem _)
      · rcases sides with left | right
        · exact False.elim hs
        · rcases right with mixed | pureRight
          · have hvalue :=
              ThreeRowNormalForm.secondRowBasis_mixed_eq_correctedVariable_zMixed
                hAcore hBcore hCcore hABCcore mixed
            change
              ThreeRowNormalForm.correctedVariableFamily
                  hAcore hBcore hCcore hABCcore
                  (Sum.inr (Sum.inr (Sum.inl mixed))) ∈ B
            rw [← hvalue]
            exact NormalForm.FirstThree.secondInteractiveCore_le A B C
              (Submodule.coe_mem _)
          · have hvalue :=
              ThreeRowNormalForm.secondRowBasis_pureRight_eq_correctedVariable_sub_zPure
                hAcore hBcore hCcore hABCcore pureRight
            have hsecond :
                ((ThreeRowNormalForm.secondRowBasis
                    (A := Acore) (B := Bcore) (C := C) hBcore
                    (Sum.inr (Sum.inr pureRight)) : Bcore) : E) ∈ B :=
              NormalForm.FirstThree.secondInteractiveCore_le A B C
                (Submodule.coe_mem _)
            have hcorrection :
                ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
                    hAcore hBcore hCcore hABCcore pureRight : ↥(Acore ⊓ Bcore)) : E) ∈ B :=
              NormalForm.FirstThree.secondInteractiveCore_le A B C
                (ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
                  hAcore hBcore hCcore hABCcore pureRight).property.2
            have hrearrange :
                NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a
                    (Sum.inr (Sum.inl
                      (Sum.inr (Sum.inr (Sum.inr pureRight))))) =
                  ((ThreeRowNormalForm.secondRowBasis
                      (A := Acore) (B := Bcore) (C := C) hBcore
                      (Sum.inr (Sum.inr pureRight)) : Bcore) : E) +
                    ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
                      hAcore hBcore hCcore hABCcore pureRight : ↥(Acore ⊓ Bcore)) : E) := by
              change
                ThreeRowNormalForm.correctedVariableFamily
                    hAcore hBcore hCcore hABCcore
                    (Sum.inr (Sum.inr (Sum.inr pureRight))) = _
              rw [hvalue]
              abel
            rw [hrearrange]
            exact B.add_mem hsecond hcorrection
    · rcases tail with firstTail | secondTail
      · exact False.elim hs
      · exact (NormalForm.FirstThree.secondTailComplement_spec A B C).1
          (Submodule.coe_mem
            (Module.Basis.ofVectorSpace K
              (NormalForm.FirstThree.secondTailComplement A B C) secondTail))

open Boolean

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  (hnormal : ∀ s : Fin 4,
    (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  (hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
  (hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)

/-- The second-row form-(18) variables span exactly the second triple-quotient
rowspace. -/
theorem Basis26.span_secondRowForm18_eq_tripleQuotient :
    Submodule.span F2
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          (Set.ofPred Basis26.isSecondRowVariable :
            Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U))) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 := by
  apply le_antisymm
  · exact NormalForm.FirstThree.coreTailFullVariableFamily_isSecondRow_span_le
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
      (Module.Basis.ofVectorSpace F2 U)
  · exact Basis26.tripleQuotient_le_span_secondRowForm18 A (U := U)

/-- The preimage of the second triple-quotient rowspace under the two quotient maps is contained
in the second rowspace. -/
theorem Basis26.tripleQuotientComap_le_secondRowSpace :
    Submodule.comap (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ
        (Submodule.comap (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)) ≤
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
  have hP_le :
      NormalForm.Assembly.generatedFactorFirstThreeIntersection A ≤
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 := by
    rw [NormalForm.Assembly.generatedFactorFirstThreeIntersection]
    exact inf_le_left.trans inf_le_right
  have hN_le :
      NormalForm.Assembly.generatedFactorFourwiseIntersection A ≤
        NormalForm.Assembly.generatedFactorRowSpace A 1 := by
    rw [NormalForm.Assembly.generatedFactorFourwiseIntersection]
    exact (inf_le_left.trans inf_le_left).trans inf_le_right
  rw [show NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 =
        (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1).map
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ from rfl,
    Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hP_le,
    show NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1 =
        (NormalForm.Assembly.generatedFactorRowSpace A 1).map
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ from rfl,
    Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hN_le]
  exact le_rfl

/-- The second-row block of the form-(18) ambient basis (the second-row variables and both
intersection blocks) spans a subspace of the second rowspace. -/
theorem Basis26.span_secondRowBlock_le_secondRowSpace :
    Submodule.span F2
        (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim
              (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
              (fun _ => True) :
            Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) ≤
      (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace := by
  rw [Basis26.span_secondRowBlock_eq_fourwiseComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowInner_lift A hnormal hPairDis hUsup
      (Set.ofPred <| Sum.elim Basis26.isSecondRowVariable (fun _ => True) :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))),
    Basis26.span_secondRowInner_eq_firstThreeComap A hnormal hPairDis hUsup,
    Basis26.map_firstRowForm18_lift A (U := U)
      (Set.ofPred Basis26.isSecondRowVariable :
        Set (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)),
    Basis26.span_secondRowForm18_eq_tripleQuotient A (U := U)]
  exact Basis26.tripleQuotientComap_le_secondRowSpace A

/-- The second rowspace is the span of the second-row block of the form-(18) ambient basis: the
second-row form-(18) variables together with both intersection blocks. -/
theorem Basis26.secondRowSpace_eq_span_secondRowBlock :
    (FullRowRankMap.fourRowSpaceFactorMap A 1).rowSpace =
      Submodule.span F2
        (NormalForm.ambientBasis A hnormal hPairDis hUsup ''
          (Set.ofPred <| Sum.elim
              (Sum.elim Basis26.isSecondRowVariable (fun _ => True))
              (fun _ => True) :
            Set ((NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
                Fin (Module.finrank F2
                  (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
              Fin (Module.finrank F2
                (NormalForm.Assembly.generatedFactorFourwiseIntersection A))))) := by
  apply le_antisymm
  · exact Basis26.secondRowSpace_le_span_secondRowBlock A hnormal hPairDis hUsup
  · exact Basis26.span_secondRowBlock_le_secondRowSpace A hnormal hPairDis hUsup

end

end Grassmann.Pseudorandom
