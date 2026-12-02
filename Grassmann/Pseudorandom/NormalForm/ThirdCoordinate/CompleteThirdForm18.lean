import Grassmann.Pseudorandom.NormalForm.CoordinateBases.CompleteBasis26

/-!
# The complete form-(18) third-row family

The physical M3 source is not the set of all ambient coordinates on which M3
is supported: every mixed row is the diagonal sum of its separate `p` and `q`
coordinates.  This file constructs that genuine diagonal family in the
simultaneous basis (26) and proves its exact H3-quotient image.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}

/-- The form-(18) core lies in the first-two-row span. -/
theorem completeForm18Core_le_pairSpan
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :
    completeForm18Core A removedBlock ≤
      completeThreeWiseQuotientRows A removedBlock 0 ⊔
        completeThreeWiseQuotientRows A removedBlock 1 :=
  FirstThree.thirdRowInPairSpan_le_pairSpan
    (completeThreeWiseQuotientRows A removedBlock 0)
    (completeThreeWiseQuotientRows A removedBlock 1)
    (completeThreeWiseQuotientRows A removedBlock 2)

/-- Complete three-wise removal makes the first-two intersection disjoint from
the form-(18) core. -/
theorem CompleteBasis26.pair_inf_form18Core_eq_bot
    (construction : CompleteBasis26 A) :
    (completeThreeWiseQuotientRows A construction.removedBlock 0 ⊓
        completeThreeWiseQuotientRows A construction.removedBlock 1) ⊓
      completeForm18Core A construction.removedBlock = ⊥ :=
  FirstThree.pair_thirdRowInPairSpan_inf_eq_bot
    (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
      construction.tripleIntersectionVanishes)

/-- The semantic source index of the form-(18) part of M3. -/
abbrev CompleteBasis26.ThirdForm18Index (construction : CompleteBasis26 A) :=
  FirstThree.CoreTailThirdRowForm18Index
    (completeThreeWiseQuotientRows A construction.removedBlock 0)
    (completeThreeWiseQuotientRows A construction.removedBlock 1)
    (completeForm18Core A construction.removedBlock)
    (Module.Basis.ofVectorSpaceIndex F2 construction.complement)

/-- The shared index of the two form-(18) coordinates forming an M3 mixed row. -/
abbrev CompleteBasis26.ThirdMixedIndex (construction : CompleteBasis26 A) :=
  Module.Basis.ofVectorSpaceIndex F2
    (productFstRange
      (ThreeRowNormalForm.mixedComplement
        (FirstThree.firstInteractiveCore
          (completeThreeWiseQuotientRows A construction.removedBlock 0)
          (completeThreeWiseQuotientRows A construction.removedBlock 1)
          (completeForm18Core A construction.removedBlock))
        (FirstThree.secondInteractiveCore
          (completeThreeWiseQuotientRows A construction.removedBlock 0)
          (completeThreeWiseQuotientRows A construction.removedBlock 1)
          (completeForm18Core A construction.removedBlock))
        (completeForm18Core A construction.removedBlock)))

/-- The `p` coordinate of a mixed M3 row in the complete form-(18) index. -/
def CompleteBasis26.thirdMixedLeftCoordinate (construction : CompleteBasis26 A)
    (mixed : construction.ThirdMixedIndex) :
    CompleteForm18Index A construction.removedBlock construction.complement :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mixed))))

/-- The `q` coordinate of a mixed M3 row in the complete form-(18) index. -/
def CompleteBasis26.thirdMixedRightCoordinate (construction : CompleteBasis26 A)
    (mixed : construction.ThirdMixedIndex) :
    CompleteForm18Index A construction.removedBlock construction.complement :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mixed))))

/-- The pure-left index family occurring in M3. -/
abbrev CompleteBasis26.ThirdPureLeftIndex (construction : CompleteBasis26 A) :=
  Module.Basis.ofVectorSpaceIndex F2
    (productPureLeftCoord
      (quotientByInfThirdPairCoordinates
        (FirstThree.firstInteractiveCore
          (completeThreeWiseQuotientRows A construction.removedBlock 0)
          (completeThreeWiseQuotientRows A construction.removedBlock 1)
          (completeForm18Core A construction.removedBlock))
        (FirstThree.secondInteractiveCore
          (completeThreeWiseQuotientRows A construction.removedBlock 0)
          (completeThreeWiseQuotientRows A construction.removedBlock 1)
          (completeForm18Core A construction.removedBlock))
        (completeForm18Core A construction.removedBlock)))

/-- The pure-right index family occurring in M3. -/
abbrev CompleteBasis26.ThirdPureRightIndex (construction : CompleteBasis26 A) :=
  Module.Basis.ofVectorSpaceIndex F2
    (productPureRightCoord
      (quotientByInfThirdPairCoordinates
        (FirstThree.firstInteractiveCore
          (completeThreeWiseQuotientRows A construction.removedBlock 0)
          (completeThreeWiseQuotientRows A construction.removedBlock 1)
          (completeForm18Core A construction.removedBlock))
        (FirstThree.secondInteractiveCore
          (completeThreeWiseQuotientRows A construction.removedBlock 0)
          (completeThreeWiseQuotientRows A construction.removedBlock 1)
          (completeForm18Core A construction.removedBlock))
        (completeForm18Core A construction.removedBlock)))

/-- The `u` coordinate of a pure-left M3 row. -/
def CompleteBasis26.thirdPureLeftCoordinate (construction : CompleteBasis26 A)
    (index : construction.ThirdPureLeftIndex) :
    CompleteForm18Index A construction.removedBlock construction.complement :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr index))))

/-- The `w` coordinate of a pure-right M3 row. -/
def CompleteBasis26.thirdPureRightCoordinate (construction : CompleteBasis26 A)
    (index : construction.ThirdPureRightIndex) :
    CompleteForm18Index A construction.removedBlock construction.complement :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr index))))

/-- The genuine form-(18) M3 rows in the complete ambient basis.

The mixed branch is the paper's diagonal `p+q` row; the other branches are the
`a`, `u`, and `w` rows. -/
noncomputable def CompleteBasis26.thirdForm18Vector
    (construction : CompleteBasis26 A) :
    construction.ThirdForm18Index → GeneratedAmbient A :=
  Sum.elim
    (fun a => construction.ambientBasis (Sum.inl (Sum.inl (Sum.inl a))))
    (Sum.elim
      (fun mixed =>
        construction.ambientBasis
            (Sum.inl (Sum.inl (construction.thirdMixedLeftCoordinate mixed))) +
          construction.ambientBasis
            (Sum.inl (Sum.inl (construction.thirdMixedRightCoordinate mixed))))
      (Sum.elim
        (fun pureLeft =>
          construction.ambientBasis
            (Sum.inl (Sum.inl (construction.thirdPureLeftCoordinate pureLeft))))
        (fun pureRight =>
          construction.ambientBasis
            (Sum.inl (Sum.inl (construction.thirdPureRightCoordinate pureRight))))))

/-- Every complete form-(18) third-row vector lies in the physical M3 rowspace. -/
theorem CompleteBasis26.thirdForm18Vector_mem
    (construction : CompleteBasis26 A) (index : construction.ThirdForm18Index) :
    construction.thirdForm18Vector index ∈ Assembly.generatedFactorRowSpace A 2 := by
  rcases index with a | (mixed | (pureLeft | pureRight))
  · exact construction.form18RowLaws (Sum.inl a)
  · simp only [CompleteBasis26.thirdForm18Vector,
      CompleteBasis26.thirdMixedLeftCoordinate,
      CompleteBasis26.thirdMixedRightCoordinate, Sum.elim_inr, Sum.elim_inl]
    exact (construction.form18RowLaws
      (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mixed)))))).2
  · simp only [CompleteBasis26.thirdForm18Vector,
      CompleteBasis26.thirdPureLeftCoordinate, Sum.elim_inr, Sum.elim_inl]
    exact (construction.form18RowLaws
      (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr pureLeft)))))).2
  · simp only [CompleteBasis26.thirdForm18Vector,
      CompleteBasis26.thirdPureRightCoordinate, Sum.elim_inr]
    exact (construction.form18RowLaws
      (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr pureRight)))))).2

/-- A pure-left third-row basis vector is the corresponding `u` variable of
the full form-(18) family. -/
theorem CompleteBasis26.thirdPureLeft_eq_form18Coordinate
    (construction : CompleteBasis26 A)
    (index : construction.ThirdPureLeftIndex) :
    FirstThree.coreTailThirdRowForm18Family
        (completeForm18Core_le_pairSpan A construction.removedBlock)
        construction.pair_inf_form18Core_eq_bot
        (Module.Basis.ofVectorSpace F2 construction.complement)
        (Sum.inr (Sum.inr (Sum.inl index))) =
      completeForm18FullVariableFamily A construction.removedBlock
        (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
          construction.tripleIntersectionVanishes)
        construction.complement (construction.thirdPureLeftCoordinate index) := by
  let row0 := completeThreeWiseQuotientRows A construction.removedBlock 0
  let row1 := completeThreeWiseQuotientRows A construction.removedBlock 1
  let core := completeForm18Core A construction.removedBlock
  let leftCore := FirstThree.firstInteractiveCore row0 row1 core
  let rightCore := FirstThree.secondInteractiveCore row0 row1 core
  have hleft : leftCore ≤ rightCore ⊔ core :=
    FirstThree.firstInteractiveCore_le_secondCore_sup_third
  have hright : rightCore ≤ leftCore ⊔ core :=
    FirstThree.secondInteractiveCore_le_firstCore_sup_third
  have hcore : core ≤ leftCore ⊔ rightCore :=
    FirstThree.third_le_firstCore_sup_secondCore
      (completeForm18Core_le_pairSpan A construction.removedBlock)
  have hindependent : leftCore ⊓ rightCore ⊓ core = ⊥ :=
    FirstThree.interactiveCores_inf_third_eq_bot construction.pair_inf_form18Core_eq_bot
  change ((ThreeRowNormalForm.thirdRowBasis
      (A := leftCore) (B := rightCore) (C := core) hcore hindependent
      (Sum.inr (Sum.inl index)) : core) :
        CompleteThreeWiseQuotientAmbient A construction.removedBlock) = _
  rw [ThreeRowNormalForm.thirdRowBasis_pureLeft_eq_correctedVariable_yPure
    hleft hright hcore hindependent index]
  rfl

/-- A pure-right third-row basis vector is the corresponding `w` variable of
the full form-(18) family. -/
theorem CompleteBasis26.thirdPureRight_eq_form18Coordinate
    (construction : CompleteBasis26 A)
    (index : construction.ThirdPureRightIndex) :
    FirstThree.coreTailThirdRowForm18Family
        (completeForm18Core_le_pairSpan A construction.removedBlock)
        construction.pair_inf_form18Core_eq_bot
        (Module.Basis.ofVectorSpace F2 construction.complement)
        (Sum.inr (Sum.inr (Sum.inr index))) =
      completeForm18FullVariableFamily A construction.removedBlock
        (firstThree_completeThreeWiseQuotient_eq_bot A construction.removedBlock
          construction.tripleIntersectionVanishes)
        construction.complement (construction.thirdPureRightCoordinate index) := by
  let row0 := completeThreeWiseQuotientRows A construction.removedBlock 0
  let row1 := completeThreeWiseQuotientRows A construction.removedBlock 1
  let core := completeForm18Core A construction.removedBlock
  let leftCore := FirstThree.firstInteractiveCore row0 row1 core
  let rightCore := FirstThree.secondInteractiveCore row0 row1 core
  have hleft : leftCore ≤ rightCore ⊔ core :=
    FirstThree.firstInteractiveCore_le_secondCore_sup_third
  have hright : rightCore ≤ leftCore ⊔ core :=
    FirstThree.secondInteractiveCore_le_firstCore_sup_third
  have hcore : core ≤ leftCore ⊔ rightCore :=
    FirstThree.third_le_firstCore_sup_secondCore
      (completeForm18Core_le_pairSpan A construction.removedBlock)
  have hindependent : leftCore ⊓ rightCore ⊓ core = ⊥ :=
    FirstThree.interactiveCores_inf_third_eq_bot construction.pair_inf_form18Core_eq_bot
  change ((ThreeRowNormalForm.thirdRowBasis
      (A := leftCore) (B := rightCore) (C := core) hcore hindependent
      (Sum.inr (Sum.inr index)) : core) :
        CompleteThreeWiseQuotientAmbient A construction.removedBlock) = _
  rw [ThreeRowNormalForm.thirdRowBasis_pureRight_eq_correctedVariable_zPure
    hleft hright hcore hindependent index]
  rfl

/-- After the H4 and H3 quotients, the complete ambient M3 family is exactly
the canonical Section 5.2 third-row family, including each diagonal `p+q`. -/
theorem CompleteBasis26.thirdForm18Vector_quotient
    (construction : CompleteBasis26 A) (index : construction.ThirdForm18Index) :
    (threeWiseRemovedSpace construction.removedBlock).mkQ
        ((Assembly.generatedFactorFourwiseIntersection A).mkQ
          (construction.thirdForm18Vector index)) =
      FirstThree.coreTailThirdRowForm18Family
        (completeForm18Core_le_pairSpan A construction.removedBlock)
        construction.pair_inf_form18Core_eq_bot
        (Module.Basis.ofVectorSpace F2 construction.complement) index := by
  rcases index with a | (mixed | (pureLeft | pureRight))
  · exact construction.form18Quotient (Sum.inl a)
  · simp only [CompleteBasis26.thirdForm18Vector, Sum.elim_inr, Sum.elim_inl,
      map_add]
    rw [construction.form18Quotient (construction.thirdMixedLeftCoordinate mixed),
      construction.form18Quotient (construction.thirdMixedRightCoordinate mixed)]
    exact (FirstThree.coreTailThirdRowForm18Family_mixed_eq_fullVariable_add
      (completeForm18Core_le_pairSpan A construction.removedBlock)
      construction.pair_inf_form18Core_eq_bot
      (Module.Basis.ofVectorSpace F2 construction.complement) mixed).symm
  · simp only [CompleteBasis26.thirdForm18Vector, Sum.elim_inr, Sum.elim_inl]
    rw [construction.form18Quotient (construction.thirdPureLeftCoordinate pureLeft)]
    exact (construction.thirdPureLeft_eq_form18Coordinate pureLeft).symm
  · simp only [CompleteBasis26.thirdForm18Vector, Sum.elim_inr]
    exact
      (construction.form18Quotient
        (construction.thirdPureRightCoordinate pureRight)).trans
      (construction.thirdPureRight_eq_form18Coordinate pureRight).symm

/-- The genuine complete form-(18) M3 vectors are linearly independent. -/
theorem CompleteBasis26.thirdForm18Vector_linearIndependent
    (construction : CompleteBasis26 A) :
    LinearIndependent F2 construction.thirdForm18Vector := by
  let quotient : GeneratedAmbient A →ₗ[F2]
      CompleteThreeWiseQuotientAmbient A construction.removedBlock :=
    (threeWiseRemovedSpace construction.removedBlock).mkQ.comp
      (Assembly.generatedFactorFourwiseIntersection A).mkQ
  apply LinearIndependent.of_comp quotient
  have hdisjoint : Disjoint (completeForm18Core A construction.removedBlock)
      construction.complement :=
    construction.complement_disjoint.mono
      (completeForm18Core_le_pairSpan A construction.removedBlock) le_rfl
  simpa only [Function.comp_def, quotient, LinearMap.comp_apply,
    construction.thirdForm18Vector_quotient] using
    (FirstThree.coreTailThirdRowForm18Family_linearIndependent
      (completeForm18Core_le_pairSpan A construction.removedBlock)
      construction.pair_inf_form18Core_eq_bot
      hdisjoint (Module.Basis.ofVectorSpace F2 construction.complement))

/-- The double-quotient image of the complete M3 family spans the complete
third quotient rowspace. -/
theorem CompleteBasis26.thirdForm18Vector_quotient_span
    (construction : CompleteBasis26 A) :
    (Submodule.span F2 (Set.range construction.thirdForm18Vector)).map
        ((threeWiseRemovedSpace construction.removedBlock).mkQ.comp
          (Assembly.generatedFactorFourwiseIntersection A).mkQ) =
      completeThreeWiseQuotientRows A construction.removedBlock 2 := by
  rw [Submodule.map_span, ← Set.range_comp]
  simpa only [Function.comp_def, LinearMap.comp_apply,
    construction.thirdForm18Vector_quotient] using
    (FirstThree.coreTailThirdRowForm18Family_span
      (completeForm18Core_le_pairSpan A construction.removedBlock)
      construction.pair_inf_form18Core_eq_bot
      construction.core_sup_complement
      (Module.Basis.ofVectorSpace F2 construction.complement))

end

end Grassmann.Pseudorandom.NormalForm.Generated
