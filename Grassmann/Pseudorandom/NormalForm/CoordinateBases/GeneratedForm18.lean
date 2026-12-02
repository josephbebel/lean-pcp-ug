import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.CompleteThreeWiseQuotient
import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.RowCompatibleForm18Lift

/-!
# Form (18) after complete three-wise removal

The generic first-three-row construction is instantiated here on the paper-faithful quotient
by the complete H3 span.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The part of the third final quotient rowspace already lying in the first-two-row span. -/
noncomputable def completeForm18Core {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)) :
    Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock) :=
  FirstThree.thirdRowInPairSpan
    (completeThreeWiseQuotientRows A removedBlock 0)
    (completeThreeWiseQuotientRows A removedBlock 1)
    (completeThreeWiseQuotientRows A removedBlock 2)

/-- The full core/tail form-(18) variable family in the complete H3 quotient. -/
noncomputable def completeForm18FullVariableFamily {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (hfirstThree :
      (completeThreeWiseQuotientRows A removedBlock 0 ⊓
          completeThreeWiseQuotientRows A removedBlock 1) ⊓
        completeThreeWiseQuotientRows A removedBlock 2 = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :=
  FirstThree.coreTailFullVariableFamily
    (FirstThree.thirdRowInPairSpan_le_pairSpan
      (completeThreeWiseQuotientRows A removedBlock 0)
      (completeThreeWiseQuotientRows A removedBlock 1)
      (completeThreeWiseQuotientRows A removedBlock 2))
    (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hfirstThree)
    (Module.Basis.ofVectorSpace F2 complement)

/-- The semantic form-(18) coordinate index after complete three-wise removal. -/
abbrev CompleteForm18Index {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :=
  FirstThree.CoreTailFullVariableIndex
    (completeThreeWiseQuotientRows A removedBlock 0)
    (completeThreeWiseQuotientRows A removedBlock 1)
    (completeForm18Core A removedBlock)
    (Module.Basis.ofVectorSpaceIndex F2 complement)

/-- The form-(18) and H3 coordinates before the final H4 pullback. -/
abbrev CompleteQuotientBasisIndex {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :=
  CompleteForm18Index A removedBlock complement ⊕ ThreeWiseRemovedBasisIndex removedBlock

/-- The generated coordinate ambient before removing the common fourwise intersection. -/
abbrev GeneratedAmbient {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :=
  Fin (FullRowRankMap.fourRowSpaceDim A) → F2

/-- A chosen basis row of the common fourwise intersection. -/
noncomputable def commonFourwiseRow {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (index : Fin (Module.finrank F2 (Assembly.generatedFactorFourwiseIntersection A))) :
    GeneratedAmbient A :=
  Module.finBasisOfFinrankEq F2 (Assembly.generatedFactorFourwiseIntersection A) rfl index

/-- The full basis-(26) index before any coordinate renaming. -/
abbrev CompleteBasis26Index {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :=
  (CompleteForm18Index A removedBlock complement ⊕
      ThreeWiseRemovedBasisIndex removedBlock) ⊕
    Fin (Module.finrank F2 (Assembly.generatedFactorFourwiseIntersection A))

/-- The form-(18) part of a generated-ambient family obeys the paper's first-three row laws. -/
def completeForm18BasisRowLaws {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (family : CompleteForm18Index A removedBlock complement → GeneratedAmbient A) : Prop :=
  FirstThree.CoreTailFullVariableRowLaws
    (completeThreeWiseQuotientRows A removedBlock 0)
    (completeThreeWiseQuotientRows A removedBlock 1)
    (completeForm18Core A removedBlock)
    (Assembly.generatedFactorRowSpace A 0)
    (Assembly.generatedFactorRowSpace A 1)
    (Assembly.generatedFactorRowSpace A 2) family

/--
The form-(18) variables selected by the second-row predicate span exactly the
second rowspace after quotienting by the complete H3 span.
-/
theorem completeForm18SecondRow_span_eq {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (hfirstThree :
      (completeThreeWiseQuotientRows A removedBlock 0 ⊓
          completeThreeWiseQuotientRows A removedBlock 1) ⊓
        completeThreeWiseQuotientRows A removedBlock 2 = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hle : complement ≤ completeThreeWiseQuotientRows A removedBlock 2) :
    Submodule.span F2
        (completeForm18FullVariableFamily A removedBlock hfirstThree complement ''
          {index | FirstThree.coreTailFullVariableIsSecondRow index}) =
      completeThreeWiseQuotientRows A removedBlock 1 := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨index, hindex, rfl⟩
    have hlaws := FirstThree.coreTailFullVariableFamily_rowLaws
      (FirstThree.thirdRowInPairSpan_le_pairSpan
        (completeThreeWiseQuotientRows A removedBlock 0)
        (completeThreeWiseQuotientRows A removedBlock 1)
        (completeThreeWiseQuotientRows A removedBlock 2))
      (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hfirstThree)
      inf_le_right hle (Module.Basis.ofVectorSpace F2 complement)
    have hrow := hlaws index
    rcases index with a | ((v | ((p | u) | (q | w))) | (y | z))
    all_goals simp_all [completeForm18FullVariableFamily,
      FirstThree.coreTailFullVariableIsSecondRow]
  · exact FirstThree.coreTailFullVariableFamily_isSecondRow_span_ge
      (FirstThree.thirdRowInPairSpan_le_pairSpan
        (completeThreeWiseQuotientRows A removedBlock 0)
        (completeThreeWiseQuotientRows A removedBlock 1)
        (completeThreeWiseQuotientRows A removedBlock 2))
      (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hfirstThree)
      (Module.Basis.ofVectorSpace F2 complement)

/--
TR18-006 Section 5.2 form-(18) source after the complete Section 5.1 reduction.

The complement is genuinely constructed inside the third quotient rowspace.  Together with
the core it completes that rowspace and is disjoint from the first-two-row span.  Pulling the
resulting form-(18) family across the complete H3 quotient and adjoining the four semantic H3
block bases gives a basis of the fourwise quotient.  Pulling once more across the common H4
intersection gives a full generated-ambient basis.  The form-(18) representatives are chosen
jointly across H3 and retain their exact first-three-row laws across the common H4 quotient.
-/
theorem exists_completeForm18PullbackBasis {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal : ∀ missing,
      (A missing).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A missing)
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (htriple : ∀ missing,
      complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥) :
    let hfirstThree := firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple
    ∃ complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock),
      complement ≤ completeThreeWiseQuotientRows A removedBlock 2 ∧
        Disjoint
          (completeThreeWiseQuotientRows A removedBlock 0 ⊔
            completeThreeWiseQuotientRows A removedBlock 1)
          complement ∧
        completeForm18Core A removedBlock ⊔ complement =
          completeThreeWiseQuotientRows A removedBlock 2 ∧
        ∃ basis : Module.Basis (CompleteBasis26Index A removedBlock complement) F2
            (GeneratedAmbient A),
          (∀ index,
            (threeWiseRemovedSpace removedBlock).mkQ
                ((Assembly.generatedFactorFourwiseIntersection A).mkQ
                  (basis (Sum.inl (Sum.inl index)))) =
              completeForm18FullVariableFamily A removedBlock hfirstThree complement index) ∧
          (∀ index,
            (Assembly.generatedFactorFourwiseIntersection A).mkQ
                (basis (Sum.inl (Sum.inr index))) =
              threeWiseRemovedRow removedBlock index) ∧
          (∀ index present,
            (Assembly.generatedFactorFourwiseIntersection A).mkQ
                  (basis (Sum.inl (Sum.inr index))) ∈
                fourwiseQuotientRows A present ↔
              present ≠ index.1) ∧
          completeForm18BasisRowLaws A removedBlock complement
            (fun index ↦ basis (Sum.inl (Sum.inl index))) ∧
          ∀ index, basis (Sum.inr index) = commonFourwiseRow A index := by
  dsimp only
  let row0 := completeThreeWiseQuotientRows A removedBlock 0
  let row1 := completeThreeWiseQuotientRows A removedBlock 1
  let row2 := completeThreeWiseQuotientRows A removedBlock 2
  have hfirstThree := firstThree_completeThreeWiseQuotient_eq_bot A removedBlock htriple
  obtain ⟨complement, hle, _, hdisjoint, hsup, _, _, _, _, _, _, hindependent, hspan, _⟩ :=
    FirstThree.exists_firstThreeCoreTailForm18Families row0 row1 row2 hfirstThree
  change LinearIndependent F2
    (completeForm18FullVariableFamily A removedBlock hfirstThree complement) at hindependent
  change Submodule.span F2
      (Set.range (completeForm18FullVariableFamily A removedBlock hfirstThree complement)) =
    (completeThreeWiseQuotientRows A removedBlock 0 ⊔
      completeThreeWiseQuotientRows A removedBlock 1) ⊔
        completeThreeWiseQuotientRows A removedBlock 2 at hspan
  have hspanTop : Submodule.span F2
      (Set.range (completeForm18FullVariableFamily A removedBlock hfirstThree complement)) =
      ⊤ := by
    rw [hspan]
    exact completeThreeWiseQuotient_firstThree_sup_eq_top A hnormal removedBlock
  let ambient := FourwiseQuotientAmbient A
  let removedSpace : Submodule F2 ambient := threeWiseRemovedSpace removedBlock
  let quotientFamily :=
    completeForm18FullVariableFamily A removedBlock hfirstThree complement
  obtain ⟨lift, hlift, hliftRows⟩ :=
    FirstThree.exists_coreTailFullVariableFamily_rowCompatibleLift
      (fourwiseQuotientRows A) removedBlock hpresent
      (completeForm18Core A removedBlock) complement
      (FirstThree.thirdRowInPairSpan_le_pairSpan
        (completeThreeWiseQuotientRows A removedBlock 0)
        (completeThreeWiseQuotientRows A removedBlock 1)
        (completeThreeWiseQuotientRows A removedBlock 2))
      (FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hfirstThree)
      inf_le_right hle (Module.Basis.ofVectorSpace F2 complement)
  change removedSpace.mkQ ∘ lift = quotientFamily at hlift
  have hliftIndependent : LinearIndependent F2 (removedSpace.mkQ ∘ lift) := by
    rw [hlift]
    exact hindependent
  have hliftSpan : (Submodule.span F2 (Set.range lift)).map removedSpace.mkQ = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp, hlift]
    exact hspanTop
  have hblocks := threeWiseRemovedBlocks_iSupIndep
    (fourwiseQuotientRows A) removedBlock hpresent homitted
  let removedBasis := threeWiseRemovedBasis removedBlock hblocks
  let removedRows : ThreeWiseRemovedBasisIndex removedBlock → ambient :=
    fun index ↦ ((removedBasis index : removedSpace) : ambient)
  have hremovedIndependent : LinearIndependent F2 removedRows := by
    exact linearIndependent_submodule_basis_coe removedSpace removedBasis
  have hremovedSpan : Submodule.span F2 (Set.range removedRows) = removedSpace := by
    exact span_submodule_basis_coe removedSpace removedBasis
  let quotientBasis := PullbackBasis.quotientPullbackCompletionBasis
    removedSpace lift removedRows
    hliftIndependent hliftSpan hremovedIndependent hremovedSpan
  have hquotientForm18 : ∀ index,
      removedSpace.mkQ (quotientBasis (Sum.inl index)) = quotientFamily index := by
    intro index
    simp only [quotientBasis, PullbackBasis.quotientPullbackCompletionBasis,
      PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply, Sum.elim_inl]
    exact congrFun hlift index
  have hquotientLift : ∀ index, quotientBasis (Sum.inl index) = lift index := by
    intro index
    simp [quotientBasis, PullbackBasis.quotientPullbackCompletionBasis,
      PullbackBasis.pullbackCompletionBasis]
  have hquotientRemoved : ∀ index,
      quotientBasis (Sum.inr index) = threeWiseRemovedRow removedBlock index := by
    intro index
    simp [quotientBasis, PullbackBasis.quotientPullbackCompletionBasis,
      PullbackBasis.pullbackCompletionBasis, removedRows, removedBasis]
  have hquotientSupport : ∀ index present,
      quotientBasis (Sum.inr index) ∈ fourwiseQuotientRows A present ↔
        present ≠ index.1 := by
    intro index present
    rw [hquotientRemoved]
    exact threeWiseRemovedRow_mem_iff (fourwiseQuotientRows A) removedBlock
      hpresent homitted index present
  let generated := GeneratedAmbient A
  let common : Submodule F2 generated := Assembly.generatedFactorFourwiseIntersection A
  let fullQuotientFamily :
      (CompleteForm18Index A removedBlock complement ⊕
        ThreeWiseRemovedBasisIndex removedBlock) → generated ⧸ common :=
    quotientBasis
  have hfullMem : ∀ index, fullQuotientFamily index ∈
      (⊤ : Submodule F2 generated).map common.mkQ := by
    intro index
    simp
  let fullLift :
      (CompleteForm18Index A removedBlock complement ⊕
        ThreeWiseRemovedBasisIndex removedBlock) → generated :=
    fun index ↦
      (submoduleQuotientFamilyLift (⊤ : Submodule F2 generated) common
        fullQuotientFamily hfullMem index : generated)
  have hfullLift : common.mkQ ∘ fullLift = fullQuotientFamily := by
    funext index
    simpa [fullLift] using
      submoduleQuotientFamilyLift_mkQ (⊤ : Submodule F2 generated) common
        fullQuotientFamily hfullMem index
  have hfullLiftIndependent : LinearIndependent F2 (common.mkQ ∘ fullLift) := by
    rw [hfullLift]
    exact quotientBasis.linearIndependent
  have hfullLiftSpan : (Submodule.span F2 (Set.range fullLift)).map common.mkQ = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp, hfullLift]
    exact quotientBasis.span_eq
  let commonBasis := Module.finBasisOfFinrankEq F2 common rfl
  let commonRows : Fin (Module.finrank F2 common) → generated :=
    fun index ↦ ((commonBasis index : common) : generated)
  have hcommonIndependent : LinearIndependent F2 commonRows := by
    exact linearIndependent_submodule_basis_coe common commonBasis
  have hcommonSpan : Submodule.span F2 (Set.range commonRows) = common := by
    exact span_submodule_basis_coe common commonBasis
  let basis := PullbackBasis.quotientPullbackCompletionBasis common fullLift commonRows
    hfullLiftIndependent hfullLiftSpan hcommonIndependent hcommonSpan
  have hbasisQuotient : ∀ index,
      common.mkQ (basis (Sum.inl index)) = quotientBasis index := by
    intro index
    simp only [basis, PullbackBasis.quotientPullbackCompletionBasis,
      PullbackBasis.pullbackCompletionBasis, Module.Basis.mk_apply, Sum.elim_inl]
    exact congrFun hfullLift index
  have hbasisFormQuotient : ∀ index,
      common.mkQ (basis (Sum.inl (Sum.inl index))) = lift index := by
    intro index
    rw [hbasisQuotient]
    exact hquotientLift index
  have hcommon0 : common ≤ Assembly.generatedFactorRowSpace A 0 := by
    intro x hx
    exact hx.1.1.1
  have hcommon1 : common ≤ Assembly.generatedFactorRowSpace A 1 := by
    intro x hx
    exact hx.1.1.2
  have hcommon2 : common ≤ Assembly.generatedFactorRowSpace A 2 := by
    intro x hx
    exact hx.1.2
  have hbasisRows : completeForm18BasisRowLaws A removedBlock complement
      (fun index ↦ basis (Sum.inl (Sum.inl index))) := by
    exact FirstThree.coreTailFullVariableRowLaws_of_quotient
      (completeThreeWiseQuotientRows A removedBlock 0)
      (completeThreeWiseQuotientRows A removedBlock 1)
      (completeForm18Core A removedBlock)
      (Assembly.generatedFactorRowSpace A 0)
      (Assembly.generatedFactorRowSpace A 1)
      (Assembly.generatedFactorRowSpace A 2) common
      hcommon0 hcommon1 hcommon2 hbasisFormQuotient hliftRows
  have hbasisCommon : ∀ index, basis (Sum.inr index) = commonFourwiseRow A index := by
    intro index
    simp [basis, PullbackBasis.quotientPullbackCompletionBasis,
      PullbackBasis.pullbackCompletionBasis, commonRows, commonBasis, commonFourwiseRow]
    rfl
  refine ⟨complement, hle, hdisjoint, ?_, ?_⟩
  · exact hsup
  · refine ⟨basis, ?_, ?_, ?_, hbasisRows, hbasisCommon⟩
    · intro index
      rw [hbasisQuotient]
      exact hquotientForm18 index
    · intro index
      rw [hbasisQuotient]
      exact hquotientRemoved index
    · intro index present
      rw [hbasisQuotient]
      exact hquotientSupport index present

end Grassmann.Pseudorandom.NormalForm.Generated
