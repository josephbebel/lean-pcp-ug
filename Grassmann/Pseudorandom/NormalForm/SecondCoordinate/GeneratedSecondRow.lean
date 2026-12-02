import Grassmann.Pseudorandom.NormalForm.CoordinateBases.GeneratedForm18

/-!
# The second row in the complete generated basis

This file pulls the exact form-(18) M2 span back across the complete H3
quotient.  The kernel contribution is indexed by the semantic H3 blocks
present in M2, rather than by an arithmetic split of an anonymous `Fin` type.
-/

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

/-- The semantic M2 coordinates before the final H4 pullback. -/
def completeQuotientBasisIsSecondRow {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :
    CompleteQuotientBasisIndex A removedBlock complement → Prop
  | Sum.inl index => FirstThree.coreTailFullVariableIsSecondRow index
  | Sum.inr index => (1 : Fin 4) ≠ index.1

/-- The semantic M2 coordinates in the full generated basis. -/
def completeBasis26IsSecondRow {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)) :
    CompleteBasis26Index A removedBlock complement → Prop
  | Sum.inl index => completeQuotientBasisIsSecondRow A removedBlock complement index
  | Sum.inr _ => True

/--
The complete post-H4 basis vectors selected by M2 span exactly the second
fourwise-quotient rowspace.  The form-(18) part contributes `{v,q,w,z}` and
the kernel part contributes exactly the three H3 blocks present in M2.
-/
theorem completeQuotientSecondRow_span_eq {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hfirstThree :
      (completeThreeWiseQuotientRows A removedBlock 0 ⊓
          completeThreeWiseQuotientRows A removedBlock 1) ⊓
        completeThreeWiseQuotientRows A removedBlock 2 = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hle : complement ≤ completeThreeWiseQuotientRows A removedBlock 2)
    (family : CompleteQuotientBasisIndex A removedBlock complement →
      FourwiseQuotientAmbient A)
    (hformQuotient : ∀ index,
      (threeWiseRemovedSpace removedBlock).mkQ (family (Sum.inl index)) =
        completeForm18FullVariableFamily A removedBlock hfirstThree complement index)
    (hremoved : ∀ index,
      family (Sum.inr index) = threeWiseRemovedRow removedBlock index)
    (hformSecond : ∀ index,
      FirstThree.coreTailFullVariableIsSecondRow index →
        family (Sum.inl index) ∈ fourwiseQuotientRows A 1) :
    Submodule.span F2
        (family '' {index | completeQuotientBasisIsSecondRow
          A removedBlock complement index}) =
      fourwiseQuotientRows A 1 := by
  let removedSpace := threeWiseRemovedSpace removedBlock
  let secondRow := fourwiseQuotientRows A 1
  let FormIndex := {index : CompleteForm18Index A removedBlock complement //
    FirstThree.coreTailFullVariableIsSecondRow index}
  let RemovedIndex := ThreeWisePresentIndex removedBlock 1
  let formRows : FormIndex → secondRow :=
    fun index ↦ ⟨family (Sum.inl index.1), hformSecond index.1 index.2⟩
  let removedRows : RemovedIndex → secondRow := fun index ↦
    ⟨family (Sum.inr index.1), by
      rw [hremoved]
      exact (threeWiseRemovedRow_mem_iff (fourwiseQuotientRows A) removedBlock
        hpresent homitted index.1 1).2 index.2⟩
  have hformSpan :
      (Submodule.span F2 (Set.range formRows)).map
          (removedSpace.mkQ.comp secondRow.subtype) =
        secondRow.map removedSpace.mkQ := by
    rw [Submodule.map_span, ← Set.range_comp]
    have hrange : Set.range ((removedSpace.mkQ.comp secondRow.subtype) ∘ formRows) =
        completeForm18FullVariableFamily A removedBlock hfirstThree complement ''
          {index | FirstThree.coreTailFullVariableIsSecondRow index} := by
      ext x
      constructor
      · rintro ⟨index, rfl⟩
        refine ⟨index.1, index.2, ?_⟩
        simpa [removedSpace, secondRow, formRows, Function.comp_def] using
          (hformQuotient index.1).symm
      · rintro ⟨index, hindex, rfl⟩
        refine ⟨⟨index, hindex⟩, ?_⟩
        simpa [removedSpace, secondRow, formRows, Function.comp_def] using
          hformQuotient index
    rw [hrange, completeForm18SecondRow_span_eq A removedBlock hfirstThree complement hle]
    rfl
  have hremovedSpan : removedSpace.comap secondRow.subtype ≤
      Submodule.span F2 (Set.range removedRows) := by
    intro x hx
    have hxInf : (x : FourwiseQuotientAmbient A) ∈
        removedSpace ⊓ secondRow := ⟨hx, x.2⟩
    rw [threeWiseRemovedSpace_inf_rowSpace
      (fourwiseQuotientRows A) removedBlock hpresent homitted 1,
      ← span_threeWisePresentRows_eq removedBlock 1] at hxInf
    have hspanLe : Submodule.span F2
        (threeWiseRemovedRow removedBlock '' {index | (1 : Fin 4) ≠ index.1}) ≤
          (Submodule.span F2 (Set.range removedRows)).map secondRow.subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨index, hindex, rfl⟩
      refine ⟨removedRows ⟨index, hindex⟩,
        Submodule.subset_span ⟨⟨index, hindex⟩, rfl⟩, ?_⟩
      simp [removedRows, hremoved]
    rcases hspanLe hxInf with ⟨y, hy, hyx⟩
    have hyx' : y = x := Subtype.ext hyx
    simpa [hyx'] using hy
  have hspan := PullbackBasis.submoduleQuotientPullback_ambient_span_eq
    secondRow removedSpace formRows removedRows hformSpan hremovedSpan
  have hrange : Set.range
      (fun index : FormIndex ⊕ RemovedIndex ↦
        ((Sum.elim formRows removedRows index : secondRow) : FourwiseQuotientAmbient A)) =
      family '' {index | completeQuotientBasisIsSecondRow
        A removedBlock complement index} := by
    ext x
    constructor
    · rintro ⟨index, rfl⟩
      cases index with
      | inl formIndex =>
          exact ⟨Sum.inl formIndex.1, formIndex.2, rfl⟩
      | inr removedIndex =>
          exact ⟨Sum.inr removedIndex.1, removedIndex.2, rfl⟩
    · rintro ⟨index, hindex, rfl⟩
      cases index with
      | inl formIndex =>
          exact ⟨Sum.inl ⟨formIndex, hindex⟩, rfl⟩
      | inr removedIndex =>
          exact ⟨Sum.inr ⟨removedIndex, hindex⟩, rfl⟩
  rw [← hrange]
  exact hspan

/--
The semantic M2 coordinates of the full generated basis span exactly the
physical second rowspace after the final H4 pullback.
-/
theorem completeBasis26SecondRow_span_eq {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A))
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ fourwiseQuotientRows A present)
    (homitted : ∀ missing,
      Disjoint (removedBlock missing) (fourwiseQuotientRows A missing))
    (hfirstThree :
      (completeThreeWiseQuotientRows A removedBlock 0 ⊓
          completeThreeWiseQuotientRows A removedBlock 1) ⊓
        completeThreeWiseQuotientRows A removedBlock 2 = ⊥)
    (complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock))
    (hle : complement ≤ completeThreeWiseQuotientRows A removedBlock 2)
    (basis : Module.Basis (CompleteBasis26Index A removedBlock complement) F2
      (GeneratedAmbient A))
    (hformQuotient : ∀ index,
      (threeWiseRemovedSpace removedBlock).mkQ
          ((Assembly.generatedFactorFourwiseIntersection A).mkQ
            (basis (Sum.inl (Sum.inl index)))) =
        completeForm18FullVariableFamily A removedBlock hfirstThree complement index)
    (hremoved : ∀ index,
      (Assembly.generatedFactorFourwiseIntersection A).mkQ
          (basis (Sum.inl (Sum.inr index))) =
        threeWiseRemovedRow removedBlock index)
    (hformRows : completeForm18BasisRowLaws A removedBlock complement
      (fun index ↦ basis (Sum.inl (Sum.inl index))))
    (hcommon : ∀ index, basis (Sum.inr index) = commonFourwiseRow A index) :
    Submodule.span F2
        (basis '' {index | completeBasis26IsSecondRow
          A removedBlock complement index}) =
      Assembly.generatedFactorRowSpace A 1 := by
  let common := Assembly.generatedFactorFourwiseIntersection A
  let secondRow := Assembly.generatedFactorRowSpace A 1
  let quotientFamily : CompleteQuotientBasisIndex A removedBlock complement →
      FourwiseQuotientAmbient A :=
    fun index ↦ common.mkQ (basis (Sum.inl index))
  have hcommonLe : common ≤ secondRow := by
    intro x hx
    exact hx.1.1.2
  have mem_of_quotient : ∀ {x : GeneratedAmbient A},
      common.mkQ x ∈ secondRow.map common.mkQ → x ∈ secondRow := by
    intro x hx
    rcases hx with ⟨y, hy, hxy⟩
    have hdiff : x - y ∈ common := by
      exact (Submodule.Quotient.eq common).mp hxy.symm
    have hxEq : x = (x - y) + y := by abel
    rw [hxEq]
    exact secondRow.add_mem (hcommonLe hdiff) hy
  have hinnerMem : ∀ index,
      completeQuotientBasisIsSecondRow A removedBlock complement index →
        basis (Sum.inl index) ∈ secondRow := by
    intro index hindex
    cases index with
    | inl formIndex =>
      have hrow := hformRows formIndex
      cases formIndex with
      | inl _ => exact hindex.elim
      | inr rest =>
        cases rest with
        | inl core =>
          cases core with
          | inl _ => exact hrow.2
          | inr sides =>
            cases sides with
            | inl _ => exact hindex.elim
            | inr secondSide =>
              cases secondSide with
              | inl _ => exact hrow
              | inr _ => exact hrow.1
        | inr tails =>
          cases tails with
          | inl _ => exact hindex.elim
          | inr _ => exact hrow
    | inr removedIndex =>
      apply mem_of_quotient
      rw [hremoved]
      change threeWiseRemovedRow removedBlock removedIndex ∈ fourwiseQuotientRows A 1
      exact (threeWiseRemovedRow_mem_iff (fourwiseQuotientRows A) removedBlock
        hpresent homitted removedIndex 1).2 hindex
  have hquotientSpan : Submodule.span F2
      (quotientFamily '' {index | completeQuotientBasisIsSecondRow
        A removedBlock complement index}) = fourwiseQuotientRows A 1 := by
    apply completeQuotientSecondRow_span_eq A removedBlock hpresent homitted
      hfirstThree complement hle quotientFamily hformQuotient hremoved
    intro index hindex
    exact ⟨basis (Sum.inl (Sum.inl index)),
      hinnerMem (Sum.inl index) hindex, rfl⟩
  let InnerIndex := {index : CompleteQuotientBasisIndex A removedBlock complement //
    completeQuotientBasisIsSecondRow A removedBlock complement index}
  let CommonIndex := Fin (Module.finrank F2 common)
  let innerRows : InnerIndex → secondRow :=
    fun index ↦ ⟨basis (Sum.inl index.1), hinnerMem index.1 index.2⟩
  let commonRows : CommonIndex → secondRow := fun index ↦
    ⟨basis (Sum.inr index), by
      rw [hcommon]
      exact hcommonLe (Module.finBasisOfFinrankEq F2 common rfl index).2⟩
  have hinnerSpan :
      (Submodule.span F2 (Set.range innerRows)).map
          (common.mkQ.comp secondRow.subtype) =
        secondRow.map common.mkQ := by
    rw [Submodule.map_span, ← Set.range_comp]
    have hrange : Set.range ((common.mkQ.comp secondRow.subtype) ∘ innerRows) =
        quotientFamily '' {index | completeQuotientBasisIsSecondRow
          A removedBlock complement index} := by
      ext x
      constructor
      · rintro ⟨index, rfl⟩
        exact ⟨index.1, index.2, rfl⟩
      · rintro ⟨index, hindex, rfl⟩
        exact ⟨⟨index, hindex⟩, rfl⟩
    rw [hrange, hquotientSpan]
    rfl
  have hcommonSpan : common.comap secondRow.subtype ≤
      Submodule.span F2 (Set.range commonRows) := by
    intro x hx
    have hxSpan : (x : GeneratedAmbient A) ∈ Submodule.span F2
        (Set.range fun index : CommonIndex ↦ basis (Sum.inr index)) := by
      rw [show (fun index : CommonIndex ↦ basis (Sum.inr index)) =
          commonFourwiseRow A by funext index; exact hcommon index,
        show Submodule.span F2 (Set.range (commonFourwiseRow A)) = common by
          exact span_submodule_basis_coe common
            (Module.finBasisOfFinrankEq F2 common rfl)]
      exact hx
    have hspanLe : Submodule.span F2
        (Set.range fun index : CommonIndex ↦ basis (Sum.inr index)) ≤
          (Submodule.span F2 (Set.range commonRows)).map secondRow.subtype := by
      rw [Submodule.span_le]
      rintro _ ⟨index, rfl⟩
      exact ⟨commonRows index, Submodule.subset_span ⟨index, rfl⟩, rfl⟩
    rcases hspanLe hxSpan with ⟨y, hy, hyx⟩
    have hyx' : y = x := Subtype.ext hyx
    simpa [hyx'] using hy
  have hspan := PullbackBasis.submoduleQuotientPullback_ambient_span_eq
    secondRow common innerRows commonRows hinnerSpan hcommonSpan
  have hrange : Set.range
      (fun index : InnerIndex ⊕ CommonIndex ↦
        ((Sum.elim innerRows commonRows index : secondRow) : GeneratedAmbient A)) =
      basis '' {index | completeBasis26IsSecondRow
        A removedBlock complement index} := by
    ext x
    constructor
    · rintro ⟨index, rfl⟩
      cases index with
      | inl innerIndex => exact ⟨Sum.inl innerIndex.1, innerIndex.2, rfl⟩
      | inr commonIndex => exact ⟨Sum.inr commonIndex, trivial, rfl⟩
    · rintro ⟨index, hindex, rfl⟩
      cases index with
      | inl innerIndex => exact ⟨Sum.inl ⟨innerIndex, hindex⟩, rfl⟩
      | inr commonIndex => exact ⟨Sum.inr commonIndex, rfl⟩
  rw [← hrange]
  exact hspan

end Grassmann.Pseudorandom.NormalForm.Generated
