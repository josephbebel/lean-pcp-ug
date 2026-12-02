import Grassmann.Pseudorandom.FourCorrelation.TripleIntersection

/-!
# Iterated three-wise rowspace reduction

This file proves the iterative removal step from Section 5.1 after the
one-stage intersection algebra has been isolated in `ThreeWiseIntersections`.
-/

namespace Grassmann.Pseudorandom.NormalForm

/--
Adjust a representative into a second rowspace without changing its class
modulo the removed space or leaving its first rowspace.
-/
theorem exists_removedBlockAdjustment {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present)
    {source target : Fin 4} (hne : target ≠ source) {a b : E}
    (ha : a ∈ rowSpace source) (hb : b ∈ rowSpace target)
    (hquot : (threeWiseRemovedSpace removedBlock).mkQ a =
      (threeWiseRemovedSpace removedBlock).mkQ b) :
    ∃ adjustment : E,
      adjustment ∈ removedBlock target ∧
        (threeWiseRemovedSpace removedBlock).mkQ (a - adjustment) =
          (threeWiseRemovedSpace removedBlock).mkQ a ∧
        a - adjustment ∈ rowSpace source ∧
        a - adjustment ∈ rowSpace target := by
  let removedSpace := threeWiseRemovedSpace removedBlock
  have hdiff : a - b ∈ removedSpace := by
    rw [Submodule.mkQ_apply] at hquot
    exact (Submodule.Quotient.eq removedSpace).mp hquot
  change a - b ∈ threeWiseRemovedSpace removedBlock at hdiff
  rw [threeWiseRemovedSpace_eq_sup_inRow removedBlock target] at hdiff
  rcases Submodule.mem_sup.mp hdiff with
    ⟨adjustment, hadjustment, other, hother, hdiffEq⟩
  refine ⟨adjustment, hadjustment, ?_, ?_, ?_⟩
  · have hadjustmentRemoved : adjustment ∈ removedSpace :=
      (le_iSup removedBlock target) hadjustment
    have hadjustmentZero : removedSpace.mkQ adjustment = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hadjustmentRemoved
    rw [map_sub, hadjustmentZero, sub_zero]
  · exact (rowSpace source).sub_mem ha (hpresent target source hne hadjustment)
  · have hotherTarget : other ∈ rowSpace target := by
      have hotherLe : threeWiseRemovedSpaceInRow removedBlock target ≤
          rowSpace target := by
        refine iSup_le fun missing ↦ ?_
        refine iSup_le fun hmissing ↦ ?_
        exact hpresent missing target hmissing
      exact hotherLe hother
    have heq : a - adjustment = b + other := calc
      a - adjustment = (a - b) - adjustment + b := by abel
      _ = (adjustment + other) - adjustment + b := by rw [hdiffEq]
      _ = b + other := by abel
    rw [heq]
    exact (rowSpace target).add_mem hb hotherTarget

/--
A class lying in three distinct quotient rowspaces has one representative in
the intersection of the three original rowspaces.
-/
theorem exists_commonRepresentative_of_mem_three_quotientRows {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present)
    {first second third : Fin 4}
    (hsecondFirst : second ≠ first)
    (hthirdFirst : third ≠ first)
    (hthirdSecond : third ≠ second)
    {x : E ⧸ (threeWiseRemovedSpace removedBlock)}
    (hfirst : x ∈ (rowSpace first).map (threeWiseRemovedSpace removedBlock).mkQ)
    (hsecond : x ∈ (rowSpace second).map (threeWiseRemovedSpace removedBlock).mkQ)
    (hthird : x ∈ (rowSpace third).map (threeWiseRemovedSpace removedBlock).mkQ) :
    ∃ representative : E,
      (threeWiseRemovedSpace removedBlock).mkQ representative = x ∧
        representative ∈ rowSpace first ∧
        representative ∈ rowSpace second ∧
        representative ∈ rowSpace third := by
  rcases hfirst with ⟨firstRep, hfirstRep, hfirstClass⟩
  rcases hsecond with ⟨secondRep, hsecondRep, hsecondClass⟩
  rcases hthird with ⟨thirdRep, hthirdRep, hthirdClass⟩
  have hfirstSecondClass :
      (threeWiseRemovedSpace removedBlock).mkQ firstRep =
        (threeWiseRemovedSpace removedBlock).mkQ secondRep := by
    rw [hfirstClass, hsecondClass]
  obtain ⟨secondAdjustment, hsecondAdjustment, hfirstAdjustedClass,
      hfirstAdjusted, hsecondAdjusted⟩ :=
    exists_removedBlockAdjustment rowSpace removedBlock hpresent hsecondFirst
      hfirstRep hsecondRep hfirstSecondClass
  let pairRep := firstRep - secondAdjustment
  have hpairClass : (threeWiseRemovedSpace removedBlock).mkQ pairRep = x := by
    change (threeWiseRemovedSpace removedBlock).mkQ (firstRep - secondAdjustment) = x
    rw [hfirstAdjustedClass, hfirstClass]
  have hpairThirdClass :
      (threeWiseRemovedSpace removedBlock).mkQ pairRep =
        (threeWiseRemovedSpace removedBlock).mkQ thirdRep := by
    rw [hpairClass, hthirdClass]
  obtain ⟨thirdAdjustment, hthirdAdjustment, htripleClass,
      htripleFirst, htripleThird⟩ :=
    exists_removedBlockAdjustment rowSpace removedBlock hpresent hthirdFirst
      hfirstAdjusted hthirdRep hpairThirdClass
  let representative := pairRep - thirdAdjustment
  have htripleSecond : representative ∈ rowSpace second := by
    exact (rowSpace second).sub_mem hsecondAdjusted
      (hpresent third second hthirdSecond hthirdAdjustment)
  refine ⟨representative, ?_, htripleFirst, htripleSecond, htripleThird⟩
  exact htripleClass.trans hpairClass

/--
Compatible removed blocks cannot create a new four-wise intersection in the
quotient when the original four rowspaces have zero common intersection.
-/
theorem commonIntersection_quotientRows_eq_bot {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hcommon : commonIntersection rowSpace = ⊥)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present) :
    commonIntersection
      (fun present ↦ (rowSpace present).map (threeWiseRemovedSpace removedBlock).mkQ) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hxAll : ∀ present, x ∈
      (rowSpace present).map (threeWiseRemovedSpace removedBlock).mkQ := by
    exact (Submodule.mem_iInf _).mp (show x ∈ ⨅ present,
      (rowSpace present).map (threeWiseRemovedSpace removedBlock).mkQ from hx)
  obtain ⟨representative, hclass, hrow0, hrow1, hrow2⟩ :=
    exists_commonRepresentative_of_mem_three_quotientRows rowSpace removedBlock hpresent
      (first := 0) (second := 1) (third := 2) (by decide) (by decide) (by decide)
      (hxAll 0) (hxAll 1) (hxAll 2)
  rcases hxAll 3 with ⟨fourthRep, hfourthRep, hfourthClass⟩
  have hrepresentativeFourthClass :
      (threeWiseRemovedSpace removedBlock).mkQ representative =
        (threeWiseRemovedSpace removedBlock).mkQ fourthRep := by
    rw [hclass, hfourthClass]
  obtain ⟨fourthAdjustment, hfourthAdjustment, hadjustedClass,
      hadjustedRow0, hadjustedRow3⟩ :=
    exists_removedBlockAdjustment rowSpace removedBlock hpresent
      (source := 0) (target := 3) (by decide) hrow0 hfourthRep
      hrepresentativeFourthClass
  have hadjustedRow1 : representative - fourthAdjustment ∈ rowSpace 1 :=
    (rowSpace 1).sub_mem hrow1
      (hpresent 3 1 (by decide) hfourthAdjustment)
  have hadjustedRow2 : representative - fourthAdjustment ∈ rowSpace 2 :=
    (rowSpace 2).sub_mem hrow2
      (hpresent 3 2 (by decide) hfourthAdjustment)
  have hadjustedCommon : representative - fourthAdjustment ∈
      commonIntersection rowSpace := by
    rw [commonIntersection, Submodule.mem_iInf]
    intro present
    fin_cases present
    · exact hadjustedRow0
    · exact hadjustedRow1
    · exact hadjustedRow2
    · exact hadjustedRow3
  rw [hcommon, Submodule.mem_bot] at hadjustedCommon
  rw [Submodule.mem_bot]
  have hadjustedToX :
      (threeWiseRemovedSpace removedBlock).mkQ (representative - fourthAdjustment) = x :=
    hadjustedClass.trans hclass
  simpa [hadjustedCommon] using hadjustedToX.symm

/-- Adjoin one newly exposed three-wise direction to its omitted block. -/
noncomputable def extendThreeWiseRemovedBlock {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) (missing : Fin 4) (v : E) :
    Fin 4 → Submodule K E :=
  fun s ↦ if s = missing then removedBlock s ⊔ K ∙ v else removedBlock s

/--
Adjoining a fresh direction from one three-wise intersection preserves all
semantic block laws and strictly increases the total removed-space finrank.
-/
theorem extendThreeWiseRemovedBlock_valid_and_finrank_lt {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (homitted : ∀ missing, Disjoint (removedBlock missing) (rowSpace missing))
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present)
    (missing : Fin 4) (v : E)
    (hvPresent : v ∈ complementaryIntersection rowSpace missing)
    (hvFresh : v ∉ removedBlock missing ⊔ rowSpace missing) :
    (∀ omitted,
        Disjoint (extendThreeWiseRemovedBlock removedBlock missing v omitted)
          (rowSpace omitted)) ∧
      (∀ omitted present, omitted ≠ present →
        extendThreeWiseRemovedBlock removedBlock missing v omitted ≤ rowSpace present) ∧
      Module.finrank K (threeWiseRemovedSpace removedBlock) <
        Module.finrank K
          (threeWiseRemovedSpace (extendThreeWiseRemovedBlock removedBlock missing v)) := by
  classical
  have homittedExtended : ∀ omitted,
      Disjoint (extendThreeWiseRemovedBlock removedBlock missing v omitted)
        (rowSpace omitted) := by
    intro omitted
    by_cases hindex : omitted = missing
    · subst omitted
      rw [extendThreeWiseRemovedBlock, ite_eq_left rfl, Submodule.disjoint_def]
      intro x hxExtended hxMissing
      rcases Submodule.mem_sup.mp hxExtended with ⟨old, hold, fresh, hfresh, rfl⟩
      have hfreshInOldSupMissing : fresh ∈
          removedBlock missing ⊔ rowSpace missing := by
        apply Submodule.mem_sup.mpr
        refine ⟨-old, (removedBlock missing).neg_mem hold,
          old + fresh, hxMissing, ?_⟩
        abel
      have hspanDisjoint : Disjoint
          (removedBlock missing ⊔ rowSpace missing) (K ∙ v) :=
        Submodule.disjoint_span_singleton_of_notMem hvFresh
      have hfreshZero : fresh = 0 :=
        (Submodule.disjoint_def.mp hspanDisjoint) fresh hfreshInOldSupMissing hfresh
      have holdMissing : old ∈ rowSpace missing := by
        simpa [hfreshZero] using hxMissing
      have holdZero : old = 0 :=
        (Submodule.disjoint_def.mp (homitted missing)) old hold holdMissing
      simp [holdZero, hfreshZero]
    · rw [extendThreeWiseRemovedBlock, ite_eq_right hindex]
      exact homitted omitted
  have hpresentExtended : ∀ omitted present, omitted ≠ present →
      extendThreeWiseRemovedBlock removedBlock missing v omitted ≤ rowSpace present := by
    intro omitted present hne
    by_cases hindex : omitted = missing
    · subst omitted
      rw [extendThreeWiseRemovedBlock, ite_eq_left rfl]
      apply sup_le
      · exact hpresent missing present hne
      · apply (Submodule.span_singleton_le_iff_mem v (rowSpace present)).mpr
        exact complementaryIntersection_le rowSpace hne.symm hvPresent
    · rw [extendThreeWiseRemovedBlock, ite_eq_right hindex]
      exact hpresent omitted present hne
  refine ⟨homittedExtended, hpresentExtended, ?_⟩
  have htotal :
      threeWiseRemovedSpace (extendThreeWiseRemovedBlock removedBlock missing v) =
        threeWiseRemovedSpace removedBlock ⊔ K ∙ v := by
    apply le_antisymm
    · refine iSup_le fun omitted ↦ ?_
      by_cases hindex : omitted = missing
      · subst omitted
        rw [extendThreeWiseRemovedBlock, ite_eq_left rfl]
        exact sup_le (le_sup_of_le_left (le_iSup removedBlock missing)) le_sup_right
      · rw [extendThreeWiseRemovedBlock, ite_eq_right hindex]
        exact le_sup_of_le_left (le_iSup removedBlock omitted)
    · apply sup_le
      · refine iSup_le fun omitted ↦ ?_
        exact (show removedBlock omitted ≤
          extendThreeWiseRemovedBlock removedBlock missing v omitted from by
            by_cases hindex : omitted = missing
            · subst omitted
              rw [extendThreeWiseRemovedBlock, ite_eq_left rfl]
              exact le_sup_left
            · rw [extendThreeWiseRemovedBlock, ite_eq_right hindex]).trans
          (le_iSup (extendThreeWiseRemovedBlock removedBlock missing v) omitted)
      · exact (show K ∙ v ≤ extendThreeWiseRemovedBlock removedBlock missing v missing from by
          rw [extendThreeWiseRemovedBlock, ite_eq_left rfl]
          exact le_sup_right).trans
          (le_iSup (extendThreeWiseRemovedBlock removedBlock missing v) missing)
  have hotherLe : threeWiseRemovedSpaceInRow removedBlock missing ≤ rowSpace missing := by
    refine iSup_le fun omitted ↦ ?_
    refine iSup_le fun hne ↦ ?_
    exact hpresent omitted missing hne
  have htotalLe : threeWiseRemovedSpace removedBlock ≤
      removedBlock missing ⊔ rowSpace missing := by
    rw [threeWiseRemovedSpace_eq_sup_inRow removedBlock missing]
    exact sup_le le_sup_left (hotherLe.trans le_sup_right)
  have hvNotTotal : v ∉ threeWiseRemovedSpace removedBlock :=
    fun hv ↦ hvFresh (htotalLe hv)
  have hlt : threeWiseRemovedSpace removedBlock <
      threeWiseRemovedSpace removedBlock ⊔ K ∙ v := by
    rw [lt_iff_le_not_ge]
    refine ⟨le_sup_left, ?_⟩
    intro hge
    exact hvNotTotal (hge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  rw [htotal]
  exact Submodule.finrank_lt_finrank_of_lt hlt

end Grassmann.Pseudorandom.NormalForm
