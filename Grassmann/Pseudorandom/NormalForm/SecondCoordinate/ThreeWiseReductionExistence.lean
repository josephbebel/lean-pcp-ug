import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.ThreeWiseReduction

/-!
# Existence of the complete three-wise reduction
-/

namespace Grassmann.Pseudorandom.NormalForm

/--
A class in the quotient intersection of all rows except `missing` has a
representative in the corresponding intersection of the original rowspaces.
-/
theorem exists_complementaryRepresentative {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hpresent : ∀ omitted present, omitted ≠ present →
      removedBlock omitted ≤ rowSpace present)
    (missing : Fin 4)
    {x : E ⧸ (threeWiseRemovedSpace removedBlock)}
    (hx : x ∈ complementaryIntersection
      (fun present ↦ (rowSpace present).map (threeWiseRemovedSpace removedBlock).mkQ)
      missing) :
    ∃ representative : E,
      (threeWiseRemovedSpace removedBlock).mkQ representative = x ∧
        representative ∈ complementaryIntersection rowSpace missing := by
  have hxPresent : ∀ present, present ≠ missing →
      x ∈ (rowSpace present).map (threeWiseRemovedSpace removedBlock).mkQ := by
    intro present hne
    exact complementaryIntersection_le _ hne hx
  fin_cases missing
  · obtain ⟨v, hvClass, hv1, hv2, hv3⟩ :=
      exists_commonRepresentative_of_mem_three_quotientRows rowSpace removedBlock hpresent
        (first := 1) (second := 2) (third := 3) (by decide) (by decide) (by decide)
        (hxPresent 1 (by decide)) (hxPresent 2 (by decide)) (hxPresent 3 (by decide))
    refine ⟨v, hvClass, ?_⟩
    rw [complementaryIntersection, Submodule.mem_iInf]
    intro present
    rw [Submodule.mem_iInf]
    intro hne
    fin_cases present
    · exact (hne rfl).elim
    · exact hv1
    · exact hv2
    · exact hv3
  · obtain ⟨v, hvClass, hv0, hv2, hv3⟩ :=
      exists_commonRepresentative_of_mem_three_quotientRows rowSpace removedBlock hpresent
        (first := 0) (second := 2) (third := 3) (by decide) (by decide) (by decide)
        (hxPresent 0 (by decide)) (hxPresent 2 (by decide)) (hxPresent 3 (by decide))
    refine ⟨v, hvClass, ?_⟩
    rw [complementaryIntersection, Submodule.mem_iInf]
    intro present
    rw [Submodule.mem_iInf]
    intro hne
    fin_cases present
    · exact hv0
    · exact (hne rfl).elim
    · exact hv2
    · exact hv3
  · obtain ⟨v, hvClass, hv0, hv1, hv3⟩ :=
      exists_commonRepresentative_of_mem_three_quotientRows rowSpace removedBlock hpresent
        (first := 0) (second := 1) (third := 3) (by decide) (by decide) (by decide)
        (hxPresent 0 (by decide)) (hxPresent 1 (by decide)) (hxPresent 3 (by decide))
    refine ⟨v, hvClass, ?_⟩
    rw [complementaryIntersection, Submodule.mem_iInf]
    intro present
    rw [Submodule.mem_iInf]
    intro hne
    fin_cases present
    · exact hv0
    · exact hv1
    · exact (hne rfl).elim
    · exact hv3
  · obtain ⟨v, hvClass, hv0, hv1, hv2⟩ :=
      exists_commonRepresentative_of_mem_three_quotientRows rowSpace removedBlock hpresent
        (first := 0) (second := 1) (third := 2) (by decide) (by decide) (by decide)
        (hxPresent 0 (by decide)) (hxPresent 1 (by decide)) (hxPresent 2 (by decide))
    refine ⟨v, hvClass, ?_⟩
    rw [complementaryIntersection, Submodule.mem_iInf]
    intro present
    rw [Submodule.mem_iInf]
    intro hne
    fin_cases present
    · exact hv0
    · exact hv1
    · exact hv2
    · exact (hne rfl).elim

/--
TR18-006 §5.1 iterative three-wise removal.

Starting with zero four-wise intersection, choose four independent removed
subspaces, each contained in exactly the three present rowspaces and disjoint
from the omitted rowspace, until the quotient rowspaces have no nonzero
three-wise intersection.  This is the paper-faithful `H₃` boundary that the
basis-(26) construction must consume.
-/
theorem exists_iteratedThreeWiseRemoval {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (rowSpace : Fin 4 → Submodule K E)
    (hcommon : commonIntersection rowSpace = ⊥) :
    ∃ removedBlock : Fin 4 → Submodule K E,
      (∀ missing, Disjoint (removedBlock missing) (rowSpace missing)) ∧
        (∀ missing present, missing ≠ present →
          removedBlock missing ≤ rowSpace present) ∧
        let removedSpace := threeWiseRemovedSpace removedBlock
        ∀ missing,
          complementaryIntersection
            (fun present ↦ (rowSpace present).map removedSpace.mkQ) missing = ⊥ := by
  classical
  obtain ⟨removedBlock, homitted, hpresent, hmaximal⟩ :=
    exists_finrankMaximalThreeWiseRemovedBlocks rowSpace
  refine ⟨removedBlock, homitted, hpresent, ?_⟩
  dsimp only
  intro missing
  by_contra hnontrivial
  have hlt : (⊥ : Submodule K (E ⧸ threeWiseRemovedSpace removedBlock)) <
      complementaryIntersection
        (fun present ↦
          (rowSpace present).map (threeWiseRemovedSpace removedBlock).mkQ) missing :=
    bot_lt_iff_ne_bot.mpr hnontrivial
  obtain ⟨x, hx, hxNonzero⟩ := SetLike.exists_of_lt hlt
  have hxne : x ≠ 0 := by
    simpa [Submodule.mem_bot] using hxNonzero
  have hquotientCommon :=
    commonIntersection_quotientRows_eq_bot rowSpace removedBlock hcommon hpresent
  have hxNotMissing : x ∉
      (rowSpace missing).map (threeWiseRemovedSpace removedBlock).mkQ := by
    intro hxMissing
    have hxCommon : x ∈ commonIntersection
        (fun present ↦
          (rowSpace present).map (threeWiseRemovedSpace removedBlock).mkQ) := by
      rw [commonIntersection, Submodule.mem_iInf]
      intro present
      by_cases hpresentIndex : present = missing
      · simpa [hpresentIndex] using hxMissing
      · exact complementaryIntersection_le _ hpresentIndex hx
    rw [hquotientCommon, Submodule.mem_bot] at hxCommon
    exact hxne hxCommon
  obtain ⟨v, hvClass, hvPresent⟩ :=
    exists_complementaryRepresentative rowSpace removedBlock hpresent missing hx
  have hvFresh : v ∉ removedBlock missing ⊔ rowSpace missing := by
    intro hvSup
    rcases Submodule.mem_sup.mp hvSup with ⟨old, hold, omitted, homit, rfl⟩
    apply hxNotMissing
    refine ⟨omitted, homit, ?_⟩
    have holdRemoved : old ∈ threeWiseRemovedSpace removedBlock :=
      (le_iSup removedBlock missing) hold
    have holdZero : (threeWiseRemovedSpace removedBlock).mkQ old = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact holdRemoved
    simpa [map_add, holdZero] using hvClass
  obtain ⟨hcandidateOmitted, hcandidatePresent, hstrict⟩ :=
    extendThreeWiseRemovedBlock_valid_and_finrank_lt rowSpace removedBlock
      homitted hpresent missing v hvPresent hvFresh
  have hle := hmaximal (extendThreeWiseRemovedBlock removedBlock missing v)
    hcandidateOmitted hcandidatePresent
  exact (not_lt_of_ge hle) hstrict

end Grassmann.Pseudorandom.NormalForm
