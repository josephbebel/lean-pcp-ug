import Grassmann.Pseudorandom.FourCorrelation.QuotientRanks

/-!
# Three-wise intersection blocks

After the common intersection of a family of rowspaces has been removed, the
subspaces obtained by intersecting every rowspace except one form an internal
direct sum.  For four rowspaces these are exactly the four kinds of rows that
occur in three matrices in Section 5.1 of the paper.
-/

namespace Grassmann.Pseudorandom.NormalForm

/-- The rows common to every member of a rowspace family. -/
def commonIntersection {K E ι : Type*}
    [Semiring K] [AddCommMonoid E] [Module K E]
    (rowSpace : ι → Submodule K E) : Submodule K E :=
  ⨅ s, rowSpace s

/-- The image of one rowspace after removing the rows common to the whole family. -/
def commonQuotientRowSpace {K E ι : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (rowSpace : ι → Submodule K E) (s : ι) :
    Submodule K (E ⧸ (commonIntersection rowSpace)) :=
  (rowSpace s).map (commonIntersection rowSpace).mkQ

/-- The intersection of every rowspace except `missing`. -/
def complementaryIntersection {K E ι : Type*}
    [Semiring K] [AddCommMonoid E] [Module K E]
    (rowSpace : ι → Submodule K E) (missing : ι) : Submodule K E :=
  ⨅ present, ⨅ (_ : present ≠ missing), rowSpace present

/-- A complementary intersection lies in every rowspace other than the omitted one. -/
theorem complementaryIntersection_le {K E ι : Type*}
    [Semiring K] [AddCommMonoid E] [Module K E]
    (rowSpace : ι → Submodule K E) {missing present : ι}
    (hne : present ≠ missing) :
    complementaryIntersection rowSpace missing ≤ rowSpace present := by
  exact iInf_le_of_le present (iInf_le_of_le hne le_rfl)

/-- Removing the common rows makes the quotient rowspaces have zero common intersection. -/
theorem commonQuotientRowSpaces_iInf_eq_bot {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [Nonempty ι]
    (rowSpace : ι → Submodule K E) :
    (⨅ s, commonQuotientRowSpace rowSpace s) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x hx
  let first : ι := Classical.choice inferInstance
  have hxFirst : x ∈ commonQuotientRowSpace rowSpace first :=
    (Submodule.mem_iInf _).mp hx first
  rcases hxFirst with ⟨a, haFirst, hxa⟩
  have haCommon : a ∈ commonIntersection rowSpace := by
    rw [commonIntersection, Submodule.mem_iInf]
    intro s
    have hxS : x ∈ commonQuotientRowSpace rowSpace s :=
      (Submodule.mem_iInf _).mp hx s
    rcases hxS with ⟨b, hbS, hxb⟩
    have hab : a - b ∈ commonIntersection rowSpace := by
      rw [Submodule.mkQ_apply] at hxa hxb
      apply (Submodule.Quotient.eq (commonIntersection rowSpace)).mp
      rw [hxa, hxb]
    have habS : a - b ∈ rowSpace s :=
      (iInf_le (fun t ↦ rowSpace t) s) hab
    have : a - b + b ∈ rowSpace s := (rowSpace s).add_mem habS hbS
    simpa using this
  have hqa : (commonIntersection rowSpace).mkQ a = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact haCommon
  rw [Submodule.mem_bot]
  rw [← hxa, hqa]

/--
Once the total common intersection is zero, the complementary intersections
are independent.  In the four-row case this is the direct-sum fact needed to
choose all four three-wise-removed basis blocks simultaneously.
-/
theorem complementaryIntersections_iSupIndep {K E ι : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (rowSpace : ι → Submodule K E)
    (hcommon : (⨅ s, rowSpace s) = ⊥) :
    iSupIndep (complementaryIntersection rowSpace) := by
  rw [iSupIndep_def]
  intro missing
  rw [Submodule.disjoint_def]
  intro x hxMissing hxOther
  have hxInMissing : x ∈ rowSpace missing := by
    apply (show (⨆ present, ⨆ (_ : present ≠ missing),
        complementaryIntersection rowSpace present) ≤ rowSpace missing from ?_) hxOther
    refine iSup_le fun present ↦ ?_
    refine iSup_le fun hne ↦ ?_
    exact complementaryIntersection_le rowSpace hne.symm
  have hxCommon : x ∈ ⨅ s, rowSpace s := by
    rw [Submodule.mem_iInf]
    intro present
    by_cases hpresent : present = missing
    · simpa [hpresent] using hxInMissing
    · exact complementaryIntersection_le rowSpace hpresent hxMissing
  rw [hcommon] at hxCommon
  exact hxCommon

/--
The rows present in every quotient rowspace except one form an independent
family.  For four rowspaces these are the four three-wise-removed blocks of
Section 5.1.
-/
theorem commonQuotientComplementaryIntersections_iSupIndep {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [Nonempty ι]
    (rowSpace : ι → Submodule K E) :
    iSupIndep (complementaryIntersection (commonQuotientRowSpace rowSpace)) := by
  apply complementaryIntersections_iSupIndep
  exact commonQuotientRowSpaces_iInf_eq_bot rowSpace

/-- A fixed basis for the rows present in every quotient rowspace except `missing`. -/
noncomputable def complementaryIntersectionBasis {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (rowSpace : ι → Submodule K E) (missing : ι) :
    Module.Basis
      (Fin (Module.finrank K
        (complementaryIntersection (commonQuotientRowSpace rowSpace) missing)))
      K (complementaryIntersection (commonQuotientRowSpace rowSpace) missing) :=
  Module.finBasisOfFinrankEq K _ rfl

/-- One chosen row from the current complementary intersection omitted by `missing`. -/
noncomputable def complementaryIntersectionRow {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (rowSpace : ι → Submodule K E) (missing : ι)
    (j : Fin (Module.finrank K
      (complementaryIntersection (commonQuotientRowSpace rowSpace) missing))) :
    E ⧸ (commonIntersection rowSpace) :=
  complementaryIntersectionBasis rowSpace missing j

/-- A chosen complementary-intersection row is nonzero. -/
theorem complementaryIntersectionRow_ne_zero {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (rowSpace : ι → Submodule K E) (missing : ι)
    (j : Fin (Module.finrank K
      (complementaryIntersection (commonQuotientRowSpace rowSpace) missing))) :
    complementaryIntersectionRow rowSpace missing j ≠ 0 := by
  intro hzero
  have hsubtype : complementaryIntersectionBasis rowSpace missing j = 0 := by
    ext
    exact hzero
  exact (complementaryIntersectionBasis rowSpace missing).linearIndependent.ne_zero j hsubtype

/--
The chosen row from the current block omitted by `missing` belongs to precisely
the other rowspaces.  Iterating this construction is still required to obtain
the paper's final `H₃` family.
-/
theorem complementaryIntersectionRow_mem_iff {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [Nonempty ι]
    (rowSpace : ι → Submodule K E) (missing present : ι)
    (j : Fin (Module.finrank K
      (complementaryIntersection (commonQuotientRowSpace rowSpace) missing))) :
    complementaryIntersectionRow rowSpace missing j ∈
      commonQuotientRowSpace rowSpace present ↔
      present ≠ missing := by
  constructor
  · intro hmem heq
    subst present
    have hcommon : complementaryIntersectionRow rowSpace missing j ∈
        ⨅ s, commonQuotientRowSpace rowSpace s := by
      rw [Submodule.mem_iInf]
      intro s
      by_cases hs : s = missing
      · simpa [hs] using hmem
      · exact complementaryIntersection_le (commonQuotientRowSpace rowSpace) hs
          (complementaryIntersectionBasis rowSpace missing j).2
    rw [commonQuotientRowSpaces_iInf_eq_bot rowSpace, Submodule.mem_bot] at hcommon
    exact complementaryIntersectionRow_ne_zero rowSpace missing j hcommon
  · intro hne
    exact complementaryIntersection_le (commonQuotientRowSpace rowSpace) hne
      (complementaryIntersectionBasis rowSpace missing j).2

/-- The span of all rows removed during the iterative three-wise reduction. -/
def threeWiseRemovedSpace {K E : Type*}
    [Semiring K] [AddCommMonoid E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) : Submodule K E :=
  ⨆ missing, removedBlock missing

/-- The removed blocks present in `rowSpace present`. -/
def threeWiseRemovedSpaceInRow {K E : Type*}
    [Semiring K] [AddCommMonoid E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) (present : Fin 4) : Submodule K E :=
  ⨆ missing, ⨆ (_ : missing ≠ present), removedBlock missing

/-- The total removed space is one omitted block plus the three blocks present in that row. -/
theorem threeWiseRemovedSpace_eq_sup_inRow {K E : Type*}
    [Semiring K] [AddCommMonoid E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) (present : Fin 4) :
    threeWiseRemovedSpace removedBlock =
      removedBlock present ⊔ threeWiseRemovedSpaceInRow removedBlock present := by
  apply le_antisymm
  · refine iSup_le fun missing ↦ ?_
    by_cases hmissing : missing = present
    · subst missing
      exact le_sup_left
    · exact le_sup_of_le_right
        (le_iSup_of_le missing (le_iSup_of_le hmissing le_rfl))
  · apply sup_le
    · exact le_iSup removedBlock present
    · refine iSup_le fun missing ↦ ?_
      refine iSup_le fun _ ↦ ?_
      exact le_iSup removedBlock missing

/-- Blocks contained in the other rowspaces and disjoint from the omitted one are independent. -/
theorem threeWiseRemovedBlocks_iSupIndep {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present)
    (homitted : ∀ missing, Disjoint (removedBlock missing) (rowSpace missing)) :
    iSupIndep removedBlock := by
  rw [iSupIndep_def]
  intro missing
  apply (homitted missing).mono_right
  refine iSup_le fun present ↦ ?_
  refine iSup_le fun hpresentIndex ↦ ?_
  exact hpresent present missing hpresentIndex

/--
If each removed block is contained in the other three rowspaces and disjoint
from its omitted rowspace, then the part of the total removed space lying in a
given rowspace is exactly the sum of the other three blocks.
-/
theorem threeWiseRemovedSpace_inf_rowSpace {K E : Type*}
    [Ring K] [AddCommGroup E] [Module K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present)
    (homitted : ∀ missing, Disjoint (removedBlock missing) (rowSpace missing))
    (present : Fin 4) :
    threeWiseRemovedSpace removedBlock ⊓ rowSpace present =
      threeWiseRemovedSpaceInRow removedBlock present := by
  have hsplit := threeWiseRemovedSpace_eq_sup_inRow removedBlock present
  have hother : threeWiseRemovedSpaceInRow removedBlock present ≤ rowSpace present := by
    refine iSup_le fun missing ↦ ?_
    refine iSup_le fun hmissing ↦ ?_
    exact hpresent missing present hmissing
  rw [hsplit]
  apply le_antisymm
  · intro x hx
    rcases Submodule.mem_sup.mp hx.1 with ⟨omitted, homittedBlock, other, hotherBlock, rfl⟩
    have homittedRow : omitted ∈ rowSpace present := by
      have hdiff := (rowSpace present).sub_mem hx.2 (hother hotherBlock)
      simpa using hdiff
    have homittedZero : omitted = 0 :=
      (Submodule.disjoint_def.mp (homitted present)) omitted homittedBlock homittedRow
    simpa [homittedZero] using hotherBlock
  · intro x hx
    exact ⟨Submodule.mem_sup_right hx, hother hx⟩

/--
Among all four-block families satisfying the semantic omitted/present
rowspace laws, one has maximal total finrank.
-/
theorem exists_finrankMaximalThreeWiseRemovedBlocks {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (rowSpace : Fin 4 → Submodule K E) :
    ∃ removedBlock : Fin 4 → Submodule K E,
      (∀ missing, Disjoint (removedBlock missing) (rowSpace missing)) ∧
        (∀ missing present, missing ≠ present →
          removedBlock missing ≤ rowSpace present) ∧
        ∀ candidate : Fin 4 → Submodule K E,
          (∀ missing, Disjoint (candidate missing) (rowSpace missing)) →
          (∀ missing present, missing ≠ present →
            candidate missing ≤ rowSpace present) →
          Module.finrank K (threeWiseRemovedSpace candidate) ≤
            Module.finrank K (threeWiseRemovedSpace removedBlock) := by
  classical
  let achievable : Set ℕ := {rank | ∃ removedBlock : Fin 4 → Submodule K E,
    (∀ missing, Disjoint (removedBlock missing) (rowSpace missing)) ∧
      (∀ missing present, missing ≠ present →
        removedBlock missing ≤ rowSpace present) ∧
      Module.finrank K (threeWiseRemovedSpace removedBlock) = rank}
  have hnonempty : achievable.Nonempty := by
    refine ⟨0, fun _ ↦ ⊥, ?_, ?_, ?_⟩
    · intro missing
      simp
    · intro missing present hne
      exact bot_le
    · apply Submodule.finrank_eq_zero.mpr
      rw [threeWiseRemovedSpace, eq_bot_iff]
      exact iSup_le fun _ ↦ le_rfl
  have hbounded : BddAbove achievable := by
    refine ⟨Module.finrank K E, ?_⟩
    intro rank hrank
    rcases hrank with ⟨removedBlock, _, _, hrank⟩
    rw [← hrank]
    exact Submodule.finrank_le (threeWiseRemovedSpace removedBlock)
  have hmaxMem : sSup achievable ∈ achievable := Nat.sSup_mem hnonempty hbounded
  rcases hmaxMem with ⟨removedBlock, homitted, hpresent, hrank⟩
  refine ⟨removedBlock, homitted, hpresent, ?_⟩
  intro candidate hcandidateOmitted hcandidatePresent
  rw [hrank]
  apply le_csSup hbounded
  exact ⟨candidate, hcandidateOmitted, hcandidatePresent, rfl⟩

end Grassmann.Pseudorandom.NormalForm
