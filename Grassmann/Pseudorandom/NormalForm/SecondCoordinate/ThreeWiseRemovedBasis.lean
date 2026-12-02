import Grassmann.Pseudorandom.NormalForm.Pullback.Basis
import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.ThreeWiseReductionExistence

/-!
# Dimensions of the three-wise removed rows

The four semantic blocks removed in TR18-006 Section 5.1 are independent.  This file
turns that geometric fact into the exact row-count identities used by basis (26).
-/

namespace Grassmann.Pseudorandom.NormalForm

/-- The dimension of a finite independent sum is the sum of the dimensions. -/
theorem finrank_iSup_of_iSupIndep {K E ι : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype ι]
    (space : ι → Submodule K E) (hindependent : iSupIndep space) :
    Module.finrank K ↥(⨆ i, space i) = ∑ i, Module.finrank K (space i) := by
  classical
  let total := ⨆ i, space i
  let part : ι → Submodule K total := fun i ↦ (space i).comap total.subtype
  have hmap (i : ι) : (part i).map total.subtype = space i := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨⟨x, le_iSup space i hx⟩, hx, rfl⟩
  have hpartIndependent : iSupIndep part := by
    intro i
    rw [Submodule.disjoint_def]
    intro x hxi hxOther
    have hxOther' : (x : E) ∈ ⨆ j, ⨆ (_ : j ≠ i), space j := by
      apply (show (⨆ j, ⨆ (_ : j ≠ i), part j) ≤
          (⨆ j, ⨆ (_ : j ≠ i), space j).comap total.subtype from ?_)
        hxOther
      refine iSup_le fun j ↦ ?_
      refine iSup_le fun hji ↦ ?_
      intro y hy
      have hj : space j ≤ ⨆ (_ : j ≠ i), space j :=
        le_iSup (fun _ : j ≠ i ↦ space j) hji
      have hall : (⨆ (_ : j ≠ i), space j) ≤
          ⨆ j, ⨆ (_ : j ≠ i), space j :=
        le_iSup (fun j ↦ ⨆ (_ : j ≠ i), space j) j
      exact hall (hj hy)
    apply Subtype.ext
    exact Submodule.disjoint_def.mp (hindependent i) (x : E) hxi hxOther'
  have hpartSpans : ⨆ i, part i = ⊤ := by
    apply Submodule.map_injective_of_injective total.injective_subtype
    rw [Submodule.map_iSup]
    simp_rw [hmap]
    change total = (⊤ : Submodule K total).map total.subtype
    ext x
    simp [total]
  have hequiv := hpartIndependent.linearEquiv hpartSpans
  calc
    Module.finrank K ↥(⨆ i, space i) = Module.finrank K total := rfl
    _ = Module.finrank K (Π₀ i, part i) := hequiv.finrank_eq.symm
    _ = ∑ i, Module.finrank K (part i) :=
      Module.finrank_directSum K (fun i ↦ (part i : Type _))
    _ = ∑ i, Module.finrank K (space i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hmap, Submodule.finrank_map_subtype_eq]

/-- The number of removed basis rows whose unique omitted row is `missing`. -/
noncomputable def threeWiseRemovedCount {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) (missing : Fin 4) : ℕ :=
  Module.finrank K (removedBlock missing)

/--
The removed part of row `present` has exactly the sum of the other three block counts.
This is the dimension identity behind the paper's sets `r(s)`.
-/
theorem finrank_threeWiseRemovedSpaceInRow {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present)
    (homitted : ∀ missing, Disjoint (removedBlock missing) (rowSpace missing))
    (present : Fin 4) :
    Module.finrank K (threeWiseRemovedSpaceInRow removedBlock present) =
      ∑ missing : { missing : Fin 4 // missing ≠ present },
        threeWiseRemovedCount removedBlock missing := by
  let presentBlock : { missing : Fin 4 // missing ≠ present } → Submodule K E :=
    fun missing ↦ removedBlock missing
  have hspan : threeWiseRemovedSpaceInRow removedBlock present =
      ⨆ missing, presentBlock missing := by
    apply le_antisymm
    · refine iSup_le fun missing ↦ ?_
      refine iSup_le fun hmissing ↦ ?_
      exact le_iSup presentBlock ⟨missing, hmissing⟩
    · refine iSup_le fun missing ↦ ?_
      exact le_iSup_of_le missing.1 (le_iSup_of_le missing.2 le_rfl)
  have hindependent : iSupIndep presentBlock :=
    (threeWiseRemovedBlocks_iSupIndep rowSpace removedBlock hpresent homitted).comp
      Subtype.val_injective
  rw [hspan]
  simpa [presentBlock, threeWiseRemovedCount] using
    finrank_iSup_of_iSupIndep presentBlock hindependent

/-- A basis of the semantic block whose unique omitted row is `missing`. -/
noncomputable def threeWiseRemovedBlockBasis {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) (missing : Fin 4) :
    Module.Basis (Fin (threeWiseRemovedCount removedBlock missing)) K
      (removedBlock missing) :=
  Module.finBasisOfFinrankEq K _ rfl

/-- The joint index of the four semantic three-wise-removed basis blocks. -/
abbrev ThreeWiseRemovedBasisIndex {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) :=
  Σ missing, Fin (threeWiseRemovedCount removedBlock missing)

/-- A removed row, indexed by its unique omitted row and its within-block coordinate. -/
noncomputable def threeWiseRemovedRow {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E)
    (index : ThreeWiseRemovedBasisIndex removedBlock) : E :=
  threeWiseRemovedBlockBasis removedBlock index.1 index.2

/-- Every chosen removed row is nonzero. -/
theorem threeWiseRemovedRow_ne_zero {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E)
    (index : ThreeWiseRemovedBasisIndex removedBlock) :
    threeWiseRemovedRow removedBlock index ≠ 0 := by
  intro hzero
  apply (threeWiseRemovedBlockBasis removedBlock index.1).linearIndependent.ne_zero index.2
  apply Subtype.ext
  exact hzero

/-- The direct-sum basis obtained from the four semantic block bases. -/
noncomputable def threeWiseRemovedDirectBasis {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) :
    Module.Basis (ThreeWiseRemovedBasisIndex removedBlock) K
      (Π₀ missing, removedBlock missing) :=
  DFinsupp.basis fun missing ↦ threeWiseRemovedBlockBasis removedBlock missing

/-- A chosen block-basis row placed in its summand of the removed direct sum. -/
noncomputable def threeWiseRemovedDirectRow {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E)
    (index : ThreeWiseRemovedBasisIndex removedBlock) :
    Π₀ missing, removedBlock missing :=
  threeWiseRemovedDirectBasis removedBlock index

/-- The direct-sum inclusion of all four removed blocks into the ambient rowspace. -/
def threeWiseRemovedSum {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) :
    (Π₀ missing, removedBlock missing) →ₗ[K] E :=
  DFinsupp.lsum ℕ fun missing ↦ (removedBlock missing).subtype

@[simp]
theorem threeWiseRemovedSum_directRow {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E)
    (index : ThreeWiseRemovedBasisIndex removedBlock) :
    threeWiseRemovedSum removedBlock (threeWiseRemovedDirectRow removedBlock index) =
      threeWiseRemovedRow removedBlock index := by
  simp [threeWiseRemovedSum, threeWiseRemovedDirectRow, threeWiseRemovedDirectBasis,
    threeWiseRemovedRow, DFinsupp.basis]

/-- The chosen basis rows are independent before summing the four semantic blocks. -/
theorem threeWiseRemovedDirectRows_linearIndependent {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) :
    LinearIndependent K (threeWiseRemovedDirectRow removedBlock) := by
  exact (threeWiseRemovedDirectBasis removedBlock).linearIndependent

/-- The bases of independent removed blocks form one linearly independent row family. -/
theorem threeWiseRemovedRows_linearIndependent {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) (hindependent : iSupIndep removedBlock) :
    LinearIndependent K (threeWiseRemovedRow removedBlock) := by
  have hsumInjective : Function.Injective (threeWiseRemovedSum removedBlock) :=
    hindependent.dfinsupp_lsum_injective
  have hmapped := (threeWiseRemovedDirectRows_linearIndependent removedBlock).map'
    (threeWiseRemovedSum removedBlock) (LinearMap.ker_eq_bot.mpr hsumInjective)
  simpa [Function.comp_def] using hmapped

/--
The simultaneous basis of the complete `H₃` span.  Its outer index records the
unique row from which each basis vector is absent.
-/
noncomputable def threeWiseRemovedBasis {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) (hindependent : iSupIndep removedBlock) :
    Module.Basis (ThreeWiseRemovedBasisIndex removedBlock) K
      (threeWiseRemovedSpace removedBlock) := by
  let row : ThreeWiseRemovedBasisIndex removedBlock → threeWiseRemovedSpace removedBlock :=
    fun index ↦ ⟨threeWiseRemovedRow removedBlock index,
      le_iSup removedBlock index.1
        (threeWiseRemovedBlockBasis removedBlock index.1 index.2).2⟩
  have hrow : LinearIndependent K row := by
    apply LinearIndependent.of_comp (threeWiseRemovedSpace removedBlock).subtype
    simpa [row, Function.comp_def] using
      threeWiseRemovedRows_linearIndependent removedBlock hindependent
  apply basisOfLinearIndependentOfCardEqFinrank' row hrow
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (finrank_iSup_of_iSupIndep removedBlock hindependent).symm

@[simp]
theorem threeWiseRemovedBasis_apply {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) (hindependent : iSupIndep removedBlock)
    (index : ThreeWiseRemovedBasisIndex removedBlock) :
    ((threeWiseRemovedBasis removedBlock hindependent index :
      threeWiseRemovedSpace removedBlock) : E) = threeWiseRemovedRow removedBlock index := by
  simp [threeWiseRemovedBasis]

/-- A chosen removed row belongs precisely to the three rowspaces other than its omitted row. -/
theorem threeWiseRemovedRow_mem_iff {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present)
    (homitted : ∀ missing, Disjoint (removedBlock missing) (rowSpace missing))
    (index : ThreeWiseRemovedBasisIndex removedBlock) (present : Fin 4) :
    threeWiseRemovedRow removedBlock index ∈ rowSpace present ↔ present ≠ index.1 := by
  have hblock : threeWiseRemovedRow removedBlock index ∈ removedBlock index.1 :=
    (threeWiseRemovedBlockBasis removedBlock index.1 index.2).2
  constructor
  · intro hrow heq
    subst present
    exact threeWiseRemovedRow_ne_zero removedBlock index
      (Submodule.disjoint_def.mp (homitted index.1) _ hblock hrow)
  · intro hne
    exact hpresent index.1 present hne.symm hblock

/--
The semantic H3 basis rows present in row `present` span exactly the three
removed blocks carried by that row.  This is the kernel-completion identity
used when the complete H3 quotient basis is pulled back to a physical rowspace.
-/
theorem span_threeWisePresentRows_eq {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) (present : Fin 4) :
    Submodule.span K
        (threeWiseRemovedRow removedBlock ''
          {index | present ≠ index.1}) =
      threeWiseRemovedSpaceInRow removedBlock present := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨index, hindex, rfl⟩
    change threeWiseRemovedRow removedBlock index ∈
      ⨆ missing, ⨆ (_ : missing ≠ present), removedBlock missing
    have hblock : threeWiseRemovedRow removedBlock index ∈ removedBlock index.1 :=
      (threeWiseRemovedBlockBasis removedBlock index.1 index.2).2
    have hinner : removedBlock index.1 ≤
        ⨆ (_ : index.1 ≠ present), removedBlock index.1 :=
      le_iSup (fun _ : index.1 ≠ present ↦ removedBlock index.1) hindex.symm
    have houter : (⨆ (_ : index.1 ≠ present), removedBlock index.1) ≤
        ⨆ missing, ⨆ (_ : missing ≠ present), removedBlock missing :=
      le_iSup (fun missing ↦ ⨆ (_ : missing ≠ present), removedBlock missing) index.1
    exact houter (hinner hblock)
  · refine iSup_le fun missing ↦ ?_
    refine iSup_le fun hmissing ↦ ?_
    rw [← submodule_span_subtype_basis_eq
      (removedBlock missing) (threeWiseRemovedBlockBasis removedBlock missing),
      Submodule.span_le]
    rintro _ ⟨index, rfl⟩
    exact Submodule.subset_span
      ⟨⟨missing, index⟩, hmissing.symm, rfl⟩

/-- The semantic `r(s)` index: complete H3 basis rows present in rowspace `s`. -/
abbrev ThreeWisePresentIndex {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) (present : Fin 4) :=
  { index : ThreeWiseRemovedBasisIndex removedBlock // present ≠ index.1 }

/-- Reindex `r(s)` by the three omitted-row blocks other than `s`. -/
def threeWisePresentIndexEquiv {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) (present : Fin 4) :
    ThreeWisePresentIndex removedBlock present ≃
      Σ missing : { missing : Fin 4 // missing ≠ present },
        Fin (threeWiseRemovedCount removedBlock missing) where
  toFun index := ⟨⟨index.1.1, index.2.symm⟩, index.1.2⟩
  invFun index := ⟨⟨index.1.1, index.2⟩, index.1.2.symm⟩
  left_inv index := by
    cases index
    rfl
  right_inv index := by
    cases index
    rfl

/-- The paper's row set `r(s)` has one coordinate for every block not omitted from `s`. -/
theorem card_threeWisePresentIndex {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) (present : Fin 4) :
    Fintype.card (ThreeWisePresentIndex removedBlock present) =
      ∑ missing : { missing : Fin 4 // missing ≠ present },
        threeWiseRemovedCount removedBlock missing := by
  rw [Fintype.card_congr (threeWisePresentIndexEquiv removedBlock present),
    Fintype.card_sigma]
  simp

/-- The complete H3 coordinates split into `r(s)` and the block omitted from `s`. -/
def threeWiseRemovedIndexEquivPresentSum {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) (present : Fin 4) :
    ThreeWiseRemovedBasisIndex removedBlock ≃
      ThreeWisePresentIndex removedBlock present ⊕
        Fin (threeWiseRemovedCount removedBlock present) where
  toFun index :=
    if hmissing : present = index.1 then
      Sum.inr (hmissing.symm ▸ index.2)
    else
      Sum.inl ⟨index, hmissing⟩
  invFun index :=
    match index with
    | Sum.inl presentIndex => presentIndex.1
    | Sum.inr omittedIndex => ⟨present, omittedIndex⟩
  left_inv index := by
    by_cases hmissing : present = index.1
    · subst present
      simp
    · simp [hmissing]
  right_inv index := by
    cases index with
    | inl presentIndex => simp [presentIndex.2]
    | inr omittedIndex => simp

/-- Cardinality form of `H3 = r(s) ⊎ omitted(s)`. -/
theorem card_threeWiseRemovedIndex_eq_present_add_omitted {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) (present : Fin 4) :
    Fintype.card (ThreeWiseRemovedBasisIndex removedBlock) =
      Fintype.card (ThreeWisePresentIndex removedBlock present) +
        threeWiseRemovedCount removedBlock present := by
  rw [Fintype.card_congr (threeWiseRemovedIndexEquivPresentSum removedBlock present),
    Fintype.card_sum, Fintype.card_fin]

end Grassmann.Pseudorandom.NormalForm
