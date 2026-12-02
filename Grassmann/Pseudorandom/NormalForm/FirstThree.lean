import Grassmann.Pseudorandom.ThreeRow.CanonicalBasis

/-!
# First-three rowspace preparation

Section 5.2 first applies the three-row normal form to
`rowspan(M₃) ∩ (rowspan(M₁) ⊔ rowspan(M₂))`, then completes that intersection
to all of `rowspan(M₃)` by adding the displayed `a` variables.  This file
records the complement and dimension-split part of that step.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Module

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/--
The part of the third rowspace that lies in the span of the first two
rowspaces in TR18-006 Section 5.2.
-/
def NormalForm.FirstThree.thirdRowInPairSpan
    (A B M3 : Submodule K E) : Submodule K E :=
  (A ⊔ B) ⊓ M3

/--
The part of the first rowspace that participates in the Section 5.2
three-row form with the third-row pair-span piece.

The complement of this core inside `A` is the paper's extra `y` tail in
form (18).
-/
def NormalForm.FirstThree.firstInteractiveCore
    (A B C : Submodule K E) : Submodule K E :=
  A ⊓ (B ⊔ C)

/--
The part of the second rowspace that participates in the Section 5.2
three-row form with the third-row pair-span piece.

The complement of this core inside `B` is the paper's extra `z` tail in
form (18).
-/
def NormalForm.FirstThree.secondInteractiveCore
    (A B C : Submodule K E) : Submodule K E :=
  B ⊓ (A ⊔ C)

/-- The Section 5.2 intersection piece is contained in the first-two rowspace span. -/
theorem NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan
    (A B M3 : Submodule K E) :
    NormalForm.FirstThree.thirdRowInPairSpan A B M3 ≤ A ⊔ B := by
  intro x hx
  exact hx.1

/-- The first interactive core is contained in the first rowspace. -/
theorem NormalForm.FirstThree.firstInteractiveCore_le
    (A B C : Submodule K E) :
    NormalForm.FirstThree.firstInteractiveCore A B C ≤ A := by
  exact inf_le_left

/-- The second interactive core is contained in the second rowspace. -/
theorem NormalForm.FirstThree.secondInteractiveCore_le
    (A B C : Submodule K E) :
    NormalForm.FirstThree.secondInteractiveCore A B C ≤ B := by
  exact inf_le_left

/--
The first interactive core is contained in the span of the second interactive
core and the third core.
-/
theorem NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
    {A B C : Submodule K E} :
    NormalForm.FirstThree.firstInteractiveCore A B C ≤
      NormalForm.FirstThree.secondInteractiveCore A B C ⊔ C := by
  intro x hx
  rcases Submodule.mem_sup.mp hx.2 with ⟨b, hbB, c, hcC, hbc⟩
  refine Submodule.mem_sup.mpr ⟨b, ?_, c, hcC, hbc⟩
  refine ⟨hbB, ?_⟩
  have hxA : x ∈ A := hx.1
  have hcAC : c ∈ A ⊔ C := (show C ≤ A ⊔ C from le_sup_right) hcC
  have hb_eq : b = x - c := by
    rw [← hbc]
    abel
  rw [hb_eq]
  exact (A ⊔ C).sub_mem ((show A ≤ A ⊔ C from le_sup_left) hxA) hcAC

/--
The second interactive core is contained in the span of the first interactive
core and the third core.
-/
theorem NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
    {A B C : Submodule K E} :
    NormalForm.FirstThree.secondInteractiveCore A B C ≤
      NormalForm.FirstThree.firstInteractiveCore A B C ⊔ C := by
  intro x hx
  rcases Submodule.mem_sup.mp hx.2 with ⟨a, haA, c, hcC, hac⟩
  refine Submodule.mem_sup.mpr ⟨a, ?_, c, hcC, hac⟩
  refine ⟨haA, ?_⟩
  have hxB : x ∈ B := hx.1
  have hcBC : c ∈ B ⊔ C := (show C ≤ B ⊔ C from le_sup_right) hcC
  have ha_eq : a = x - c := by
    rw [← hac]
    abel
  rw [ha_eq]
  exact (B ⊔ C).sub_mem ((show B ≤ B ⊔ C from le_sup_left) hxB) hcBC

/--
If the third core lies in `A ⊔ B`, then it lies in the span of the first and
second interactive cores.
-/
theorem NormalForm.FirstThree.third_le_firstCore_sup_secondCore
    {A B C : Submodule K E} (hC : C ≤ A ⊔ B) :
    C ≤ NormalForm.FirstThree.firstInteractiveCore A B C ⊔
      NormalForm.FirstThree.secondInteractiveCore A B C := by
  intro x hxC
  rcases Submodule.mem_sup.mp (hC hxC) with ⟨a, haA, b, hbB, hab⟩
  refine Submodule.mem_sup.mpr ⟨a, ?_, b, ?_, hab⟩
  · refine ⟨haA, ?_⟩
    have hbBC : b ∈ B ⊔ C := (show B ≤ B ⊔ C from le_sup_left) hbB
    have hxBC : x ∈ B ⊔ C := (show C ≤ B ⊔ C from le_sup_right) hxC
    have ha_eq : a = x - b := by
      rw [← hab]
      abel
    rw [ha_eq]
    exact (B ⊔ C).sub_mem hxBC hbBC
  · refine ⟨hbB, ?_⟩
    have haAC : a ∈ A ⊔ C := (show A ≤ A ⊔ C from le_sup_left) haA
    have hxAC : x ∈ A ⊔ C := (show C ≤ A ⊔ C from le_sup_right) hxC
    have hb_eq : b = x - a := by
      rw [← hab]
      abel
    rw [hb_eq]
    exact (A ⊔ C).sub_mem hxAC haAC

/--
Trivial triple intersection is inherited by the two interactive cores and the
third core.
-/
theorem NormalForm.FirstThree.interactiveCores_inf_third_eq_bot
    {A B C : Submodule K E} (hABC : A ⊓ B ⊓ C = ⊥) :
    NormalForm.FirstThree.firstInteractiveCore A B C ⊓
        NormalForm.FirstThree.secondInteractiveCore A B C ⊓ C =
      ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hxABC : x ∈ A ⊓ B ⊓ C :=
    ⟨⟨hx.1.1.1, hx.1.2.1⟩, hx.2⟩
  rw [hABC] at hxABC
  exact hxABC

/--
The interactive cores and the third core satisfy the exact hypotheses of the
Lemma 4.6 normal-form construction.
-/
theorem NormalForm.FirstThree.interactiveCores_normalForm_hypotheses
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    NormalForm.FirstThree.firstInteractiveCore A B C ≤
        NormalForm.FirstThree.secondInteractiveCore A B C ⊔ C ∧
      NormalForm.FirstThree.secondInteractiveCore A B C ≤
        NormalForm.FirstThree.firstInteractiveCore A B C ⊔ C ∧
        C ≤ NormalForm.FirstThree.firstInteractiveCore A B C ⊔
          NormalForm.FirstThree.secondInteractiveCore A B C ∧
          NormalForm.FirstThree.firstInteractiveCore A B C ⊓
              NormalForm.FirstThree.secondInteractiveCore A B C ⊓ C =
            ⊥ := by
  exact ⟨NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third,
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third,
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC,
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC⟩

/-- The paper's `y`-tail complement inside the first rowspace. -/
noncomputable def NormalForm.FirstThree.firstTailComplement
    (A B C : Submodule K E) : Submodule K E :=
  Classical.choose (exists_inf_complement_inside (B ⊔ C) A)

/-- The paper's `z`-tail complement inside the second rowspace. -/
noncomputable def NormalForm.FirstThree.secondTailComplement
    (A B C : Submodule K E) : Submodule K E :=
  Classical.choose (exists_inf_complement_inside (A ⊔ C) B)

/--
The first rowspace splits as its interactive core plus the independent
`y`-tail.
-/
theorem NormalForm.FirstThree.firstTailComplement_spec
    (A B C : Submodule K E) :
    NormalForm.FirstThree.firstTailComplement A B C ≤ A ∧
      Disjoint (NormalForm.FirstThree.firstInteractiveCore A B C)
        (NormalForm.FirstThree.firstTailComplement A B C) ∧
        NormalForm.FirstThree.firstInteractiveCore A B C ⊔
            NormalForm.FirstThree.firstTailComplement A B C =
          A := by
  dsimp [NormalForm.FirstThree.firstTailComplement]
  have h := Classical.choose_spec (exists_inf_complement_inside (B ⊔ C) A)
  exact ⟨h.1, by
      simpa [NormalForm.FirstThree.firstInteractiveCore, inf_comm] using h.2.1,
    by
      simpa [NormalForm.FirstThree.firstInteractiveCore, inf_comm] using h.2.2⟩

/--
The second rowspace splits as its interactive core plus the independent
`z`-tail.
-/
theorem NormalForm.FirstThree.secondTailComplement_spec
    (A B C : Submodule K E) :
    NormalForm.FirstThree.secondTailComplement A B C ≤ B ∧
      Disjoint (NormalForm.FirstThree.secondInteractiveCore A B C)
        (NormalForm.FirstThree.secondTailComplement A B C) ∧
        NormalForm.FirstThree.secondInteractiveCore A B C ⊔
            NormalForm.FirstThree.secondTailComplement A B C =
          B := by
  dsimp [NormalForm.FirstThree.secondTailComplement]
  have h := Classical.choose_spec (exists_inf_complement_inside (A ⊔ C) B)
  exact ⟨h.1, by
      simpa [NormalForm.FirstThree.secondInteractiveCore, inf_comm] using h.2.1,
    by
      simpa [NormalForm.FirstThree.secondInteractiveCore, inf_comm] using h.2.2⟩

/--
The first-row `y` tail is disjoint from the span of the second rowspace and
the third core.
-/
theorem NormalForm.FirstThree.firstTailComplement_disjoint_second_sup_third
    (A B C : Submodule K E) :
    Disjoint (B ⊔ C) (NormalForm.FirstThree.firstTailComplement A B C) := by
  rw [Submodule.disjoint_def]
  intro x hxBC hxY
  have hspec := NormalForm.FirstThree.firstTailComplement_spec A B C
  have hdis := hspec.2.1
  rw [Submodule.disjoint_def] at hdis
  exact hdis x ⟨hspec.1 hxY, hxBC⟩ hxY

/--
The second-row `z` tail is disjoint from the span of the first rowspace and
the third core.
-/
theorem NormalForm.FirstThree.secondTailComplement_disjoint_first_sup_third
    (A B C : Submodule K E) :
    Disjoint (A ⊔ C) (NormalForm.FirstThree.secondTailComplement A B C) := by
  rw [Submodule.disjoint_def]
  intro x hxAC hxZ
  have hspec := NormalForm.FirstThree.secondTailComplement_spec A B C
  have hdis := hspec.2.1
  rw [Submodule.disjoint_def] at hdis
  exact hdis x ⟨hspec.1 hxZ, hxAC⟩ hxZ

/-- The paper's `y` and `z` tail complements are mutually disjoint. -/
theorem NormalForm.FirstThree.tailComplements_disjoint
    (A B C : Submodule K E) :
    Disjoint (NormalForm.FirstThree.firstTailComplement A B C)
      (NormalForm.FirstThree.secondTailComplement A B C) := by
  have hfirst := NormalForm.FirstThree.firstTailComplement_disjoint_second_sup_third A B C
  have hZle : NormalForm.FirstThree.secondTailComplement A B C ≤ B ⊔ C := by
    intro x hx
    exact (show B ≤ B ⊔ C from le_sup_left)
      ((NormalForm.FirstThree.secondTailComplement_spec A B C).1 hx)
  exact (Disjoint.mono_left hZle hfirst).symm

/--
The two-tail span is disjoint from the interactive-core pair span.  This is
the Section 5.2 independence fact needed before adjoining the `y,z` tails to
the corrected Lemma 4.6 variable family.
-/
theorem NormalForm.FirstThree.interactiveCorePair_disjoint_tailSup
    (A B C : Submodule K E) :
    Disjoint
      (NormalForm.FirstThree.firstInteractiveCore A B C ⊔
        NormalForm.FirstThree.secondInteractiveCore A B C)
      (NormalForm.FirstThree.firstTailComplement A B C ⊔
        NormalForm.FirstThree.secondTailComplement A B C) := by
  rw [Submodule.disjoint_def]
  intro x hxCorePair hxTailPair
  have hYdis := NormalForm.FirstThree.firstTailComplement_disjoint_second_sup_third A B C
  have hZdis := NormalForm.FirstThree.secondTailComplement_disjoint_first_sup_third A B C
  rw [Submodule.disjoint_def] at hYdis hZdis
  rcases Submodule.mem_sup.mp hxCorePair with ⟨a, haAcore, b, hbBcore, hab⟩
  rcases Submodule.mem_sup.mp hxTailPair with ⟨y, hyY, z, hzZ, hyz⟩
  have hxBC : x ∈ B ⊔ C := by
    rw [← hab]
    exact (B ⊔ C).add_mem haAcore.2
      ((show B ≤ B ⊔ C from le_sup_left) hbBcore.1)
  have hzBC : z ∈ B ⊔ C :=
    (show B ≤ B ⊔ C from le_sup_left)
      ((NormalForm.FirstThree.secondTailComplement_spec A B C).1 hzZ)
  have hyBC : y ∈ B ⊔ C := by
    have hsub : x - z ∈ B ⊔ C := (B ⊔ C).sub_mem hxBC hzBC
    have hy_eq : y = x - z := by
      rw [← hyz]
      abel
    rwa [hy_eq]
  have hy0 : y = 0 := hYdis y hyBC hyY
  have hx_eq_z : x = z := by
    rw [← hyz, hy0]
    simp
  have hxAC : x ∈ A ⊔ C := by
    rw [← hab]
    exact (A ⊔ C).add_mem
      ((show A ≤ A ⊔ C from le_sup_left) haAcore.1)
      hbBcore.2
  have hzAC : z ∈ A ⊔ C := by
    rwa [← hx_eq_z]
  have hz0 : z = 0 := hZdis z hzAC hzZ
  rw [hx_eq_z, hz0]

/--
The first-two rowspace span decomposes as the span of the two interactive
cores plus the two independent tails.
-/
theorem NormalForm.FirstThree.pairSpan_eq_interactiveCores_sup_tailComplements
    (A B C : Submodule K E) :
    A ⊔ B =
      (NormalForm.FirstThree.firstInteractiveCore A B C ⊔
          NormalForm.FirstThree.secondInteractiveCore A B C) ⊔
        (NormalForm.FirstThree.firstTailComplement A B C ⊔
          NormalForm.FirstThree.secondTailComplement A B C) := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let Y := NormalForm.FirstThree.firstTailComplement A B C
  let Z := NormalForm.FirstThree.secondTailComplement A B C
  have hfirst := (NormalForm.FirstThree.firstTailComplement_spec A B C).2.2
  have hsecond := (NormalForm.FirstThree.secondTailComplement_spec A B C).2.2
  change A ⊔ B = (Acore ⊔ Bcore) ⊔ (Y ⊔ Z)
  calc
    A ⊔ B = (Acore ⊔ Y) ⊔ (Bcore ⊔ Z) := by rw [hfirst, hsecond]
    _ = (Acore ⊔ Bcore) ⊔ (Y ⊔ Z) := by ac_rfl

/--
The first row count splits into the interactive core plus the independent
`y`-tail.
-/
theorem NormalForm.FirstThree.firstTailComplement_finrank_eq
    [FiniteDimensional K E] (A B C : Submodule K E) :
    Module.finrank K A =
      Module.finrank K (NormalForm.FirstThree.firstInteractiveCore A B C) +
        Module.finrank K (NormalForm.FirstThree.firstTailComplement A B C) := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Y := NormalForm.FirstThree.firstTailComplement A B C
  have hspec := NormalForm.FirstThree.firstTailComplement_spec A B C
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Acore Y
  rw [hspec.2.1.eq_bot] at hdim
  simp at hdim
  rwa [hspec.2.2] at hdim

/--
The second row count splits into the interactive core plus the independent
`z`-tail.
-/
theorem NormalForm.FirstThree.secondTailComplement_finrank_eq
    [FiniteDimensional K E] (A B C : Submodule K E) :
    Module.finrank K B =
      Module.finrank K (NormalForm.FirstThree.secondInteractiveCore A B C) +
        Module.finrank K (NormalForm.FirstThree.secondTailComplement A B C) := by
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let Z := NormalForm.FirstThree.secondTailComplement A B C
  have hspec := NormalForm.FirstThree.secondTailComplement_spec A B C
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq Bcore Z
  rw [hspec.2.1.eq_bot] at hdim
  simp at hdim
  rwa [hspec.2.2] at hdim

/-- Index type for the Section 5.2 first-row `y` tail. -/
abbrev NormalForm.FirstThree.FirstTailIndex
    (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K (NormalForm.FirstThree.firstTailComplement A B C)

/-- Index type for the Section 5.2 second-row `z` tail. -/
abbrev NormalForm.FirstThree.SecondTailIndex
    (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K (NormalForm.FirstThree.secondTailComplement A B C)

/-- The chosen first-row `y` tail basis, viewed in the ambient space. -/
noncomputable def NormalForm.FirstThree.firstTailFamily
    (A B C : Submodule K E) :
    NormalForm.FirstThree.FirstTailIndex A B C → E :=
  fun i =>
    ((Basis.ofVectorSpace K (NormalForm.FirstThree.firstTailComplement A B C) i :
      NormalForm.FirstThree.firstTailComplement A B C) : E)

/-- The chosen second-row `z` tail basis, viewed in the ambient space. -/
noncomputable def NormalForm.FirstThree.secondTailFamily
    (A B C : Submodule K E) :
    NormalForm.FirstThree.SecondTailIndex A B C → E :=
  fun i =>
    ((Basis.ofVectorSpace K (NormalForm.FirstThree.secondTailComplement A B C) i :
      NormalForm.FirstThree.secondTailComplement A B C) : E)

/-- The first-row `y` tail family is linearly independent. -/
theorem NormalForm.FirstThree.firstTailFamily_linearIndependent
    (A B C : Submodule K E) :
    LinearIndependent K (NormalForm.FirstThree.firstTailFamily A B C) := by
  exact linearIndependent_submodule_basis_coe
    (NormalForm.FirstThree.firstTailComplement A B C)
    (Basis.ofVectorSpace K (NormalForm.FirstThree.firstTailComplement A B C))

/-- The first-row `y` tail family spans the first tail complement. -/
theorem NormalForm.FirstThree.firstTailFamily_span
    (A B C : Submodule K E) :
    Submodule.span K (Set.range (NormalForm.FirstThree.firstTailFamily A B C)) =
      NormalForm.FirstThree.firstTailComplement A B C := by
  exact span_submodule_basis_coe
    (NormalForm.FirstThree.firstTailComplement A B C)
    (Basis.ofVectorSpace K (NormalForm.FirstThree.firstTailComplement A B C))

/-- The second-row `z` tail family is linearly independent. -/
theorem NormalForm.FirstThree.secondTailFamily_linearIndependent
    (A B C : Submodule K E) :
    LinearIndependent K (NormalForm.FirstThree.secondTailFamily A B C) := by
  exact linearIndependent_submodule_basis_coe
    (NormalForm.FirstThree.secondTailComplement A B C)
    (Basis.ofVectorSpace K (NormalForm.FirstThree.secondTailComplement A B C))

/-- The second-row `z` tail family spans the second tail complement. -/
theorem NormalForm.FirstThree.secondTailFamily_span
    (A B C : Submodule K E) :
    Submodule.span K (Set.range (NormalForm.FirstThree.secondTailFamily A B C)) =
      NormalForm.FirstThree.secondTailComplement A B C := by
  exact span_submodule_basis_coe
    (NormalForm.FirstThree.secondTailComplement A B C)
    (Basis.ofVectorSpace K (NormalForm.FirstThree.secondTailComplement A B C))

/-- Index type for the combined Section 5.2 `y,z` tail family. -/
abbrev NormalForm.FirstThree.TailPairIndex
    (A B C : Submodule K E) : Type _ :=
  NormalForm.FirstThree.FirstTailIndex A B C ⊕
    NormalForm.FirstThree.SecondTailIndex A B C

/-- The combined Section 5.2 `y,z` tail family. -/
noncomputable def NormalForm.FirstThree.tailPairFamily
    (A B C : Submodule K E) :
    NormalForm.FirstThree.TailPairIndex A B C → E :=
  Sum.elim
    (NormalForm.FirstThree.firstTailFamily A B C)
    (NormalForm.FirstThree.secondTailFamily A B C)

/-- The combined `y,z` tail family is linearly independent. -/
theorem NormalForm.FirstThree.tailPairFamily_linearIndependent
    (A B C : Submodule K E) :
    LinearIndependent K (NormalForm.FirstThree.tailPairFamily A B C) := by
  let Y := NormalForm.FirstThree.firstTailComplement A B C
  let Z := NormalForm.FirstThree.secondTailComplement A B C
  let yBasis := Basis.ofVectorSpace K Y
  let zBasis := Basis.ofVectorSpace K Z
  have hdis := NormalForm.FirstThree.tailComplements_disjoint A B C
  have hraw :=
    submodulePairSum_rightNoise_linearIndependent
      (A := Y) (B := Z) hdis yBasis zBasis (fun _ => 0)
      yBasis.linearIndependent zBasis.linearIndependent
  change LinearIndependent K
    (Sum.elim (fun i => ((yBasis i : Y) : E))
      (fun j => ((zBasis j : Z) : E)))
  simp at hraw
  exact hraw

/-- The combined `y,z` tail family spans the two-tail subspace. -/
theorem NormalForm.FirstThree.tailPairFamily_span
    (A B C : Submodule K E) :
    Submodule.span K (Set.range (NormalForm.FirstThree.tailPairFamily A B C)) =
      NormalForm.FirstThree.firstTailComplement A B C ⊔
        NormalForm.FirstThree.secondTailComplement A B C := by
  let Y := NormalForm.FirstThree.firstTailComplement A B C
  let Z := NormalForm.FirstThree.secondTailComplement A B C
  let yBasis := Basis.ofVectorSpace K Y
  let zBasis := Basis.ofVectorSpace K Z
  have hraw :=
    submodulePairSum_rightNoise_span
      (A := Y) (B := Z) yBasis zBasis (fun _ => 0)
      (span_submodule_basis_coe Y yBasis)
      (span_submodule_basis_coe Z zBasis)
  change Submodule.span K
      (Set.range (Sum.elim (fun i => ((yBasis i : Y) : E))
        (fun j => ((zBasis j : Z) : E)))) =
    Y ⊔ Z
  simpa using hraw

/--
Index type for the Lemma 4.6 first-row basis applied to the Section 5.2
interactive cores.
-/
abbrev NormalForm.FirstThree.FirstCoreForm18Index
    (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K
      ↥(NormalForm.FirstThree.firstInteractiveCore A B C ⊓
        NormalForm.FirstThree.secondInteractiveCore A B C) ⊕
    (Basis.ofVectorSpaceIndex K
        (productFstRange
          (ThreeRowNormalForm.mixedComplement
            (NormalForm.FirstThree.firstInteractiveCore A B C)
            (NormalForm.FirstThree.secondInteractiveCore A B C) C)) ⊕
      Basis.ofVectorSpaceIndex K
        (productPureLeftCoord
          (quotientByInfThirdPairCoordinates
            (NormalForm.FirstThree.firstInteractiveCore A B C)
            (NormalForm.FirstThree.secondInteractiveCore A B C) C)))

/--
Index type for the Lemma 4.6 second-row basis applied to the Section 5.2
interactive cores.
-/
abbrev NormalForm.FirstThree.SecondCoreForm18Index
    (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K
      ↥(NormalForm.FirstThree.firstInteractiveCore A B C ⊓
        NormalForm.FirstThree.secondInteractiveCore A B C) ⊕
    (Basis.ofVectorSpaceIndex K
        (productFstRange
          (ThreeRowNormalForm.mixedComplement
            (NormalForm.FirstThree.firstInteractiveCore A B C)
            (NormalForm.FirstThree.secondInteractiveCore A B C) C)) ⊕
      Basis.ofVectorSpaceIndex K
        (productPureRightCoord
          (quotientByInfThirdPairCoordinates
            (NormalForm.FirstThree.firstInteractiveCore A B C)
            (NormalForm.FirstThree.secondInteractiveCore A B C) C)))

/--
Index type for the Lemma 4.6 third-row basis applied to the Section 5.2
interactive cores.
-/
abbrev NormalForm.FirstThree.ThirdCoreForm18Index
    (A B C : Submodule K E) : Type _ :=
  Basis.ofVectorSpaceIndex K
      (productFstRange
        (ThreeRowNormalForm.mixedComplement
          (NormalForm.FirstThree.firstInteractiveCore A B C)
          (NormalForm.FirstThree.secondInteractiveCore A B C) C)) ⊕
    (Basis.ofVectorSpaceIndex K
        (productPureLeftCoord
          (quotientByInfThirdPairCoordinates
            (NormalForm.FirstThree.firstInteractiveCore A B C)
            (NormalForm.FirstThree.secondInteractiveCore A B C) C)) ⊕
      Basis.ofVectorSpaceIndex K
        (productPureRightCoord
          (quotientByInfThirdPairCoordinates
            (NormalForm.FirstThree.firstInteractiveCore A B C)
            (NormalForm.FirstThree.secondInteractiveCore A B C) C)))

/-- First-row form-(18) family for the interactive core of `A`. -/
noncomputable def NormalForm.FirstThree.firstCoreForm18Family
    (A B C : Submodule K E) :
    NormalForm.FirstThree.FirstCoreForm18Index A B C → E :=
  fun s =>
    let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
    let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
    let hAcore : Acore ≤ Bcore ⊔ C :=
      NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
    ((ThreeRowNormalForm.firstRowBasis (A := Acore) (B := Bcore) (C := C)
      hAcore s : Acore) : E)

/-- Second-row form-(18) family for the interactive core of `B`. -/
noncomputable def NormalForm.FirstThree.secondCoreForm18Family
    (A B C : Submodule K E) :
    NormalForm.FirstThree.SecondCoreForm18Index A B C → E :=
  fun s =>
    let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
    let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
    let hBcore : Bcore ≤ Acore ⊔ C :=
      NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
    ((ThreeRowNormalForm.secondRowBasis (A := Acore) (B := Bcore) (C := C)
      hBcore s : Bcore) : E)

/-- Third-row form-(18) family for the Section 5.2 third core. -/
noncomputable def NormalForm.FirstThree.thirdCoreForm18Family
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    NormalForm.FirstThree.ThirdCoreForm18Index A B C → E :=
  fun s =>
    let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
    let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
    let hCcore : C ≤ Acore ⊔ Bcore :=
      NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC
    let hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
      NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC
    ((ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
      hCcore hABCcore s : C) : E)

/-- The first interactive-core form-(18) family is linearly independent. -/
theorem NormalForm.FirstThree.firstCoreForm18Family_linearIndependent
    (A B C : Submodule K E) :
    LinearIndependent K (NormalForm.FirstThree.firstCoreForm18Family A B C) := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hAcore : Acore ≤ Bcore ⊔ C :=
    NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
  exact linearIndependent_submodule_basis_coe Acore
    (ThreeRowNormalForm.firstRowBasis (A := Acore) (B := Bcore) (C := C) hAcore)

/-- The first interactive-core form-(18) family spans the first core. -/
theorem NormalForm.FirstThree.firstCoreForm18Family_span
    (A B C : Submodule K E) :
    Submodule.span K (Set.range (NormalForm.FirstThree.firstCoreForm18Family A B C)) =
      NormalForm.FirstThree.firstInteractiveCore A B C := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hAcore : Acore ≤ Bcore ⊔ C :=
    NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
  exact span_submodule_basis_coe Acore
    (ThreeRowNormalForm.firstRowBasis (A := Acore) (B := Bcore) (C := C) hAcore)

/-- The second interactive-core form-(18) family is linearly independent. -/
theorem NormalForm.FirstThree.secondCoreForm18Family_linearIndependent
    (A B C : Submodule K E) :
    LinearIndependent K (NormalForm.FirstThree.secondCoreForm18Family A B C) := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hBcore : Bcore ≤ Acore ⊔ C :=
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
  exact linearIndependent_submodule_basis_coe Bcore
    (ThreeRowNormalForm.secondRowBasis (A := Acore) (B := Bcore) (C := C) hBcore)

/-- The second interactive-core form-(18) family spans the second core. -/
theorem NormalForm.FirstThree.secondCoreForm18Family_span
    (A B C : Submodule K E) :
    Submodule.span K (Set.range (NormalForm.FirstThree.secondCoreForm18Family A B C)) =
      NormalForm.FirstThree.secondInteractiveCore A B C := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hBcore : Bcore ≤ Acore ⊔ C :=
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
  exact span_submodule_basis_coe Bcore
    (ThreeRowNormalForm.secondRowBasis (A := Acore) (B := Bcore) (C := C) hBcore)

/-- The third-core form-(18) family is linearly independent. -/
theorem NormalForm.FirstThree.thirdCoreForm18Family_linearIndependent
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    LinearIndependent K (NormalForm.FirstThree.thirdCoreForm18Family hC hABC) := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hCcore : C ≤ Acore ⊔ Bcore :=
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC
  let hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC
  exact linearIndependent_submodule_basis_coe C
    (ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
      hCcore hABCcore)

/-- The third-core form-(18) family spans the third core. -/
theorem NormalForm.FirstThree.thirdCoreForm18Family_span
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    Submodule.span K (Set.range (NormalForm.FirstThree.thirdCoreForm18Family hC hABC)) =
      C := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hCcore : C ≤ Acore ⊔ Bcore :=
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC
  let hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC
  exact span_submodule_basis_coe C
    (ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
      hCcore hABCcore)

/--
Index type for the first-row Section 5.2 form-(18) family obtained from the interactive core
and the independent `y` tail.
-/
abbrev NormalForm.FirstThree.CoreTailFirstRowForm18Index
    (A B C : Submodule K E) : Type _ :=
  NormalForm.FirstThree.FirstCoreForm18Index A B C ⊕
    NormalForm.FirstThree.FirstTailIndex A B C

/--
Index type for the second-row Section 5.2 form-(18) family obtained from the interactive core
and the independent `z` tail.
-/
abbrev NormalForm.FirstThree.CoreTailSecondRowForm18Index
    (A B C : Submodule K E) : Type _ :=
  NormalForm.FirstThree.SecondCoreForm18Index A B C ⊕
    NormalForm.FirstThree.SecondTailIndex A B C

/--
The first-row Section 5.2 form-(18) family in the core/tail split:
the Lemma 4.6 first-core basis followed by the paper's `y` tail.
-/
noncomputable def NormalForm.FirstThree.coreTailFirstRowForm18Family
    (A B C : Submodule K E) :
    NormalForm.FirstThree.CoreTailFirstRowForm18Index A B C → E :=
  Sum.elim
    (NormalForm.FirstThree.firstCoreForm18Family A B C)
    (NormalForm.FirstThree.firstTailFamily A B C)

/--
The second-row Section 5.2 form-(18) family in the core/tail split:
the Lemma 4.6 second-core basis followed by the paper's `z` tail.
-/
noncomputable def NormalForm.FirstThree.coreTailSecondRowForm18Family
    (A B C : Submodule K E) :
    NormalForm.FirstThree.CoreTailSecondRowForm18Index A B C → E :=
  Sum.elim
    (NormalForm.FirstThree.secondCoreForm18Family A B C)
    (NormalForm.FirstThree.secondTailFamily A B C)

/--
The core/tail first-row form-(18) family is linearly independent.
-/
theorem NormalForm.FirstThree.coreTailFirstRowForm18Family_linearIndependent
    (A B C : Submodule K E) :
    LinearIndependent K (NormalForm.FirstThree.coreTailFirstRowForm18Family A B C) := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let Y := NormalForm.FirstThree.firstTailComplement A B C
  let hAcore : Acore ≤ Bcore ⊔ C :=
    NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
  let coreBasis := ThreeRowNormalForm.firstRowBasis (A := Acore) (B := Bcore) (C := C)
    hAcore
  let tailBasis := Basis.ofVectorSpace K Y
  have hspec := NormalForm.FirstThree.firstTailComplement_spec A B C
  have hraw :=
    submodulePairSum_rightNoise_linearIndependent
      (A := Acore) (B := Y) hspec.2.1 coreBasis tailBasis (fun _ => 0)
      coreBasis.linearIndependent tailBasis.linearIndependent
  change LinearIndependent K
    (Sum.elim (fun i => ((coreBasis i : Acore) : E))
      (fun j => ((tailBasis j : Y) : E)))
  simp at hraw
  exact hraw

/--
The core/tail first-row form-(18) family spans the whole first rowspace.
-/
theorem NormalForm.FirstThree.coreTailFirstRowForm18Family_span
    (A B C : Submodule K E) :
    Submodule.span K
        (Set.range (NormalForm.FirstThree.coreTailFirstRowForm18Family A B C)) =
      A := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let Y := NormalForm.FirstThree.firstTailComplement A B C
  let hAcore : Acore ≤ Bcore ⊔ C :=
    NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
  let coreBasis := ThreeRowNormalForm.firstRowBasis (A := Acore) (B := Bcore) (C := C)
    hAcore
  let tailBasis := Basis.ofVectorSpace K Y
  have hspec := NormalForm.FirstThree.firstTailComplement_spec A B C
  have hraw :=
    submodulePairSum_rightNoise_span
      (A := Acore) (B := Y) coreBasis tailBasis (fun _ => 0)
      (span_submodule_basis_coe Acore coreBasis)
      (span_submodule_basis_coe Y tailBasis)
  rw [hspec.2.2] at hraw
  change Submodule.span K
      (Set.range (Sum.elim (fun i => ((coreBasis i : Acore) : E))
        (fun j => ((tailBasis j : Y) : E)))) =
    A
  simpa using hraw

/--
The core/tail second-row form-(18) family is linearly independent.
-/
theorem NormalForm.FirstThree.coreTailSecondRowForm18Family_linearIndependent
    (A B C : Submodule K E) :
    LinearIndependent K (NormalForm.FirstThree.coreTailSecondRowForm18Family A B C) := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let Z := NormalForm.FirstThree.secondTailComplement A B C
  let hBcore : Bcore ≤ Acore ⊔ C :=
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
  let coreBasis := ThreeRowNormalForm.secondRowBasis (A := Acore) (B := Bcore) (C := C)
    hBcore
  let tailBasis := Basis.ofVectorSpace K Z
  have hspec := NormalForm.FirstThree.secondTailComplement_spec A B C
  have hraw :=
    submodulePairSum_rightNoise_linearIndependent
      (A := Bcore) (B := Z) hspec.2.1 coreBasis tailBasis (fun _ => 0)
      coreBasis.linearIndependent tailBasis.linearIndependent
  change LinearIndependent K
    (Sum.elim (fun i => ((coreBasis i : Bcore) : E))
      (fun j => ((tailBasis j : Z) : E)))
  simp at hraw
  exact hraw

/--
The core/tail second-row form-(18) family spans the whole second rowspace.
-/
theorem NormalForm.FirstThree.coreTailSecondRowForm18Family_span
    (A B C : Submodule K E) :
    Submodule.span K
        (Set.range (NormalForm.FirstThree.coreTailSecondRowForm18Family A B C)) =
      B := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let Z := NormalForm.FirstThree.secondTailComplement A B C
  let hBcore : Bcore ≤ Acore ⊔ C :=
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
  let coreBasis := ThreeRowNormalForm.secondRowBasis (A := Acore) (B := Bcore) (C := C)
    hBcore
  let tailBasis := Basis.ofVectorSpace K Z
  have hspec := NormalForm.FirstThree.secondTailComplement_spec A B C
  have hraw :=
    submodulePairSum_rightNoise_span
      (A := Bcore) (B := Z) coreBasis tailBasis (fun _ => 0)
      (span_submodule_basis_coe Bcore coreBasis)
      (span_submodule_basis_coe Z tailBasis)
  rw [hspec.2.2] at hraw
  change Submodule.span K
      (Set.range (Sum.elim (fun i => ((coreBasis i : Bcore) : E))
        (fun j => ((tailBasis j : Z) : E)))) =
    B
  simpa using hraw

/--
Index type for the corrected Lemma 4.6 variables on the two interactive
cores from Section 5.2.
-/
abbrev NormalForm.FirstThree.CoreVariableIndex
    (A B C : Submodule K E) : Type _ :=
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  Basis.ofVectorSpaceIndex K ↥(Acore ⊓ Bcore) ⊕
    ((Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement Acore Bcore C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates Acore Bcore C))) ⊕
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement Acore Bcore C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates Acore Bcore C))))

/--
The corrected Lemma 4.6 variable family on the Section 5.2 interactive cores.
-/
noncomputable def NormalForm.FirstThree.coreVariableFamily
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    NormalForm.FirstThree.CoreVariableIndex A B C → E :=
  fun s =>
    let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
    let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
    let hAcore : Acore ≤ Bcore ⊔ C :=
      NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
    let hBcore : Bcore ≤ Acore ⊔ C :=
      NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
    let hCcore : C ≤ Acore ⊔ Bcore :=
      NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC
    let hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
      NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC
    ThreeRowNormalForm.correctedVariableFamily
      (A := Acore) (B := Bcore) (C := C) hAcore hBcore hCcore hABCcore s

/--
The corrected interactive-core variable family is linearly independent.
-/
theorem NormalForm.FirstThree.coreVariableFamily_linearIndependent
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    LinearIndependent K (NormalForm.FirstThree.coreVariableFamily hC hABC) := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hAcore : Acore ≤ Bcore ⊔ C :=
    NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
  let hBcore : Bcore ≤ Acore ⊔ C :=
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
  let hCcore : C ≤ Acore ⊔ Bcore :=
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC
  let hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC
  change LinearIndependent K
    (ThreeRowNormalForm.correctedVariableFamily (A := Acore) (B := Bcore) (C := C)
      hAcore hBcore hCcore hABCcore)
  exact ThreeRowNormalForm.correctedVariableFamily_linearIndependent
    (A := Acore) (B := Bcore) (C := C) hAcore hBcore hCcore hABCcore

/--
The corrected interactive-core variable family spans the two interactive
cores.
-/
theorem NormalForm.FirstThree.coreVariableFamily_span
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    Submodule.span K (Set.range (NormalForm.FirstThree.coreVariableFamily hC hABC)) =
      NormalForm.FirstThree.firstInteractiveCore A B C ⊔
        NormalForm.FirstThree.secondInteractiveCore A B C := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hAcore : Acore ≤ Bcore ⊔ C :=
    NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
  let hBcore : Bcore ≤ Acore ⊔ C :=
    NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
  let hCcore : C ≤ Acore ⊔ Bcore :=
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC
  let hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC
  change Submodule.span K (Set.range
      (ThreeRowNormalForm.correctedVariableFamily (A := Acore) (B := Bcore) (C := C)
        hAcore hBcore hCcore hABCcore)) = Acore ⊔ Bcore
  exact ThreeRowNormalForm.correctedVariableFamily_span
    (A := Acore) (B := Bcore) (C := C) hAcore hBcore hCcore hABCcore

/--
Index type for the full corrected Section 5.2 variable family in the
core/tail case: corrected interactive-core variables followed by the `y,z`
tails.
-/
abbrev NormalForm.FirstThree.CoreTailVariableIndex
    (A B C : Submodule K E) : Type _ :=
  NormalForm.FirstThree.CoreVariableIndex A B C ⊕
    NormalForm.FirstThree.TailPairIndex A B C

/--
The full corrected Section 5.2 variable family in the core/tail case.
-/
noncomputable def NormalForm.FirstThree.coreTailVariableFamily
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    NormalForm.FirstThree.CoreTailVariableIndex A B C → E :=
  Sum.elim
    (NormalForm.FirstThree.coreVariableFamily hC hABC)
    (NormalForm.FirstThree.tailPairFamily A B C)

/--
The full corrected Section 5.2 core/tail variable family is linearly
independent.
-/
theorem NormalForm.FirstThree.coreTailVariableFamily_linearIndependent
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    LinearIndependent K (NormalForm.FirstThree.coreTailVariableFamily hC hABC) := by
  have hcore := NormalForm.FirstThree.coreVariableFamily_linearIndependent hC hABC
  have htail := NormalForm.FirstThree.tailPairFamily_linearIndependent A B C
  have hdis :
      Disjoint
        (Submodule.span K (Set.range (NormalForm.FirstThree.coreVariableFamily hC hABC)))
        (Submodule.span K (Set.range (NormalForm.FirstThree.tailPairFamily A B C))) := by
    rw [NormalForm.FirstThree.coreVariableFamily_span hC hABC,
      NormalForm.FirstThree.tailPairFamily_span]
    exact NormalForm.FirstThree.interactiveCorePair_disjoint_tailSup A B C
  exact LinearIndependent.sum_type hcore htail hdis

/--
The full corrected Section 5.2 core/tail variable family spans the first-two
rowspace span.
-/
theorem NormalForm.FirstThree.coreTailVariableFamily_span
    {A B C : Submodule K E}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) :
    Submodule.span K (Set.range (NormalForm.FirstThree.coreTailVariableFamily hC hABC)) =
      A ⊔ B := by
  rw [NormalForm.FirstThree.coreTailVariableFamily, Set.Sum.elim_range, Submodule.span_union,
    NormalForm.FirstThree.coreVariableFamily_span hC hABC, NormalForm.FirstThree.tailPairFamily_span]
  exact (NormalForm.FirstThree.pairSpan_eq_interactiveCores_sup_tailComplements A B C).symm

/--
Index type for the full Section 5.2 core/tail variable family after adjoining
the `a` block completing the third rowspace.
-/
abbrev NormalForm.FirstThree.CoreTailFullVariableIndex
    (A B C : Submodule K E) (α : Type*) : Type _ :=
  α ⊕ NormalForm.FirstThree.CoreTailVariableIndex A B C

/--
The full Section 5.2 core/tail variable family after adjoining an `a` block.
-/
noncomputable def NormalForm.FirstThree.coreTailFullVariableFamily
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Basis α K U) :
    NormalForm.FirstThree.CoreTailFullVariableIndex A B C α → E :=
  Sum.elim
    (fun i : α => ((a i : U) : E))
    (NormalForm.FirstThree.coreTailVariableFamily hC hABC)

/--
The full Section 5.2 core/tail variable family remains linearly independent
after adjoining an `a` block disjoint from the first-two rowspace span.
-/
theorem NormalForm.FirstThree.coreTailFullVariableFamily_linearIndependent
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hdis : Disjoint (A ⊔ B) U) (a : Basis α K U) :
    LinearIndependent K
      (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a) := by
  have ha : LinearIndependent K (fun i : α => ((a i : U) : E)) :=
    linearIndependent_submodule_basis_coe U a
  have hvars := NormalForm.FirstThree.coreTailVariableFamily_linearIndependent hC hABC
  have hdisSpan :
      Disjoint
        (Submodule.span K (Set.range fun i : α => ((a i : U) : E)))
        (Submodule.span K
          (Set.range (NormalForm.FirstThree.coreTailVariableFamily hC hABC))) := by
    rw [span_submodule_basis_coe U a,
      NormalForm.FirstThree.coreTailVariableFamily_span hC hABC]
    exact hdis.symm
  exact LinearIndependent.sum_type ha hvars hdisSpan

/--
The full Section 5.2 core/tail variable family spans the `a` block plus the
first-two rowspace span.
-/
theorem NormalForm.FirstThree.coreTailFullVariableFamily_span_pairSup
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Basis α K U) :
    Submodule.span K
        (Set.range (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a)) =
      U ⊔ (A ⊔ B) := by
  rw [NormalForm.FirstThree.coreTailFullVariableFamily, Set.Sum.elim_range,
    Submodule.span_union, span_submodule_basis_coe U a,
    NormalForm.FirstThree.coreTailVariableFamily_span hC hABC]

/--
If the `a` block completes the third rowspace from the Section 5.2 core `C`,
then the full core/tail variable family spans the first-three-rowspace span.
-/
theorem NormalForm.FirstThree.coreTailFullVariableFamily_span_firstThree
    {A B C M3 U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hUsup : C ⊔ U = M3) (a : Basis α K U) :
    Submodule.span K
        (Set.range (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a)) =
      (A ⊔ B) ⊔ M3 := by
  rw [NormalForm.FirstThree.coreTailFullVariableFamily_span_pairSup hC hABC a]
  calc
    U ⊔ (A ⊔ B) = (A ⊔ B) ⊔ U := by rw [sup_comm]
    _ = ((A ⊔ B) ⊔ C) ⊔ U := by
          rw [show (A ⊔ B) ⊔ C = A ⊔ B from sup_of_le_left hC]
    _ = (A ⊔ B) ⊔ (C ⊔ U) := by rw [sup_assoc]
    _ = (A ⊔ B) ⊔ M3 := by rw [hUsup]


/--
The M₁ subset of the form-(18) full-variable index.

`NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U` unfolds to
`α ⊕ ((v ⊕ ((p ⊕ u) ⊕ (q ⊕ w))) ⊕ (y ⊕ z))`, where the named eq.(26) variables
are: `a = α`, `v = Acore ⊓ Bcore`, `p`/`q` the two mixed copies, `u`/`w` the two
pure copies, `y`/`z` the two tails.  The M₁ block of eq.(26) is `v, p, u, y`; the
non-M₁ form-(18) variables are exactly `a, q, w, z`.

This predicate is `True` precisely on `{v, p, u, y}` and `False` on `{a, q, w, z}`.
`Basis26.isFirstRowVariable` is defined through it; it is stated on the syntactic
`CoreTailFullVariableIndex` sum shape, so matching on it never whnf-reduces the
concrete quotient submodules.
-/
def NormalForm.FirstThree.coreTailFullVariableIsFirstRow
    {A B C : Submodule K E} {α : Type*} :
    NormalForm.FirstThree.CoreTailFullVariableIndex A B C α → Prop
  | Sum.inl _ => False                              -- a
  | Sum.inr (Sum.inl (Sum.inl _)) => True           -- v
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => True -- p, u
  | Sum.inr (Sum.inl (Sum.inr (Sum.inr _))) => False -- q, w
  | Sum.inr (Sum.inr (Sum.inl _)) => True           -- y
  | Sum.inr (Sum.inr (Sum.inr _)) => False          -- z

/--
The image of the core/tail full-variable family on the M₁ first-row index set
`{v, p, u, y}` decomposes as the range of the corrected first-row interactive-core
variable family together with the range of the `y`-tail family.

The `a` block (`Sum.inl`) and the `q, w, z` blocks are excluded by
`IsFirstRow`, leaving exactly the corrected first-core variables (`v, p, u`)
and the first tail (`y`).
-/
theorem NormalForm.FirstThree.coreTailFullVariableFamily_image_isFirstRow_eq
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Basis α K U) :
    NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a ''
        {s | NormalForm.FirstThree.coreTailFullVariableIsFirstRow s} =
      (Set.range fun x =>
          ((ThreeRowNormalForm.correctedFirstVariableFamily
              (A := NormalForm.FirstThree.firstInteractiveCore A B C)
              (B := NormalForm.FirstThree.secondInteractiveCore A B C) (C := C)
              NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
              NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
              (NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC)
              (NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC) x :
            NormalForm.FirstThree.firstInteractiveCore A B C) : E)) ∪
        Set.range (NormalForm.FirstThree.firstTailFamily A B C) := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union, Set.mem_range]
  constructor
  · rintro ⟨s, hs, rfl⟩
    match s, hs with
    | Sum.inr (Sum.inl (Sum.inl v)), _ =>
        exact Or.inl ⟨Sum.inl v, rfl⟩
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl pu))), _ =>
        exact Or.inl ⟨Sum.inr pu, rfl⟩
    | Sum.inr (Sum.inr (Sum.inl yi)), _ =>
        exact Or.inr ⟨yi, rfl⟩
  · rintro (⟨x, rfl⟩ | ⟨yi, rfl⟩)
    · cases x with
      | inl v => exact ⟨Sum.inr (Sum.inl (Sum.inl v)), trivial, rfl⟩
      | inr pu => exact ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inl pu))), trivial, rfl⟩
    · exact ⟨Sum.inr (Sum.inr (Sum.inl yi)), trivial, rfl⟩

/--
**§5.2 M₁ restriction span (generic core/tail form).**  The M₁ subset
`{v, p, u, y}` of the core/tail full-variable family spans exactly the first
rowspace `A`.
-/
theorem NormalForm.FirstThree.coreTailFullVariableFamily_image_isFirstRow_span
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Basis α K U) :
    Submodule.span K
        (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a ''
          {s | NormalForm.FirstThree.coreTailFullVariableIsFirstRow s}) = A := by
  rw [NormalForm.FirstThree.coreTailFullVariableFamily_image_isFirstRow_eq hC hABC a,
    Submodule.span_union,
    ThreeRowNormalForm.correctedFirstVariableFamily_span
      (A := NormalForm.FirstThree.firstInteractiveCore A B C)
      (B := NormalForm.FirstThree.secondInteractiveCore A B C) (C := C)
      NormalForm.FirstThree.firstInteractiveCore_le_secondCore_sup_third
      NormalForm.FirstThree.secondInteractiveCore_le_firstCore_sup_third
      (NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC)
      (NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC),
    NormalForm.FirstThree.firstTailFamily_span A B C]
  exact (NormalForm.FirstThree.firstTailComplement_spec A B C).2.2

/--
The M₃ third-row predicate on the concrete generated form-(18) index.

`NormalForm.FirstThree.CoreTailFullVariableIndex A B C α` unfolds to
`α ⊕ ((v ⊕ ((p ⊕ u) ⊕ (q ⊕ w))) ⊕ (y ⊕ z))`.  Per eq.(26),
`M₃x = g, r(3), a, p₁+q₁, …, pₙ+qₙ, u, w`; in the form-(18) basis (which has
separate `p` and `q` basis vectors) each row `p_j+q_j` is supported
on both `p_j` and `q_j`.  Hence the M₃ support block is `{a, p, q, u, w}` and
excludes `v, y, z`.

`NormalForm.FirstThree.coreTailFullVariableIsThirdRow` is `True` precisely on
`{a, p, q, u, w}` and `False` on `{v, y, z}`.
(Contrast `IsFirstRow`, which is `{v, p, u, y}` and excludes `a, q, w, z`.)
-/
def NormalForm.FirstThree.coreTailFullVariableIsThirdRow
    {A B C : Submodule K E} {α : Type*} :
    NormalForm.FirstThree.CoreTailFullVariableIndex A B C α → Prop
  | Sum.inl _ => True                               -- a
  | Sum.inr (Sum.inl (Sum.inl _)) => False          -- v
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => True -- p, u
  | Sum.inr (Sum.inl (Sum.inr (Sum.inr _))) => True -- q, w
  | Sum.inr (Sum.inr (Sum.inl _)) => False          -- y
  | Sum.inr (Sum.inr (Sum.inr _)) => False          -- z

/--
The M₂ second-row predicate on the generic core/tail full-variable index.

`NormalForm.FirstThree.CoreTailFullVariableIndex A B C α` unfolds to
`α ⊕ ((v ⊕ ((p ⊕ u) ⊕ (q ⊕ w))) ⊕ (y ⊕ z))`.  By the `A ↔ B` symmetry of the
§5.2 core/tail construction, the second row `B` is carried by the second
interactive core variables `{v, q, w}` (the shared core `v`, the second-core
mixed `q` and pure `w`) together with the second tail `z`.  Hence the M₂ support
block is `{v, q, w, z}` and excludes `a, p, u, y`.  (Contrast `IsFirstRow`
`{v, p, u, y}` and `IsThirdRow` `{a, p, q, u, w}`.)

This is the second-row sibling of `NormalForm.FirstThree.coreTailFullVariableIsFirstRow`
and `NormalForm.FirstThree.coreTailFullVariableIsThirdRow`, defined at the same generic
sum shape so matching on it never whnf-reduces the concrete quotient
submodules.
-/
def NormalForm.FirstThree.coreTailFullVariableIsSecondRow
    {A B C : Submodule K E} {α : Type*} :
    NormalForm.FirstThree.CoreTailFullVariableIndex A B C α → Prop
  | Sum.inl _ => False                               -- a
  | Sum.inr (Sum.inl (Sum.inl _)) => True            -- v
  | Sum.inr (Sum.inl (Sum.inr (Sum.inl _))) => False -- p, u
  | Sum.inr (Sum.inl (Sum.inr (Sum.inr _))) => True  -- q, w
  | Sum.inr (Sum.inr (Sum.inl _)) => False           -- y
  | Sum.inr (Sum.inr (Sum.inr _)) => True            -- z

/--
Index type for the Section 5.2 third-row core/tail family: an `a` complement
followed by the interactive-core third-row basis.
-/
abbrev NormalForm.FirstThree.CoreTailThirdRowForm18Index
    (A B C : Submodule K E) (α : Type*) : Type _ :=
  α ⊕ NormalForm.FirstThree.ThirdCoreForm18Index A B C

/--
The Section 5.2 third-row family aligned with the core/tail construction:
the `a` complement followed by the third-core Lemma 4.6 basis.
-/
noncomputable def NormalForm.FirstThree.coreTailThirdRowForm18Family
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Basis α K U) :
    NormalForm.FirstThree.CoreTailThirdRowForm18Index A B C α → E :=
  Sum.elim
    (fun i : α => ((a i : U) : E))
    (NormalForm.FirstThree.thirdCoreForm18Family hC hABC)

/--
The mixed block of the §5.2 third-row display is the diagonal sum of the two
full-variable mixed copies.  This is the local algebraic form of the paper's
`p_j + q_j` row in eq. (26).
-/
theorem NormalForm.FirstThree.coreTailThirdRowForm18Family_mixed_eq_fullVariable_add
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Basis α K U)
    (mi :
      Basis.ofVectorSpaceIndex K
        (productFstRange
          (ThreeRowNormalForm.mixedComplement
            (NormalForm.FirstThree.firstInteractiveCore A B C)
            (NormalForm.FirstThree.secondInteractiveCore A B C) C))) :
    NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a
        (Sum.inr (Sum.inl mi)) =
      NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a
          (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mi))))) +
        NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a
          (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mi))))) := by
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
  show ((ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
      hCcore hABCcore (Sum.inl mi) : C) : E) = _
  rw [ThreeRowNormalForm.thirdRowBasis_mixed_eq_correctedVariable_yMixed_add_zMixed
    hAcore hBcore hCcore hABCcore mi]
  rfl

/--
The Section 5.2 core/tail third-row family is linearly independent when the
`a` complement is disjoint from the third core.
-/
theorem NormalForm.FirstThree.coreTailThirdRowForm18Family_linearIndependent
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hUdis : Disjoint C U) (a : Basis α K U) :
    LinearIndependent K
      (NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a) := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hCcore : C ≤ Acore ⊔ Bcore :=
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC
  let hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC
  let thirdBasis := ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
    hCcore hABCcore
  have hraw :=
    submodulePairSum_rightNoise_linearIndependent
      (A := U) (B := C) hUdis.symm a thirdBasis (fun _ => 0)
      a.linearIndependent thirdBasis.linearIndependent
  change LinearIndependent K
    (Sum.elim (fun i : α => ((a i : U) : E))
      (fun t => ((thirdBasis t : C) : E)))
  simp at hraw
  exact hraw

/--
The Section 5.2 core/tail third-row family spans the `a` complement plus the
third core.
-/
theorem NormalForm.FirstThree.coreTailThirdRowForm18Family_span_coreSup
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Basis α K U) :
    Submodule.span K
        (Set.range (NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a)) =
      U ⊔ C := by
  let Acore := NormalForm.FirstThree.firstInteractiveCore A B C
  let Bcore := NormalForm.FirstThree.secondInteractiveCore A B C
  let hCcore : C ≤ Acore ⊔ Bcore :=
    NormalForm.FirstThree.third_le_firstCore_sup_secondCore hC
  let hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    NormalForm.FirstThree.interactiveCores_inf_third_eq_bot hABC
  let thirdBasis := ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
    hCcore hABCcore
  have hraw :=
    submodulePairSum_rightNoise_span
      (A := U) (B := C) a thirdBasis (fun _ => 0)
      (span_submodule_basis_coe U a)
      (span_submodule_basis_coe C thirdBasis)
  change Submodule.span K
      (Set.range (Sum.elim (fun i : α => ((a i : U) : E))
        (fun t => ((thirdBasis t : C) : E)))) =
    U ⊔ C
  simpa using hraw

/--
The Section 5.2 core/tail third-row family spans the whole third rowspace once
the `a` complement completes the third core.
-/
theorem NormalForm.FirstThree.coreTailThirdRowForm18Family_span
    {A B C M3 U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hUsup : C ⊔ U = M3) (a : Basis α K U) :
    Submodule.span K
        (Set.range (NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a)) =
      M3 := by
  rw [NormalForm.FirstThree.coreTailThirdRowForm18Family_span_coreSup hC hABC a]
  rw [sup_comm, hUsup]

/--
**§5.2 M₃ restriction span (generic core/tail form).**  The M₃
third-rowspace `M3` lies in the span of the image of the core/tail full-variable
family on the M₃ third-row index set `{a, p, q, u, w}`.

This is the `≤` (not `=`) half of the M₃ alignment: in the form-(18) basis the
`p` and `q` variables are separate basis vectors, so each `M₃` row `p_j+q_j` is
their sum and lands in `span{p, q}`; the pure third-row variables are literally
`u`, `w`; and the `a` block completes `M3` from the third core `C`.  (Span
equality fails: `p` alone escapes `M3`, lying in the first core.)

The proof rewrites `M3 = span(range coreTailThirdRowForm18Family)` and shows each
third-row family vector lies in the span of the full-variable family on `IsThirdRow`:
the mixed third-core vectors are `p_j+q_j` (the two mixed copies of
`ThreeRowNormalForm.correctedVariableFamily`, by
`NormalForm.FirstThree.coreTailThirdRowForm18Family_mixed_eq_fullVariable_add`), the pure
ones are `u`/`w` (by `ThreeRowNormalForm.thirdRowBasis_pureLeft_eq_correctedVariable_yPure`
and `ThreeRowNormalForm.thirdRowBasis_pureRight_eq_correctedVariable_zPure`), and the `a`
block is `IsThirdRow` directly.
-/
theorem NormalForm.FirstThree.coreTailFullVariableFamily_isThirdRow_span_ge
    {A B C M3 U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hUsup : C ⊔ U = M3) (a : Basis α K U) :
    M3 ≤
      Submodule.span K
        (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a ''
          {s | NormalForm.FirstThree.coreTailFullVariableIsThirdRow s}) := by
  -- `M3 = span(range CoreTailThirdRowForm18Family)`; reduce to range membership.
  rw [← NormalForm.FirstThree.coreTailThirdRowForm18Family_span hC hABC hUsup a,
    Submodule.span_le]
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
  -- Abbreviation: a single core/tail full-variable family vector at a given index.
  set fam := NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a with hfam
  -- Membership helper: the full-variable family vector at an `IsThirdRow` index
  -- is in the target span.
  have hmem : ∀ s : NormalForm.FirstThree.CoreTailFullVariableIndex A B C α,
      NormalForm.FirstThree.coreTailFullVariableIsThirdRow s → fam s ∈
        Submodule.span K
          (fam '' {s | NormalForm.FirstThree.coreTailFullVariableIsThirdRow s}) :=
    fun s hs => Submodule.subset_span ⟨s, hs, rfl⟩
  rintro x ⟨s, rfl⟩
  -- Express each `CoreTailThirdRowForm18Family` vector via `fam`.
  cases s with
  | inl i =>
    -- `a` block: literally `fam (Sum.inl i)`, which is `IsThirdRow`.
    have : NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a (Sum.inl i) =
        fam (Sum.inl i) := rfl
    rw [this]
    exact hmem (Sum.inl i) trivial
  | inr t =>
    cases t with
    | inl mi =>
      -- mixed `p_j + q_j`.
      have hval :
          NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a
              (Sum.inr (Sum.inl mi)) =
            fam (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mi))))) +
              fam (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mi))))) := by
        simpa [fam, hfam] using
          NormalForm.FirstThree.coreTailThirdRowForm18Family_mixed_eq_fullVariable_add
            hC hABC a mi
      rw [hval]
      exact Submodule.add_mem _
        (hmem (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mi))))) trivial)
        (hmem (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mi))))) trivial)
    | inr puv =>
      cases puv with
      | inl pl =>
        -- pure-left `u`.
        have hval :
            NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a
                (Sum.inr (Sum.inr (Sum.inl pl))) =
              fam (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr pl))))) := by
          show ((ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
              hCcore hABCcore (Sum.inr (Sum.inl pl)) : C) : E) = _
          rw [ThreeRowNormalForm.thirdRowBasis_pureLeft_eq_correctedVariable_yPure
            hAcore hBcore hCcore hABCcore pl]
          rfl
        rw [hval]
        exact hmem (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr pl))))) trivial
      | inr pr =>
        -- pure-right `w`.
        have hval :
            NormalForm.FirstThree.coreTailThirdRowForm18Family hC hABC a
                (Sum.inr (Sum.inr (Sum.inr pr))) =
              fam (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr pr))))) := by
          show ((ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
              hCcore hABCcore (Sum.inr (Sum.inr pr)) : C) : E) = _
          rw [ThreeRowNormalForm.thirdRowBasis_pureRight_eq_correctedVariable_zPure
            hAcore hBcore hCcore hABCcore pr]
          rfl
        rw [hval]
        exact hmem (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr pr))))) trivial

/--
**§5.2 M₂ shared-correction absorber.**  The interactive-core intersection
`Acore ⊓ Bcore` (which carries the shared `v` variables and the pure-right
shared correction) lies in the span of the core/tail full-variable family on the
M₂ second-row index set `{v, q, w, z}`.

This is the extra ingredient (absent in the M₁/M₃ proofs) needed for the second
row: the corrected variable family is chosen to make the third row clean, so the
second-row pure-right vector differs from its corrected variable by a
`pureRightSharedCorrection ∈ Acore ⊓ Bcore`.  That correction is spanned by the
shared `v` block of `fam`, which is itself `IsSecondRow`.
-/
theorem NormalForm.FirstThree.coreTailFullVariableFamily_interactiveCoreInf_le_isSecondRow_span
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Basis α K U) :
    NormalForm.FirstThree.firstInteractiveCore A B C ⊓
        NormalForm.FirstThree.secondInteractiveCore A B C ≤
      Submodule.span K
        (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a ''
          {s | NormalForm.FirstThree.coreTailFullVariableIsSecondRow s}) := by
  set Acore := NormalForm.FirstThree.firstInteractiveCore A B C with hAcoreDef
  set Bcore := NormalForm.FirstThree.secondInteractiveCore A B C with hBcoreDef
  set fam := NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a with hfam
  rw [← span_submodule_basis_coe (Acore ⊓ Bcore) (ThreeRowNormalForm.sharedBasis Acore Bcore),
    Submodule.span_le]
  rintro x ⟨si, rfl⟩
  -- `(ThreeRowNormalForm.sharedBasis Acore Bcore si : E) = fam (Sum.inr (Sum.inl (Sum.inl si)))`
  -- holds by `rfl`.
  exact Submodule.subset_span ⟨Sum.inr (Sum.inl (Sum.inl si)), trivial, rfl⟩

/--
**§5.2 M₂ restriction span (generic core/tail form).**  The M₂
second-rowspace `B` lies in the span of the image of the core/tail full-variable
family on the M₂ second-row index set `{v, q, w, z}`.

This is the second-row sibling of
`NormalForm.FirstThree.coreTailFullVariableFamily_isThirdRow_span_ge`.  It reduces via
`NormalForm.FirstThree.coreTailSecondRowForm18Family_span = B` and expresses each
second-row paper-basis vector through `fam`:
the shared `v` and mixed `z_head = q` are literal corrected variables,
while the pure-right `z_tail = w` equals its corrected variable minus the
`pureRightSharedCorrection ∈ Acore ⊓ Bcore`, which is absorbed by the shared `v`
block of `fam` (the M₂ correction-absorber lemma).  Unlike the M₃ proof there is
no `hUsup` hypothesis: `B` is independent of the `a`-completion `U`.
-/
theorem NormalForm.FirstThree.coreTailFullVariableFamily_isSecondRow_span_ge
    {A B C U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥) (a : Basis α K U) :
    B ≤
      Submodule.span K
        (NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a ''
          {s | NormalForm.FirstThree.coreTailFullVariableIsSecondRow s}) := by
  conv_lhs => rw [← NormalForm.FirstThree.coreTailSecondRowForm18Family_span A B C]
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
  set fam := NormalForm.FirstThree.coreTailFullVariableFamily hC hABC a with hfam
  have hmem : ∀ s : NormalForm.FirstThree.CoreTailFullVariableIndex A B C α,
      NormalForm.FirstThree.coreTailFullVariableIsSecondRow s → fam s ∈
        Submodule.span K
          (fam '' {s | NormalForm.FirstThree.coreTailFullVariableIsSecondRow s}) :=
    fun s hs => Submodule.subset_span ⟨s, hs, rfl⟩
  rintro x ⟨s, rfl⟩
  cases s with
  | inl core =>
    cases core with
    | inl si =>
      -- shared `v`.
      have hval :
          NormalForm.FirstThree.coreTailSecondRowForm18Family A B C (Sum.inl (Sum.inl si)) =
            fam (Sum.inr (Sum.inl (Sum.inl si))) := by
        show ((ThreeRowNormalForm.secondRowBasis (A := Acore) (B := Bcore) (C := C)
            hBcore (Sum.inl si) : Bcore) : E) = _
        rw [ThreeRowNormalForm.secondRowBasis_shared_eq_correctedVariable
          hAcore hBcore hCcore hABCcore si]
        rfl
      rw [hval]
      exact hmem (Sum.inr (Sum.inl (Sum.inl si))) trivial
    | inr mp =>
      cases mp with
      | inl mi =>
        -- mixed `z_head = q`.
        have hval :
            NormalForm.FirstThree.coreTailSecondRowForm18Family A B C
                (Sum.inl (Sum.inr (Sum.inl mi))) =
              fam (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mi))))) := by
          show ((ThreeRowNormalForm.secondRowBasis (A := Acore) (B := Bcore) (C := C)
              hBcore (Sum.inr (Sum.inl mi)) : Bcore) : E) = _
          rw [ThreeRowNormalForm.secondRowBasis_mixed_eq_correctedVariable_zMixed
            hAcore hBcore hCcore hABCcore mi]
          rfl
        rw [hval]
        exact hmem (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mi))))) trivial
      | inr pri =>
        -- pure-right `z_tail = w` (= corrected variable − pure-right shared correction).
        have hval :
            NormalForm.FirstThree.coreTailSecondRowForm18Family A B C
                (Sum.inl (Sum.inr (Sum.inr pri))) =
              fam (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr pri))))) -
                ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
                  hAcore hBcore hCcore hABCcore pri : ↥(Acore ⊓ Bcore)) : E) := by
          show ((ThreeRowNormalForm.secondRowBasis (A := Acore) (B := Bcore) (C := C)
              hBcore (Sum.inr (Sum.inr pri)) : Bcore) : E) = _
          rw [ThreeRowNormalForm.secondRowBasis_pureRight_eq_correctedVariable_sub_zPure
            hAcore hBcore hCcore hABCcore pri]
          rfl
        rw [hval]
        refine Submodule.sub_mem _
          (hmem (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr pri))))) trivial) ?_
        exact NormalForm.FirstThree.coreTailFullVariableFamily_interactiveCoreInf_le_isSecondRow_span
          hC hABC a
          (Submodule.coe_mem
            (ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
              hAcore hBcore hCcore hABCcore pri))
  | inr zi =>
    -- second tail `z`.
    have hval :
        NormalForm.FirstThree.coreTailSecondRowForm18Family A B C (Sum.inr zi) =
          fam (Sum.inr (Sum.inr (Sum.inr zi))) := rfl
    rw [hval]
    exact hmem (Sum.inr (Sum.inr (Sum.inr zi))) trivial

/--
If the first rowspace is contained in the span of the second and third
rowspaces, then replacing the third rowspace by its part inside `A ⊔ B`
preserves the containment needed for Lemma 4.6.
-/
theorem NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan
    {A B M3 : Submodule K E} (hA : A ≤ B ⊔ M3) :
    A ≤ B ⊔ NormalForm.FirstThree.thirdRowInPairSpan A B M3 := by
  intro x hxA
  rcases Submodule.mem_sup.mp (hA hxA) with ⟨b, hbB, m, hmM3, hx⟩
  refine Submodule.mem_sup.mpr ⟨b, hbB, m, ?_, hx⟩
  have hxAB : x ∈ A ⊔ B := (show A ≤ A ⊔ B from le_sup_left) hxA
  have hbAB : b ∈ A ⊔ B := (show B ≤ A ⊔ B from le_sup_right) hbB
  have hmAB : m ∈ A ⊔ B := by
    have hsub : x - b ∈ A ⊔ B := (A ⊔ B).sub_mem hxAB hbAB
    have hm_eq : m = x - b := by
      rw [← hx]
      abel
    rwa [hm_eq]
  exact ⟨hmAB, hmM3⟩

/--
If the second rowspace is contained in the span of the first and third
rowspaces, then replacing the third rowspace by its part inside `A ⊔ B`
preserves the corresponding Lemma 4.6 containment.
-/
theorem NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan
    {A B M3 : Submodule K E} (hB : B ≤ A ⊔ M3) :
    B ≤ A ⊔ NormalForm.FirstThree.thirdRowInPairSpan A B M3 := by
  intro x hxB
  rcases Submodule.mem_sup.mp (hB hxB) with ⟨a, haA, m, hmM3, hx⟩
  refine Submodule.mem_sup.mpr ⟨a, haA, m, ?_, hx⟩
  have hxAB : x ∈ A ⊔ B := (show B ≤ A ⊔ B from le_sup_right) hxB
  have haAB : a ∈ A ⊔ B := (show A ≤ A ⊔ B from le_sup_left) haA
  have hmAB : m ∈ A ⊔ B := by
    have hsub : x - a ∈ A ⊔ B := (A ⊔ B).sub_mem hxAB haAB
    have hm_eq : m = x - a := by
      rw [← hx]
      abel
    rwa [hm_eq]
  exact ⟨hmAB, hmM3⟩

/--
If `A`, `B`, and the full third rowspace have trivial triple intersection, then
the Section 5.2 intersection piece also has trivial triple intersection with
`A` and `B`.
-/
theorem NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot
    {A B M3 : Submodule K E} (hABC : A ⊓ B ⊓ M3 = ⊥) :
    A ⊓ B ⊓ NormalForm.FirstThree.thirdRowInPairSpan A B M3 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hxABC : x ∈ A ⊓ B ⊓ M3 := ⟨hx.1, hx.2.2⟩
  rw [hABC] at hxABC
  exact hxABC

/--
TR18-006 Section 5.2 hypotheses for applying the Lemma 4.6 normal form to
`A`, `B`, and `M3 ∩ (A ⊔ B)`.
-/
theorem NormalForm.FirstThree.thirdRowInPairSpan_normalForm_hypotheses
    {A B M3 : Submodule K E}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥) :
    A ≤ B ⊔ NormalForm.FirstThree.thirdRowInPairSpan A B M3 ∧
      B ≤ A ⊔ NormalForm.FirstThree.thirdRowInPairSpan A B M3 ∧
        NormalForm.FirstThree.thirdRowInPairSpan A B M3 ≤ A ⊔ B ∧
          A ⊓ B ⊓ NormalForm.FirstThree.thirdRowInPairSpan A B M3 = ⊥ := by
  exact ⟨NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan hA,
    NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan hB,
    NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3,
    NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC⟩

/--
Index type for the first-row Section 5.2 form-(18) family
`v, p, u, y`.
-/
abbrev NormalForm.FirstThree.FirstRowForm18Index (A B M3 : Submodule K E) : Type _ :=
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
    (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
      Basis.ofVectorSpaceIndex K
        (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))

/--
The first rowspace in the Section 5.2 form-(18) coordinates:
`Span(v, p, u, y)`.
-/
def NormalForm.FirstThree.firstRowForm18Family
    {A B M3 : Submodule K E} (hA : A ≤ B ⊔ M3) :
    NormalForm.FirstThree.FirstRowForm18Index A B M3 → E :=
  fun s =>
    let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
    let hA' : A ≤ B ⊔ C := NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan hA
    ((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA' s : A) : E)

/-- The first Section 5.2 form-(18) family is linearly independent. -/
theorem NormalForm.FirstThree.firstRowForm18Family_linearIndependent
    {A B M3 : Submodule K E} (hA : A ≤ B ⊔ M3) :
    LinearIndependent K (NormalForm.FirstThree.firstRowForm18Family hA) := by
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hA' : A ≤ B ⊔ C := NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan hA
  have hfamily :
      NormalForm.FirstThree.firstRowForm18Family hA =
        fun s => ↑((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA') s) := by
    funext s
    rfl
  rw [hfamily]
  exact ThreeRowNormalForm.firstRowBasis_linearIndependent (A := A) (B := B) (C := C) hA'

/-- The first Section 5.2 form-(18) family spans the first rowspace. -/
theorem NormalForm.FirstThree.firstRowForm18Family_span
    {A B M3 : Submodule K E} (hA : A ≤ B ⊔ M3) :
    Submodule.span K (Set.range (NormalForm.FirstThree.firstRowForm18Family hA)) = A := by
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hA' : A ≤ B ⊔ C := NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan hA
  change Submodule.span K
    (Set.range
      (fun s => ↑((ThreeRowNormalForm.firstRowBasis (A := A) (B := B) (C := C) hA') s))) = A
  exact ThreeRowNormalForm.firstRowBasis_span (A := A) (B := B) (C := C) hA'

/--
Index type for the second-row Section 5.2 form-(18) family
`v, q, w, z`.
-/
abbrev NormalForm.FirstThree.SecondRowForm18Index (A B M3 : Submodule K E) : Type _ :=
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  Basis.ofVectorSpaceIndex K ↥(A ⊓ B) ⊕
    (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
      Basis.ofVectorSpaceIndex K
        (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))

/--
The second rowspace in the Section 5.2 form-(18) coordinates:
`Span(v, q, w, z)`.
-/
def NormalForm.FirstThree.secondRowForm18Family
    {A B M3 : Submodule K E} (hB : B ≤ A ⊔ M3) :
    NormalForm.FirstThree.SecondRowForm18Index A B M3 → E :=
  fun s =>
    let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
    let hB' : B ≤ A ⊔ C := NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan hB
    ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB' s : B) : E)

/-- The second Section 5.2 form-(18) family is linearly independent. -/
theorem NormalForm.FirstThree.secondRowForm18Family_linearIndependent
    {A B M3 : Submodule K E} (hB : B ≤ A ⊔ M3) :
    LinearIndependent K (NormalForm.FirstThree.secondRowForm18Family hB) := by
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hB' : B ≤ A ⊔ C := NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan hB
  have hfamily :
      NormalForm.FirstThree.secondRowForm18Family hB =
        fun s => ↑((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB') s) := by
    funext s
    rfl
  rw [hfamily]
  exact ThreeRowNormalForm.secondRowBasis_linearIndependent (A := A) (B := B) (C := C) hB'

/-- The second Section 5.2 form-(18) family spans the second rowspace. -/
theorem NormalForm.FirstThree.secondRowForm18Family_span
    {A B M3 : Submodule K E} (hB : B ≤ A ⊔ M3) :
    Submodule.span K (Set.range (NormalForm.FirstThree.secondRowForm18Family hB)) = B := by
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hB' : B ≤ A ⊔ C := NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan hB
  change Submodule.span K
    (Set.range
      (fun s => ↑((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB') s))) = B
  exact ThreeRowNormalForm.secondRowBasis_span (A := A) (B := B) (C := C) hB'

/--
Index type for the corrected `v,p,u,y,q,w,z` variable family appearing in
TR18-006 Section 5.2, after applying Lemma 4.6 to
`M3 ∩ (A ⊔ B)`.
-/
abbrev NormalForm.FirstThree.Form18VariableIndex (A B M3 : Submodule K E) : Type _ :=
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  (Basis.ofVectorSpaceIndex K ↥(A ⊓ B)) ⊕
    ((Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C))) ⊕
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))))

/--
The corrected Section 5.2 form-(18) variables lie in the first-two rowspace
span.  This is the membership fact needed before adjoining the independent
`a` block from the third rowspace complement.
-/
theorem NormalForm.FirstThree.correctedVariableFamily_mem_pairSpan
    {A B M3 : Submodule K E}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥)
    (s : NormalForm.FirstThree.Form18VariableIndex A B M3) :
    let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
    ThreeRowNormalForm.correctedVariableFamily
        (A := A) (B := B) (C := C)
        (NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan hA)
        (NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan hB)
        (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3)
        (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC) s ∈
      A ⊔ B := by
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hA' : A ≤ B ⊔ C := NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan hA
  let hB' : B ≤ A ⊔ C := NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan hB
  let hC' : C ≤ A ⊔ B := NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3
  let hABC' : A ⊓ B ⊓ C = ⊥ :=
    NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC
  let variableAssoc :=
    Equiv.sumAssoc
      (Basis.ofVectorSpaceIndex K ↥(A ⊓ B))
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)))
      (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C)))
  cases hs : variableAssoc.symm s with
  | inl y =>
      have hmem :
          ((ThreeRowNormalForm.correctedFirstVariableFamily
            (A := A) (B := B) (C := C) hA' hB' hC' hABC' y : A) : E) ∈
            A ⊔ B :=
        (show A ≤ A ⊔ B from le_sup_left)
          (ThreeRowNormalForm.correctedFirstVariableFamily
            (A := A) (B := B) (C := C) hA' hB' hC' hABC' y).2
      simpa [ThreeRowNormalForm.correctedVariableFamily, variableAssoc, C, hs] using hmem
  | inr z =>
      cases z with
      | inl i =>
          have hmem :
              ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB'
                (Sum.inr (Sum.inl i)) : B) : E) ∈ A ⊔ B :=
            (show B ≤ A ⊔ B from le_sup_right)
              (ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB'
                (Sum.inr (Sum.inl i))).2
          simpa [ThreeRowNormalForm.correctedVariableFamily, variableAssoc, C, hs] using hmem
      | inr i =>
          have hmem :
              ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
                hA' hB' hC' hABC' i : ↥(A ⊓ B)) : E) +
                ((ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB'
                  (Sum.inr (Sum.inr i)) : B) : E) ∈ A ⊔ B :=
            (A ⊔ B).add_mem
              ((show A ≤ A ⊔ B from le_sup_left)
                (Submodule.mem_inf.mp
                  (ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
                    hA' hB' hC' hABC' i).2).1)
              ((show B ≤ A ⊔ B from le_sup_right)
                (ThreeRowNormalForm.secondRowBasis (A := A) (B := B) (C := C) hB'
                  (Sum.inr (Sum.inr i))).2)
          simpa [ThreeRowNormalForm.correctedVariableFamily, variableAssoc, C, hs] using hmem

/-- The corrected Section 5.2 form-(18) variable family as vectors of `A ⊔ B`. -/
def NormalForm.FirstThree.form18VariableFamily
    {A B M3 : Submodule K E}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥) :
    NormalForm.FirstThree.Form18VariableIndex A B M3 → ↥(A ⊔ B) :=
  fun s =>
    let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
    ⟨ThreeRowNormalForm.correctedVariableFamily
        (A := A) (B := B) (C := C)
        (NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan hA)
        (NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan hB)
        (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3)
        (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC) s,
      NormalForm.FirstThree.correctedVariableFamily_mem_pairSpan hA hB hABC s⟩

/-- The corrected Section 5.2 form-(18) variable family is linearly independent. -/
theorem NormalForm.FirstThree.form18VariableFamily_linearIndependent
    {A B M3 : Submodule K E}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥) :
    LinearIndependent K (NormalForm.FirstThree.form18VariableFamily hA hB hABC) := by
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hA' : A ≤ B ⊔ C := NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan hA
  let hB' : B ≤ A ⊔ C := NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan hB
  let hC' : C ≤ A ⊔ B := NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3
  let hABC' : A ⊓ B ⊓ C = ⊥ :=
    NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC
  have hambient :
      LinearIndependent K
        (fun s : NormalForm.FirstThree.Form18VariableIndex A B M3 =>
          ((NormalForm.FirstThree.form18VariableFamily hA hB hABC s : ↥(A ⊔ B)) : E)) := by
    simpa [NormalForm.FirstThree.form18VariableFamily, C, hA', hB', hC', hABC'] using
      ThreeRowNormalForm.correctedVariableFamily_linearIndependent
        (A := A) (B := B) (C := C) hA' hB' hC' hABC'
  exact LinearIndependent.of_comp (A ⊔ B).subtype hambient

/-- The corrected Section 5.2 form-(18) variable family spans `A ⊔ B`. -/
theorem NormalForm.FirstThree.form18VariableFamily_span
    {A B M3 : Submodule K E}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥) :
    Submodule.span K
        (Set.range fun s =>
          ((NormalForm.FirstThree.form18VariableFamily hA hB hABC s : ↥(A ⊔ B)) : E)) =
      A ⊔ B := by
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hA' : A ≤ B ⊔ C := NormalForm.FirstThree.first_le_second_sup_thirdRowInPairSpan hA
  let hB' : B ≤ A ⊔ C := NormalForm.FirstThree.second_le_first_sup_thirdRowInPairSpan hB
  let hC' : C ≤ A ⊔ B := NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3
  let hABC' : A ⊓ B ⊓ C = ⊥ :=
    NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC
  simpa [NormalForm.FirstThree.form18VariableFamily, C, hA', hB', hC', hABC'] using
    ThreeRowNormalForm.correctedVariableFamily_span
      (A := A) (B := B) (C := C) hA' hB' hC' hABC'

/--
The full Section 5.2 form-(18) variable family, with the `a` complement first
and the corrected Lemma 4.6 variables second, is linearly independent.
-/
theorem NormalForm.FirstThree.form18_withA_linearIndependent
    {A B M3 U : Submodule K E} {α : Type*}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥)
    (hdis : Disjoint (A ⊔ B) U) (a : α → U) (ha : LinearIndependent K a) :
    LinearIndependent K
      (Sum.elim
        (fun i : α => ((a i : U) : E))
        (fun s : NormalForm.FirstThree.Form18VariableIndex A B M3 =>
          ((NormalForm.FirstThree.form18VariableFamily hA hB hABC s : ↥(A ⊔ B)) : E))) := by
  have hvars := NormalForm.FirstThree.form18VariableFamily_linearIndependent hA hB hABC
  have hraw :=
    submodulePairSum_rightNoise_linearIndependent
      (A := U) (B := A ⊔ B) hdis.symm a
      (NormalForm.FirstThree.form18VariableFamily hA hB hABC)
      (fun _ => 0) ha hvars
  simpa using hraw

/--
The full Section 5.2 form-(18) variable family, with the `a` complement first
and all corrected Lemma 4.6 variables second.
-/
def NormalForm.FirstThree.fullVariableForm18Family
    {A B M3 U : Submodule K E} {α : Type*}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥)
    (a : α → U) :
    α ⊕ NormalForm.FirstThree.Form18VariableIndex A B M3 → E :=
  Sum.elim
    (fun i : α => ((a i : U) : E))
    (fun s : NormalForm.FirstThree.Form18VariableIndex A B M3 =>
      ((NormalForm.FirstThree.form18VariableFamily hA hB hABC s : ↥(A ⊔ B)) : E))

/-- The named full Section 5.2 form-(18) variable family is linearly independent. -/
theorem NormalForm.FirstThree.fullVariableForm18Family_linearIndependent
    {A B M3 U : Submodule K E} {α : Type*}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥)
    (hdis : Disjoint (A ⊔ B) U) (a : α → U) (ha : LinearIndependent K a) :
    LinearIndependent K (NormalForm.FirstThree.fullVariableForm18Family hA hB hABC a) := by
  simpa [NormalForm.FirstThree.fullVariableForm18Family] using
    NormalForm.FirstThree.form18_withA_linearIndependent hA hB hABC hdis a ha

/--
The full Section 5.2 form-(18) variable family spans the sum of the `a`
complement and the first-two-rowspace span.
-/
theorem NormalForm.FirstThree.fullVariableForm18Family_span_pairSup
    {A B M3 U : Submodule K E} {α : Type*}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥)
    (a : Basis α K U) :
    Submodule.span K
        (Set.range (NormalForm.FirstThree.fullVariableForm18Family hA hB hABC a)) =
      U ⊔ (A ⊔ B) := by
  have hraw :=
    submodulePairSum_rightNoise_span
      (A := U) (B := A ⊔ B)
      a (NormalForm.FirstThree.form18VariableFamily hA hB hABC) (fun _ => 0)
      (span_submodule_basis_coe U a)
      (NormalForm.FirstThree.form18VariableFamily_span hA hB hABC)
  simpa [NormalForm.FirstThree.fullVariableForm18Family] using hraw

/--
When the `a` complement completes the third rowspace, the full Section 5.2
form-(18) variable family spans the first-three-rowspace span.
-/
theorem NormalForm.FirstThree.fullVariableForm18Family_span_firstThree
    {A B M3 U : Submodule K E} {α : Type*}
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥)
    (hUsup : NormalForm.FirstThree.thirdRowInPairSpan A B M3 ⊔ U = M3)
    (a : Basis α K U) :
    Submodule.span K
        (Set.range (NormalForm.FirstThree.fullVariableForm18Family hA hB hABC a)) =
      (A ⊔ B) ⊔ M3 := by
  rw [NormalForm.FirstThree.fullVariableForm18Family_span_pairSup hA hB hABC a]
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  have hC : C ≤ A ⊔ B := NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3
  calc
    U ⊔ (A ⊔ B) = (A ⊔ B) ⊔ U := by rw [sup_comm]
    _ = ((A ⊔ B) ⊔ C) ⊔ U := by
          rw [show (A ⊔ B) ⊔ C = A ⊔ B from sup_of_le_left hC]
    _ = (A ⊔ B) ⊔ (C ⊔ U) := by rw [sup_assoc]
    _ = (A ⊔ B) ⊔ M3 := by rw [hUsup]

/--
Any complement to the Section 5.2 intersection piece inside the third rowspace
is disjoint from the whole first-two rowspace span.
-/
theorem NormalForm.FirstThree.disjoint_pairSpan_of_disjoint_thirdRowInPairSpan
    {A B M3 U : Submodule K E}
    (hUle : U ≤ M3) (hdis : Disjoint (NormalForm.FirstThree.thirdRowInPairSpan A B M3) U) :
    Disjoint (A ⊔ B) U := by
  rw [Submodule.disjoint_def] at hdis ⊢
  intro x hxAB hxU
  exact hdis x ⟨hxAB, hUle hxU⟩ hxU

/--
Index type for the Section 5.2 third-row form-(18) family: the `a` complement
variables followed by the Lemma 4.6 third-row variables
`p_j + q_j`, `u`, and `w`.
-/
abbrev NormalForm.FirstThree.ThirdRowForm18Index
    (A B M3 : Submodule K E) (α : Type*) : Type _ :=
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  α ⊕
    (Basis.ofVectorSpaceIndex K (productFstRange (ThreeRowNormalForm.mixedComplement A B C)) ⊕
      (Basis.ofVectorSpaceIndex K
          (productPureLeftCoord (quotientByInfThirdPairCoordinates A B C)) ⊕
        Basis.ofVectorSpaceIndex K
          (productPureRightCoord (quotientByInfThirdPairCoordinates A B C))))

/--
The Section 5.2 third-row form-(18) family in ambient coordinates.  It is the
complement block `a` followed by the canonical Lemma 4.6 basis of
`rowspan(M₃) ∩ (rowspan(M₁) ⊔ rowspan(M₂))`.
-/
def NormalForm.FirstThree.thirdRowForm18Family
    {A B M3 U : Submodule K E} {α : Type*}
    (hABC : A ⊓ B ⊓ M3 = ⊥) (a : Basis α K U) :
    NormalForm.FirstThree.ThirdRowForm18Index A B M3 α → E :=
  fun s =>
    let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
    let hC : C ≤ A ⊔ B := NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3
    let hABC' : A ⊓ B ⊓ C = ⊥ :=
      NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC
    Sum.elim
      (fun i : α => ((a i : U) : E))
      (fun t => ((ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C)
        hC hABC' t : C) : E)) s

/--
The Section 5.2 third-row form-(18) family is linearly independent when the
`a` block is chosen from a complement to
`rowspan(M₃) ∩ (rowspan(M₁) ⊔ rowspan(M₂))`.
-/
theorem NormalForm.FirstThree.thirdRowForm18Family_linearIndependent
    {A B M3 U : Submodule K E} {α : Type*}
    (hABC : A ⊓ B ⊓ M3 = ⊥)
    (hUdis : Disjoint (NormalForm.FirstThree.thirdRowInPairSpan A B M3) U)
    (a : Basis α K U) :
    LinearIndependent K (NormalForm.FirstThree.thirdRowForm18Family hABC a) := by
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hC : C ≤ A ⊔ B := NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3
  let hABC' : A ⊓ B ⊓ C = ⊥ :=
    NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC
  let thirdBasis := ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C)
    hC hABC'
  have hraw :=
    submodulePairSum_rightNoise_linearIndependent
      (A := U) (B := C) hUdis.symm a thirdBasis (fun _ => 0)
      a.linearIndependent thirdBasis.linearIndependent
  change LinearIndependent K
    (Sum.elim (fun i : α => ((a i : U) : E)) (fun j => ((thirdBasis j : C) : E)))
  simpa [zero_add] using hraw

/--
The Section 5.2 third-row form-(18) family spans all of `rowspan(M₃)` once the
`a` block spans a complement whose sum with the intersection piece is `M₃`.
-/
theorem NormalForm.FirstThree.thirdRowForm18Family_span
    {A B M3 U : Submodule K E} {α : Type*}
    (hABC : A ⊓ B ⊓ M3 = ⊥)
    (hUsup : NormalForm.FirstThree.thirdRowInPairSpan A B M3 ⊔ U = M3)
    (a : Basis α K U) :
    Submodule.span K
        (Set.range (NormalForm.FirstThree.thirdRowForm18Family hABC a)) =
      M3 := by
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hC : C ≤ A ⊔ B := NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3
  let hABC' : A ⊓ B ⊓ C = ⊥ :=
    NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC
  let thirdBasis := ThreeRowNormalForm.thirdRowBasis (A := A) (B := B) (C := C)
    hC hABC'
  have hspanU :
      Submodule.span K (Set.range fun i : α => ((a i : U) : E)) = U := by
    exact span_submodule_basis_coe U a
  have hspanC :
      Submodule.span K (Set.range fun t => ((thirdBasis t : C) : E)) = C := by
    exact ThreeRowNormalForm.thirdRowBasis_span (A := A) (B := B) (C := C) hC hABC'
  change Submodule.span K
      (Set.range (Sum.elim (fun i : α => ((a i : U) : E))
        (fun t => ((thirdBasis t : C) : E)))) = M3
  rw [Set.Sum.elim_range, Submodule.span_union, hspanU, hspanC]
  rw [sup_comm, hUsup]

/--
**TR18-006 Section 5.2: the `a`-block complement.**

The intersection `rowspan(M₃) ∩ (rowspan(M₁) ⊔ rowspan(M₂))` can be split off
inside `rowspan(M₃)`.  The complement is the paper's `a` block, and its
dimension accounts for the remaining rows of `M₃` beyond the part handled by
the Lemma 4.6/A.1 normal form.
-/
theorem NormalForm.FirstThree.exists_thirdRowComplement_with_finrank
    [FiniteDimensional K E]
    (A B M3 : Submodule K E) :
    ∃ U : Submodule K E,
      U ≤ M3 ∧
        Disjoint (NormalForm.FirstThree.thirdRowInPairSpan A B M3) U ∧
          Disjoint (A ⊔ B) U ∧
            NormalForm.FirstThree.thirdRowInPairSpan A B M3 ⊔ U = M3 ∧
              Module.finrank K M3 =
                Module.finrank K (NormalForm.FirstThree.thirdRowInPairSpan A B M3) +
                  Module.finrank K U := by
  rcases exists_inf_complement_inside (A ⊔ B) M3 with ⟨U, hUle, hUdis, hUsup⟩
  have hdisC : Disjoint (NormalForm.FirstThree.thirdRowInPairSpan A B M3) U := by
    simpa [NormalForm.FirstThree.thirdRowInPairSpan] using hUdis
  refine ⟨U, hUle, hdisC, ?_, ?_, ?_⟩
  · exact NormalForm.FirstThree.disjoint_pairSpan_of_disjoint_thirdRowInPairSpan hUle hdisC
  · simpa [NormalForm.FirstThree.thirdRowInPairSpan] using hUsup
  · let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
    have hdis : Disjoint C U := by
      simpa [C] using hdisC
    have hsup : C ⊔ U = M3 := by
      simpa [C, NormalForm.FirstThree.thirdRowInPairSpan] using hUsup
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq C U
    rw [hdis.eq_bot] at hdim
    simp at hdim
    rwa [hsup] at hdim

/--
**TR18-006 Section 5.2: the third-row form-(18) family.**

After splitting off the part of `rowspan(M₃)` already lying in
`rowspan(M₁) ⊔ rowspan(M₂)`, choose a basis for the complementary `a` block.
The resulting form-(18) third-row family is linearly independent and spans
all of `rowspan(M₃)`.
-/
theorem NormalForm.FirstThree.exists_thirdRowForm18Family
    [FiniteDimensional K E]
    (A B M3 : Submodule K E) (hABC : A ⊓ B ⊓ M3 = ⊥) :
    ∃ U : Submodule K E,
      U ≤ M3 ∧
        Disjoint (NormalForm.FirstThree.thirdRowInPairSpan A B M3) U ∧
          Disjoint (A ⊔ B) U ∧
            NormalForm.FirstThree.thirdRowInPairSpan A B M3 ⊔ U = M3 ∧
              LinearIndependent K
                (NormalForm.FirstThree.thirdRowForm18Family hABC (Basis.ofVectorSpace K U)) ∧
                Submodule.span K
                    (Set.range
                      (NormalForm.FirstThree.thirdRowForm18Family hABC
                        (Basis.ofVectorSpace K U))) =
                  M3 ∧
                  Module.finrank K M3 =
                    Module.finrank K (NormalForm.FirstThree.thirdRowInPairSpan A B M3) +
                      Module.finrank K U := by
  rcases NormalForm.FirstThree.exists_thirdRowComplement_with_finrank A B M3 with
    ⟨U, hUle, hUdis, hPairDis, hUsup, hfinrank⟩
  refine ⟨U, hUle, hUdis, hPairDis, hUsup, ?_, ?_, hfinrank⟩
  · exact NormalForm.FirstThree.thirdRowForm18Family_linearIndependent hABC hUdis
      (Basis.ofVectorSpace K U)
  · exact NormalForm.FirstThree.thirdRowForm18Family_span hABC hUsup
      (Basis.ofVectorSpace K U)

/--
**TR18-006 Section 5.2: the core/tail form-(18) families of the first three rows.**

Without assuming that the first two rowspaces are already contained in the span
of the other one and the third, split off the parts of the first two rowspaces
that interact with `rowspan(M₃) ∩ (rowspan(M₁) ⊔ rowspan(M₂))` and keep the
paper's `y,z` tails.  An `a` complement then completes the third rowspace.
-/
theorem NormalForm.FirstThree.exists_firstThreeCoreTailForm18Families
    [FiniteDimensional K E]
    (A B M3 : Submodule K E) (hABC : A ⊓ B ⊓ M3 = ⊥) :
    ∃ U : Submodule K E,
      let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
      U ≤ M3 ∧
        Disjoint C U ∧
          Disjoint (A ⊔ B) U ∧
            C ⊔ U = M3 ∧
              LinearIndependent K (NormalForm.FirstThree.coreTailFirstRowForm18Family A B C) ∧
                Submodule.span K
                    (Set.range (NormalForm.FirstThree.coreTailFirstRowForm18Family A B C)) =
                  A ∧
                  LinearIndependent K
                    (NormalForm.FirstThree.coreTailSecondRowForm18Family A B C) ∧
                    Submodule.span K
                        (Set.range
                          (NormalForm.FirstThree.coreTailSecondRowForm18Family A B C)) =
                      B ∧
                      LinearIndependent K
                        (NormalForm.FirstThree.coreTailThirdRowForm18Family
                          (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3)
                          (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC)
                          (Basis.ofVectorSpace K U)) ∧
                        Submodule.span K
                            (Set.range
                              (NormalForm.FirstThree.coreTailThirdRowForm18Family
                                (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3)
                                (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC)
                                (Basis.ofVectorSpace K U))) =
                          M3 ∧
                          LinearIndependent K
                            (NormalForm.FirstThree.coreTailFullVariableFamily
                              (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3)
                              (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC)
                              (Basis.ofVectorSpace K U)) ∧
                            Submodule.span K
                                (Set.range
                                  (NormalForm.FirstThree.coreTailFullVariableFamily
                                    (NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3)
                                    (NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC)
                                    (Basis.ofVectorSpace K U))) =
                              (A ⊔ B) ⊔ M3 ∧
                              Module.finrank K M3 =
                                Module.finrank K C + Module.finrank K U := by
  rcases NormalForm.FirstThree.exists_thirdRowComplement_with_finrank A B M3 with
    ⟨U, hUle, hUdis, hPairDis, hUsup, hfinrank⟩
  let C := NormalForm.FirstThree.thirdRowInPairSpan A B M3
  let hC : C ≤ A ⊔ B := NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan A B M3
  let hABC' : A ⊓ B ⊓ C = ⊥ :=
    NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot hABC
  refine ⟨U, hUle, hUdis, hPairDis, hUsup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hfinrank⟩
  · exact NormalForm.FirstThree.coreTailFirstRowForm18Family_linearIndependent A B C
  · exact NormalForm.FirstThree.coreTailFirstRowForm18Family_span A B C
  · exact NormalForm.FirstThree.coreTailSecondRowForm18Family_linearIndependent A B C
  · exact NormalForm.FirstThree.coreTailSecondRowForm18Family_span A B C
  · exact NormalForm.FirstThree.coreTailThirdRowForm18Family_linearIndependent hC hABC' hUdis
      (Basis.ofVectorSpace K U)
  · exact NormalForm.FirstThree.coreTailThirdRowForm18Family_span hC hABC' hUsup
      (Basis.ofVectorSpace K U)
  · exact NormalForm.FirstThree.coreTailFullVariableFamily_linearIndependent hC hABC' hPairDis
      (Basis.ofVectorSpace K U)
  · exact NormalForm.FirstThree.coreTailFullVariableFamily_span_firstThree hC hABC' hUsup
      (Basis.ofVectorSpace K U)

/--
**TR18-006 Section 5.2: the form-(18) families of the first three rows.**

Under the first-three no-fresh containments and trivial triple intersection,
there is an `a` complement for the third rowspace such that the canonical
form-(18) families span the first, second, and third rowspaces, and the full
displayed variable family is linearly independent.
-/
theorem NormalForm.FirstThree.exists_firstThreeForm18Families
    [FiniteDimensional K E]
    (A B M3 : Submodule K E)
    (hA : A ≤ B ⊔ M3) (hB : B ≤ A ⊔ M3) (hABC : A ⊓ B ⊓ M3 = ⊥) :
    ∃ U : Submodule K E,
      U ≤ M3 ∧
        Disjoint (NormalForm.FirstThree.thirdRowInPairSpan A B M3) U ∧
          Disjoint (A ⊔ B) U ∧
            NormalForm.FirstThree.thirdRowInPairSpan A B M3 ⊔ U = M3 ∧
              LinearIndependent K (NormalForm.FirstThree.firstRowForm18Family hA) ∧
                Submodule.span K
                    (Set.range (NormalForm.FirstThree.firstRowForm18Family hA)) =
                  A ∧
                  LinearIndependent K (NormalForm.FirstThree.secondRowForm18Family hB) ∧
                    Submodule.span K
                        (Set.range (NormalForm.FirstThree.secondRowForm18Family hB)) =
                      B ∧
                      LinearIndependent K
                        (NormalForm.FirstThree.thirdRowForm18Family hABC
                          (Basis.ofVectorSpace K U)) ∧
                        Submodule.span K
                            (Set.range
                              (NormalForm.FirstThree.thirdRowForm18Family hABC
                                (Basis.ofVectorSpace K U))) =
                          M3 ∧
                          LinearIndependent K
                            (NormalForm.FirstThree.fullVariableForm18Family hA hB hABC
                              (Basis.ofVectorSpace K U)) ∧
                            Submodule.span K
                                (Set.range
                                  (NormalForm.FirstThree.fullVariableForm18Family hA hB hABC
                                    (Basis.ofVectorSpace K U))) =
                              (A ⊔ B) ⊔ M3 ∧
                              Module.finrank K M3 =
                                Module.finrank K
                                    (NormalForm.FirstThree.thirdRowInPairSpan A B M3) +
                                  Module.finrank K U := by
  rcases NormalForm.FirstThree.exists_thirdRowForm18Family A B M3 hABC with
    ⟨U, hUle, hUdis, hPairDis, hUsup, hThirdLI, hThirdSpan, hfinrank⟩
  refine ⟨U, hUle, hUdis, hPairDis, hUsup, ?_, ?_, ?_, ?_, hThirdLI,
    hThirdSpan, ?_, ?_, hfinrank⟩
  · exact NormalForm.FirstThree.firstRowForm18Family_linearIndependent hA
  · exact NormalForm.FirstThree.firstRowForm18Family_span hA
  · exact NormalForm.FirstThree.secondRowForm18Family_linearIndependent hB
  · exact NormalForm.FirstThree.secondRowForm18Family_span hB
  · exact NormalForm.FirstThree.fullVariableForm18Family_linearIndependent hA hB hABC
      hPairDis (Basis.ofVectorSpace K U) (Basis.ofVectorSpace K U).linearIndependent
  · exact NormalForm.FirstThree.fullVariableForm18Family_span_firstThree hA hB hABC
      hUsup (Basis.ofVectorSpace K U)

end Grassmann.Pseudorandom
