import Grassmann.Pseudorandom.NormalForm.RowFamilyAssembly

/-!
# The fourth-row `a`-projection

This file belongs to the formalization of §5.3 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). It identifies the `a`-projection of
the fourth row-space with the full `a`-coordinate space (`threeWayAImage W = ⊤`), gives its basis
indexed by the form-(18) `a`-pivots, and proves the coefficient-spanning lemmas for a linearly
independent family that are used for the three §5.3 block surjectivities.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-! ## §5.3 fourth-row `a`-projection identification

`NormalForm.BlockBridge.exists_sigmaPartition` produces the Appendix
A.2 `Σ`-partition of the form-(18) `a`-pivot index `ρ` from a
`Module.Basis ρ F2 (threeWayAImage W)` of the fourth row-space's `a`-projection
indexed by `ρ`.  For the fourth row-space
`NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule` we take `ρ` to be the
form-(18) `a`-pivot index `Basis.ofVectorSpaceIndex F2 U` (the `a`-coordinate basis index of
the §5.2 form-(18) construction).

This identification is the paper's §5.3 observation: *"`Σ₁ ∪ Σ₂ ∪ Σ₃ ∪ Σ₄` (disjointly) cover
all `a`-variables"*, a *"consequence of `A ⊆ Y ⊕ Z ⊕ W`"*.  In the `a`-projection (quotient by
`Y, Z`) that inclusion says the `a`-projection of `W` is surjective onto the full
`a`-coordinate space, i.e. `threeWayAImage W = ⊤`.  Given this, the basis is
the standard `Finsupp.basisSingleOne` of the `a`-coordinate space transported across
`LinearEquiv.ofTop`.
-/

/--
**§5.3 `A ⊆ Y ⊕ Z ⊕ W`.**

In the §5.3 quotient (where `v = p = u = q = w = 0`) the first-three triple
quotient rowspaces become `A = Span(a) = U`, `Y = Q₀`, `Z = Q₁`, and
`W = Q₃`, the fourth row.  The paper's inclusion `A ⊆ Y ⊕ Z ⊕ W` is then exactly
`U ≤ Q₀ ⊔ Q₁ ⊔ Q₃`: it is the §5.1 normalization clause `Q₂ ≤ Q₀ ⊔ Q₁ ⊔ Q₃`
(third row contained in the span of the other three) restricted to the `a`
complement `U ≤ Q₂`.

This is the row-space form of the paper's "consequence of `A ⊆ Y ⊕ Z ⊕ W`",
derived from `hnormal` through
`NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh` and the
`a`-complement choice `hUsup`.
-/
theorem NormalForm.Assembly.generatedFactor_aComplement_le_otherThree
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    U ≤ NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊔
            NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 := by
  have hQ2 :=
    (NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_noFresh A hnormal).2.2.1
  have hUle :
      U ≤ NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
    rw [← hUsup]; exact le_sup_right
  exact le_trans hUle hQ2

/-! ### §5.3 coefficient-spanning transport lemmas

The three §5.3 block surjectivities share one mechanism: a
linearly independent family `f : J → E` (the §5.2 form-(18) full-variable family)
is a basis of its span `S`; a block injection `g : κ → J` selects a coordinate
block; the complementary part of the family spans a submodule `P`; and the block
vectors `f (g k)` lie in `P ⊔ W` for the fourth row-space `W`.  From these data every block
coordinate pattern `x : κ →₀ F2` is the `g`-block of the `repr` of some `W ∩ S` vector.  The
lemmas below prove this once; it is applied three times. -/

/-- The span-basis sends an index to the corresponding family vector. -/
theorem linearIndependentSpanBasis_coe_apply
    {F M J : Type*} [Field F] [AddCommGroup M] [Module F M]
    (f : J → M) (hf : LinearIndependent F f) (j : J) :
    ((linearIndependentSpanBasis f hf j : Submodule.span F (Set.range f)) : M) = f j := by
  simp [linearIndependentSpanBasis, Module.Basis.mk_apply]

/-- `repr` of the span-basis at a family vector is the standard single. -/
theorem linearIndependentSpanBasis_repr_self
    {F M J : Type*} [Field F] [AddCommGroup M] [Module F M]
    (f : J → M) (hf : LinearIndependent F f) (j : J)
    (hmem : f j ∈ Submodule.span F (Set.range f)) :
    (linearIndependentSpanBasis f hf).repr ⟨f j, hmem⟩ = Finsupp.single j 1 := by
  have hval : (⟨f j, hmem⟩ : Submodule.span F (Set.range f)) =
      linearIndependentSpanBasis f hf j := by
    apply Subtype.ext
    rw [linearIndependentSpanBasis_coe_apply]
  rw [hval, Module.Basis.repr_self]

/--
Single-block transport: a block vector `f (g k)`, lying in `P ⊔ W` with the
complementary span `P` invisible to the `g`-coordinates, produces a `W ∩ S`
vector whose `g`-coordinate `repr` is the single `δ_{g k}`.
-/
theorem linearIndependentSpanBasis_block_single
    {F M J κ : Type*} [Field F] [AddCommGroup M] [Module F M]
    (f : J → M) (hf : LinearIndependent F f) (g : κ → J)
    (W P : Submodule F M)
    (hPsub : P ≤ Submodule.span F (Set.range f))
    (hPzero : ∀ p, ∀ hp : p ∈ Submodule.span F (Set.range f),
      p ∈ P → ∀ k : κ, (linearIndependentSpanBasis f hf).repr ⟨p, hp⟩ (g k) = 0)
    (hblk : ∀ k, f (g k) ∈ P ⊔ W) (k : κ) :
    ∃ c ∈ (W.comap (Submodule.span F (Set.range f)).subtype).map
        (linearIndependentSpanBasis f hf).repr.toLinearMap,
      ∀ k' : κ, c (g k') = (Finsupp.single (g k) (1 : F)) (g k') := by
  classical
  set S := Submodule.span F (Set.range f) with hS
  set b := linearIndependentSpanBasis f hf with hb
  obtain ⟨p, hpP, w, hwW, hpw⟩ := Submodule.mem_sup.mp (hblk k)
  -- the family vector lies in its own span
  have hfgk : f (g k) ∈ S := Submodule.subset_span ⟨g k, rfl⟩
  have hpS : p ∈ S := hPsub hpP
  have hwS : w ∈ S := by
    have : w = f (g k) - p := by rw [← hpw]; abel
    rw [this]; exact S.sub_mem hfgk hpS
  refine ⟨b.repr ⟨w, hwS⟩, ⟨⟨w, hwS⟩, hwW, rfl⟩, ?_⟩
  intro k'
  -- decompose w = f (g k) - p inside S
  have hwsub : (⟨w, hwS⟩ : S) = ⟨f (g k), hfgk⟩ - ⟨p, hpS⟩ := by
    apply Subtype.ext; simp only [AddSubgroupClass.coe_sub]; rw [← hpw]; abel
  rw [hwsub, map_sub, Finsupp.sub_apply,
    linearIndependentSpanBasis_repr_self f hf (g k) hfgk,
    hPzero p hpS hpP k', sub_zero]

/--
The `g`-coordinate of `repr` vanishes on the complementary span: if `p` lies in
the span of the complementary family vectors `f ∘ ι` whose indices avoid `range g`,
then every `g`-coordinate of `repr ⟨p, ·⟩` is zero.
-/
theorem linearIndependentSpanBasis_repr_block_eq_zero
    {F M J κ κ' : Type*} [Field F] [AddCommGroup M] [Module F M]
    (f : J → M) (hf : LinearIndependent F f) (g : κ → J) (ι : κ' → J)
    (hdisj : ∀ k k', g k ≠ ι k')
    (p : M) (hp : p ∈ Submodule.span F (Set.range f))
    (hpι : p ∈ Submodule.span F (Set.range (f ∘ ι))) (k : κ) :
    (linearIndependentSpanBasis f hf).repr ⟨p, hp⟩ (g k) = 0 := by
  classical
  set S := Submodule.span F (Set.range f) with hS
  set b := linearIndependentSpanBasis f hf with hb
  -- `⟨p, hp⟩` lies in the `S`-span of `b '' (range ι)`
  have hmem : (⟨p, hp⟩ : S) ∈ Submodule.span F ((b : J → S) '' Set.range ι) := by
    have hpush :
        (Submodule.span F ((b : J → S) '' Set.range ι)).map S.subtype =
          Submodule.span F (Set.range (f ∘ ι)) := by
      rw [Submodule.map_span]
      congr 1
      ext m
      constructor
      · rintro ⟨-, ⟨-, ⟨k', rfl⟩, rfl⟩, rfl⟩
        exact ⟨k', by simp [hb, linearIndependentSpanBasis_coe_apply, Function.comp]⟩
      · rintro ⟨k', rfl⟩
        refine ⟨b (ι k'), Set.mem_image_of_mem _ (Set.mem_range_self k'), ?_⟩
        simp [hb, linearIndependentSpanBasis_coe_apply, Function.comp]
    have hpmap : p ∈ (Submodule.span F ((b : J → S) '' Set.range ι)).map S.subtype := by
      rw [hpush]; exact hpι
    rcases hpmap with ⟨q, hq, hqp⟩
    have : q = (⟨p, hp⟩ : S) := Subtype.ext hqp
    rwa [this] at hq
  have hsupp := Module.Basis.repr_support_subset_of_mem_span b (Set.range ι) hmem
  by_contra hne
  have hmemsupp : g k ∈ (b.repr ⟨p, hp⟩).support := Finsupp.mem_support_iff.mpr hne
  obtain ⟨k', hk'⟩ := hsupp hmemsupp
  exact hdisj k k' hk'.symm

/--
Set-indexed form of `repr` vanishing on a coordinate block: if `p` lies in the
span of the family vectors indexed by `s ⊆ J`, and the block index `j` is outside
`s`, then the `j`-coordinate of `repr ⟨p, ·⟩` is zero.
-/
theorem linearIndependentSpanBasis_repr_eq_zero_of_mem_span_image
    {F M J : Type*} [Field F] [AddCommGroup M] [Module F M]
    (f : J → M) (hf : LinearIndependent F f) (s : Set J)
    (p : M) (hp : p ∈ Submodule.span F (Set.range f))
    (hps : p ∈ Submodule.span F (f '' s)) {j : J} (hj : j ∉ s) :
    (linearIndependentSpanBasis f hf).repr ⟨p, hp⟩ j = 0 := by
  classical
  set S := Submodule.span F (Set.range f) with hS
  set b := linearIndependentSpanBasis f hf with hb
  have hmem : (⟨p, hp⟩ : S) ∈ Submodule.span F ((b : J → S) '' s) := by
    have hpush :
        (Submodule.span F ((b : J → S) '' s)).map S.subtype =
          Submodule.span F (f '' s) := by
      rw [Submodule.map_span]
      congr 1
      ext m
      constructor
      · rintro ⟨-, ⟨j', hj', rfl⟩, rfl⟩
        exact ⟨j', hj', by simp [hb, linearIndependentSpanBasis_coe_apply]⟩
      · rintro ⟨j', hj', rfl⟩
        refine ⟨b j', Set.mem_image_of_mem _ hj', ?_⟩
        simp [hb, linearIndependentSpanBasis_coe_apply]
    have hpmap : p ∈ (Submodule.span F ((b : J → S) '' s)).map S.subtype := by
      rw [hpush]; exact hps
    rcases hpmap with ⟨q, hq, hqp⟩
    have : q = (⟨p, hp⟩ : S) := Subtype.ext hqp
    rwa [this] at hq
  have hsupp := Module.Basis.repr_support_subset_of_mem_span b s hmem
  by_contra hne
  exact hj (hsupp (Finsupp.mem_support_iff.mpr hne))

/--
Block coefficient surjectivity, obtained by summing the single-block witnesses over a
coordinate pattern.  If `g` is injective, every vector of `P ≤ S` has zero `g`-coordinates,
and every block vector `f (g k)` lies in `P ⊔ W`, then every `x : κ →₀ F` is the `g`-block of
the `repr` of some `W ∩ S` vector.
-/
theorem linearIndependentSpanBasis_block_surjective
    {F M J κ : Type*} [Field F] [AddCommGroup M] [Module F M]
    (f : J → M) (hf : LinearIndependent F f) (g : κ → J)
    (hg : Function.Injective g) (W P : Submodule F M)
    (hPsub : P ≤ Submodule.span F (Set.range f))
    (hPzero : ∀ p, ∀ hp : p ∈ Submodule.span F (Set.range f),
      p ∈ P → ∀ k : κ, (linearIndependentSpanBasis f hf).repr ⟨p, hp⟩ (g k) = 0)
    (hblk : ∀ k, f (g k) ∈ P ⊔ W)
    (x : κ →₀ F) :
    ∃ c ∈ (W.comap (Submodule.span F (Set.range f)).subtype).map
        (linearIndependentSpanBasis f hf).repr.toLinearMap,
      ∀ k : κ, c (g k) = x k := by
  classical
  set V := (W.comap (Submodule.span F (Set.range f)).subtype).map
      (linearIndependentSpanBasis f hf).repr.toLinearMap with hV
  -- per-block witnesses
  have hsingle : ∀ k : κ, ∃ c ∈ V,
      ∀ k' : κ, c (g k') = (Finsupp.single (g k) (1 : F)) (g k') := fun k =>
    linearIndependentSpanBasis_block_single f hf g W P hPsub hPzero hblk k
  choose cwit hcwitMem hcwitVal using hsingle
  refine ⟨x.sum (fun k a => a • cwit k), ?_, ?_⟩
  · exact Submodule.sum_mem _ (fun k _ => V.smul_mem _ (hcwitMem k))
  · intro k
    rw [Finsupp.sum_apply]
    rw [Finsupp.sum]
    have hval : ∀ k₀ ∈ x.support,
        (x k₀ • cwit k₀) (g k) = if k₀ = k then x k₀ else 0 := by
      intro k₀ _
      rw [Finsupp.smul_apply, hcwitVal k₀ k, Finsupp.single_apply]
      by_cases hk : k₀ = k
      · subst hk; simp
      · rw [ite_eq_right (fun h => hk (hg h).symm), ite_eq_right hk, smul_zero]
    rw [Finset.sum_congr rfl hval]
    by_cases hk : k ∈ x.support
    · rw [Finset.sum_ite_eq' x.support k]; simp [hk]
    · rw [Finset.sum_ite_eq' x.support k]
      simp only [ite_eq_right hk]
      exact (Finsupp.notMem_support_iff.mp hk).symm

/--
Block coefficient surjectivity in set-complement form: every coordinate pattern
`x : κ →₀ F` is the `g`-block of the `repr` of some `W ∩ S` vector, provided `g` is an
injective block index avoiding a set `s`, `P ≤ span (f '' s)`, and every block vector
`f (g k)` lies in `P ⊔ W`.
-/
theorem linearIndependentSpanBasis_block_surjective_of_span_image
    {F M J κ : Type*} [Field F] [AddCommGroup M] [Module F M]
    (f : J → M) (hf : LinearIndependent F f) (g : κ → J)
    (hg : Function.Injective g) (W P : Submodule F M) (s : Set J)
    (hgs : ∀ k, g k ∉ s)
    (hPsub : P ≤ Submodule.span F (Set.range f))
    (hPimg : P ≤ Submodule.span F (f '' s))
    (hblk : ∀ k, f (g k) ∈ P ⊔ W)
    (x : κ →₀ F) :
    ∃ c ∈ (W.comap (Submodule.span F (Set.range f)).subtype).map
        (linearIndependentSpanBasis f hf).repr.toLinearMap,
      ∀ k : κ, c (g k) = x k :=
  linearIndependentSpanBasis_block_surjective f hf g hg W P hPsub
    (fun p hp hpP k =>
      linearIndependentSpanBasis_repr_eq_zero_of_mem_span_image f hf s p hp
        (hPimg hpP) (hgs k))
    hblk x


/--
**§5.3 `a`-block coefficient surjectivity.**

Every `a`-coordinate function `x : (Basis.ofVectorSpaceIndex F2 U →₀ F2)`
is the `a`-block of a vector in
`NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule`.
The proof transports the inclusion
`NormalForm.Assembly.generatedFactor_aComplement_le_otherThree`
(`U ≤ Q₀ ⊔ Q₁ ⊔ Q₃`) through the form-(18) basis representation: the
`Q₀, Q₁` contributions have zero `a`-coordinates, so the fourth row supplies
the prescribed block.
-/
theorem NormalForm.Assembly.generatedFactor_fourthForm18Coefficient_aBlock_surjective
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (x : Basis.ofVectorSpaceIndex F2 U →₀ F2) :
    ∃ c ∈ NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis,
      ∀ a, c (Sum.inl a) = x a := by
  -- The row-space inclusion `U ≤ Q₀ ⊔ Q₁ ⊔ Q₃` from §5.3.
  have hgeom :=
    NormalForm.Assembly.generatedFactor_aComplement_le_otherThree A hnormal hUsup
  classical
  let f := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
  have hf :=
    NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
      A hPairDis
  -- The complementary (core+tail) family spans the pair `Q₀ ⊔ Q₁`.
  have hPspan :
      Submodule.span F2 (Set.range (f ∘ Sum.inr)) =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 :=
    NormalForm.FirstThree.coreTailVariableFamily_span
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan A)
      (NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot A)
  -- Each `a`-block family vector is the `U`-basis vector, hence in `Q₀⊔Q₁⊔Q₃`.
  have hblk : ∀ a : Basis.ofVectorSpaceIndex F2 U,
      f (Sum.inl a) ∈
        Submodule.span F2 (Set.range (f ∘ Sum.inr)) ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3 := by
    intro a
    rw [hPspan]
    exact hgeom (Basis.ofVectorSpace F2 U a).2
  obtain ⟨c, hc, hcx⟩ := linearIndependentSpanBasis_block_surjective f hf
    (Sum.inl : Basis.ofVectorSpaceIndex F2 U → _)
    Sum.inl_injective
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3)
    (Submodule.span F2 (Set.range (f ∘ Sum.inr)))
    (Submodule.span_mono (Set.range_comp_subset_range _ _))
    (fun p hp hpP a =>
      linearIndependentSpanBasis_repr_block_eq_zero f hf Sum.inl Sum.inr
        (fun _ _ => Sum.inl_ne_inr) p hp hpP a)
    hblk x
  exact ⟨c, hc, hcx⟩
/--
**§5.3 fourth-row `a`-projection surjectivity
(`A ⊆ Y ⊕ Z ⊕ W`).**

The `a`-projection of the fourth row-space's three-way submodule is the full
`a`-coordinate space: `threeWayAImage W = ⊤`.  This is the paper's statement that
the `Σ`-blocks disjointly cover all `a`-variables, obtained from the row-space
inclusion `A ⊆ Y ⊕ Z ⊕ W` of
`NormalForm.Assembly.generatedFactor_aComplement_le_otherThree`.

The hypotheses `hnormal` (the §5.1 normalization) and `hUsup` (the §5.2
`a`-complement choice) are needed: without them the `a`-projection
need not be full.
-/
theorem NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayAImage_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    threeWayAImage (R := F2)
        (A := (Basis.ofVectorSpaceIndex F2 U →₀ F2))
        (Y := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
        (Z := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
        (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis) = ⊤ := by
  -- `threeWayA ∘ CoordinateEquiv ∘ A2Projection` keeps the
  -- `a`-block (identity), so `threeWayAImage = ⊤` is exactly the `a`-block
  -- surjectivity of the fourth-row coefficient submodule.
  rw [eq_top_iff]
  rintro x -
  obtain ⟨c, hc, hcx⟩ :=
    NormalForm.Assembly.generatedFactor_fourthForm18Coefficient_aBlock_surjective
      A hnormal hPairDis hUsup x
  rw [threeWayAImage, NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule,
    NormalForm.Assembly.generatedFactorFourthA2CoefficientSubmodule, Submodule.mem_map]
  refine ⟨NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
      (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U c), ?_, ?_⟩
  · exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hc)
  · ext a
    simp only [threeWayA, LinearMap.comp_apply, LinearMap.fst_apply,
      NormalForm.Assembly.generatedFactor_firstThreeA2CoordinateEquiv_apply_a,
      NormalForm.Assembly.generatedFactor_firstThreeA2Projection_apply_a]
    exact hcx a

/--
**§5.3 fourth-row `a`-projection basis.**

The `a`-projection `threeWayAImage W` of the fourth row-space has a
`Module.Basis` indexed by the form-(18) `a`-pivot index
`Basis.ofVectorSpaceIndex F2 U`.  By the §5.3 surjectivity
`..._threeWayAImage_eq_top`, the `a`-projection equals the full `a`-coordinate
space `(Basis.ofVectorSpaceIndex F2 U →₀ F2)`, whose standard
`Finsupp.basisSingleOne` is indexed by `Basis.ofVectorSpaceIndex F2 U`;
transporting it across `LinearEquiv.ofTop` gives the desired basis.

This is the `aBasis : Module.Basis ρ F2 (threeWayAImage W)` input of
`NormalForm.BlockBridge.exists_sigmaPartition`, with
`ρ = Basis.ofVectorSpaceIndex F2 U`.
-/
noncomputable def NormalForm.Assembly.generatedFactorFourthA2ThreeWayAProjectionBasis
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ otherThreeRowSpaceSpan A s)
    {U : Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Module.Basis (Basis.ofVectorSpaceIndex F2 U) F2
      (threeWayAImage (R := F2)
        (A := (Basis.ofVectorSpaceIndex F2 U →₀ F2))
        (Y := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A →₀ F2))
        (Z := (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A →₀ F2))
        (NormalForm.Assembly.generatedFactorFourthA2ThreeWaySubmodule A hPairDis)) :=
  (Finsupp.basisSingleOne (R := F2) (ι := Basis.ofVectorSpaceIndex F2 U)).map
    (LinearEquiv.ofTop _
      (NormalForm.Assembly.generatedFactor_fourthA2ThreeWaySubmodule_threeWayAImage_eq_top
        A hnormal hPairDis hUsup)).symm


end

end Grassmann.Pseudorandom
