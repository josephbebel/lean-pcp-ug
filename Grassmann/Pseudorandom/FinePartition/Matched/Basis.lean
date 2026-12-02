import Grassmann.Pseudorandom.FinePartition.Blocks

/-!
# Lemma A.1: the matched basis

Lemma A.1 of Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), in ambient form: a subspace `C ≤ A ⊔ B` with
`A ⊓ B = ⊥` has a basis `{a_i} ∪ {b_j} ∪ {a'_k + b'_k}` whose projected families are independent
in `A` and in `B` (`exists_matchedBasis`, and its `Module.Basis` form). The lemma is the basic
tool behind Lemmas A.2 and A.3, which put `rowspan(M₄)` into the form (19) in §§5.3–5.4.
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FinePartition

open Module

universe u v w x y

/-!
## Lemma A.1: the matched `a_i / b_j / (a'+b')` basis (ambient form)

Suppose `A, B, C` are
subspaces of a common ambient space `E` with `A ⊓ B = ⊥` and `C ≤ A ⊔ B`.  Then
`C` has a basis of the displayed form
`{a_i} ∪ {b_j} ∪ {a'_k + b'_k}` with `a_i, a'_k ∈ A`, `b_j, b'_k ∈ B`, the `a_i`
a basis of `A ⊓ C`, the `b_j` a basis of `B ⊓ C`, and the graph vectors
`a'_k + b'_k` extending these to a basis of `C`.

The mathematically substantial content is the claim in the paper's proof
that the *projected* family `{a_i} ∪ {a'_k}` is linearly independent **in `A`**.
We prove this directly: a dependency among `{a_i} ∪ {a'_k}` exhibits
`v = Σ a'_k-coeff · b'_k` simultaneously in `B` and in `C`, hence in
`B ⊓ C = Span{b_j}`; substituting back contradicts independence of the displayed
`C`-basis.  The symmetric statement for `{b_j} ∪ {b'_k}` in `B` follows by the
same argument with the roles of `A`/`B` exchanged.
-/

section LemmaA1

universe uE

variable {K : Type u} {E : Type uE}
variable [DivisionRing K] [AddCommGroup E] [Module K E]
variable {ιa : Type x} {ιb : Type y} {τ : Type w}

/-- Linear combinations split across `Sum.elim` of vector families. -/
theorem linearCombination_sum_elim
    (u : ιa → E) (w : τ → E) (l : (ιa ⊕ τ) →₀ K) :
    Finsupp.linearCombination K (Sum.elim u w) l =
      Finsupp.linearCombination K u
          (Finsupp.comapDomain Sum.inl l Sum.inl_injective.injOn) +
        Finsupp.linearCombination K w
          (Finsupp.comapDomain Sum.inr l Sum.inr_injective.injOn) := by
  classical
  set lA : ιa →₀ K := Finsupp.comapDomain Sum.inl l Sum.inl_injective.injOn with hlA
  set lT : τ →₀ K := Finsupp.comapDomain Sum.inr l Sum.inr_injective.injOn with hlT
  have hsplit :
      l = (Finsupp.embDomain (Function.Embedding.inl) lA) +
          (Finsupp.embDomain (Function.Embedding.inr) lT) := by
    ext x
    cases x with
    | inl i =>
        simp [hlA, hlT, Finsupp.comapDomain_apply]
    | inr k =>
        simp [hlA, hlT, Finsupp.comapDomain_apply]
  rw [hsplit, map_add, Finsupp.linearCombination_embDomain,
    Finsupp.linearCombination_embDomain]
  have h1 : (Sum.elim u w) ∘ (Function.Embedding.inl : ιa ↪ ιa ⊕ τ) = u := by
    funext i; rfl
  have h2 : (Sum.elim u w) ∘ (Function.Embedding.inr : τ ↪ ιa ⊕ τ) = w := by
    funext k; rfl
  rw [h1, h2]

/--
**Lemma A.1, graph independence (the main claim of the proof).**

Let `B : Submodule K E`, let `a : ιa → E` and `b : ιb → E` be families, and let the
graph family be `c k = a' k + b' k` with `b' k ∈ B`.  Assume the displayed family
`Sum.elim (Sum.elim a b) c` (the candidate `C`-basis) is linearly independent and
that `B ⊓ Span(displayed family) ≤ Span(range b)` (the `b_j` already span
`B ⊓ C`).  Then the projected family `Sum.elim a a'` is linearly independent.

This is the paper's argument: a dependency among `{a_i} ∪ {a'_k}`
exhibits `v = Σ a'_k-coeff · b'_k` simultaneously in `B` and in
`C = Span(displayed family)`, hence in `B ⊓ C = Span{b_j}`; substituting the
`b_j`-representation of `v` back contradicts independence of the displayed
`C`-basis.  (Disjointness `A ⊓ B = ⊥` is not needed for this independence
claim; it is used only to pin down the `a'_k`/`b'_k` decomposition.)
-/
theorem projected_linearIndependent
    (B : Submodule K E)
    (a : ιa → E) (b : ιb → E) (a' : τ → E) (b' : τ → E)
    (hb'B : ∀ k, b' k ∈ B)
    (hbasis :
      LinearIndependent K (Sum.elim (Sum.elim a b) (fun k => a' k + b' k)))
    (hBC :
      B ⊓ Submodule.span K (Set.range (Sum.elim (Sum.elim a b)
          (fun k => a' k + b' k))) ≤ Submodule.span K (Set.range b)) :
    LinearIndependent K (Sum.elim a a') := by
  classical
  set cFam : (ιa ⊕ ιb) ⊕ τ → E :=
    Sum.elim (Sum.elim a b) (fun k => a' k + b' k) with hcFam
  -- Index embeddings into the `cFam` index type, with their pullback families.
  set ea : ιa ↪ (ιa ⊕ ιb) ⊕ τ :=
    Function.Embedding.inl.trans Function.Embedding.inl with hea
  set eb : ιb ↪ (ιa ⊕ ιb) ⊕ τ :=
    Function.Embedding.inr.trans Function.Embedding.inl with heb
  set ec : τ ↪ (ιa ⊕ ιb) ⊕ τ := Function.Embedding.inr with hec
  have hcFam_ea : cFam ∘ ea = a := by funext i; rfl
  have hcFam_eb : cFam ∘ eb = b := by funext j; rfl
  have hcFam_ec : cFam ∘ ec = fun k => a' k + b' k := by funext k; rfl
  rw [linearIndependent_iff]
  intro l hl
  set gA : ιa →₀ K := Finsupp.comapDomain Sum.inl l Sum.inl_injective.injOn with hgA
  set gT : τ →₀ K := Finsupp.comapDomain Sum.inr l Sum.inr_injective.injOn with hgT
  -- `v` is the `b'`-side of the `a'`-coefficients of the relation.
  set v : E := Finsupp.linearCombination K b' gT with hv
  -- `v ∈ B`.
  have hvB : v ∈ B := by
    rw [hv, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ ?_
    intro k _
    exact Submodule.smul_mem _ _ (hb'B k)
  -- The original relation, split through `Sum.elim`.
  have hsplit :
      Finsupp.linearCombination K a gA + Finsupp.linearCombination K a' gT = 0 := by
    have := linearCombination_sum_elim a a' l
    rw [hl] at this
    simpa [hgA, hgT] using this.symm
  -- `v ∈ Span(cFam) = C` : it equals the `a`/`c`-combination of `cFam`.
  have hvC : v ∈ Submodule.span K (Set.range cFam) := by
    have hav :
        Finsupp.linearCombination K a gA +
            Finsupp.linearCombination K (fun k => a' k + b' k) gT = v := by
      have hexp : Finsupp.linearCombination K (fun k => a' k + b' k) gT =
          Finsupp.linearCombination K a' gT + Finsupp.linearCombination K b' gT := by
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.linearCombination_apply, ← Finsupp.sum_add]
        refine Finsupp.sum_congr ?_
        intro k _
        rw [smul_add]
      rw [hexp, hv]
      rw [← add_assoc, hsplit, zero_add]
    rw [← hav]
    have hmem : ∀ x : ((ιa ⊕ ιb) ⊕ τ) →₀ K,
        Finsupp.linearCombination K cFam x ∈ Submodule.span K (Set.range cFam) := by
      intro x
      rw [← Finsupp.range_linearCombination]
      exact ⟨x, rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · rw [← hcFam_ea, ← Finsupp.linearCombination_embDomain]
      exact hmem _
    · rw [← hcFam_ec, ← Finsupp.linearCombination_embDomain]
      exact hmem _
  -- Hence `v ∈ B ⊓ C ≤ Span(range b)`, giving a finite `b`-representation.
  have hvspan : v ∈ Submodule.span K (Set.range b) := hBC ⟨hvB, hvC⟩
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hvspan
  obtain ⟨cb, hcb⟩ := hvspan
  have hcb' : Finsupp.linearCombination K b cb = v := by
    rw [Finsupp.linearCombination_apply]; exact hcb
  -- Assemble the single `cFam`-relation `m`: a-part + c-part − b-part = 0.
  set m : ((ιa ⊕ ιb) ⊕ τ) →₀ K :=
    Finsupp.embDomain ea gA + Finsupp.embDomain ec gT - Finsupp.embDomain eb cb
    with hm
  have hmrel : Finsupp.linearCombination K cFam m = 0 := by
    rw [hm, map_sub, map_add, Finsupp.linearCombination_embDomain,
      Finsupp.linearCombination_embDomain, Finsupp.linearCombination_embDomain,
      hcFam_ea, hcFam_eb, hcFam_ec]
    have hcgoal :
        Finsupp.linearCombination K a gA +
            Finsupp.linearCombination K (fun k => a' k + b' k) gT -
              Finsupp.linearCombination K b cb = 0 := by
      have hexp : Finsupp.linearCombination K (fun k => a' k + b' k) gT =
          Finsupp.linearCombination K a' gT + Finsupp.linearCombination K b' gT := by
        rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
          Finsupp.linearCombination_apply, ← Finsupp.sum_add]
        refine Finsupp.sum_congr ?_
        intro k _
        rw [smul_add]
      rw [hexp, hcb', hv, ← add_assoc, hsplit, zero_add, sub_self]
    convert hcgoal using 2
  have hm0 : m = 0 := (linearIndependent_iff.mp hbasis) m hmrel
  -- Recover `gA = 0` and `gT = 0` from `m = 0` (disjoint index ranges).
  have hgA0 : gA = 0 := by
    ext i
    have := DFunLike.congr_fun hm0 (ea i)
    rw [hm] at this
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this
    have he1 : Finsupp.embDomain ea gA (ea i) = gA i := Finsupp.embDomain_apply_self ea gA i
    have he2 : Finsupp.embDomain ec gT (ea i) = 0 := by
      rw [Finsupp.embDomain_of_notMem_range]
      rintro ⟨k, hk⟩; simp [hea, hec] at hk
    have he3 : Finsupp.embDomain eb cb (ea i) = 0 := by
      rw [Finsupp.embDomain_of_notMem_range]
      rintro ⟨j, hj⟩; simp [hea, heb] at hj
    rw [he1, he2, he3] at this
    simpa using this
  have hgT0 : gT = 0 := by
    ext k
    have := DFunLike.congr_fun hm0 (ec k)
    rw [hm] at this
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      Finsupp.coe_zero, Pi.zero_apply] at this
    have he1 : Finsupp.embDomain ea gA (ec k) = 0 := by
      rw [Finsupp.embDomain_of_notMem_range]
      rintro ⟨i, hi⟩; simp [hea, hec] at hi
    have he2 : Finsupp.embDomain ec gT (ec k) = gT k := Finsupp.embDomain_apply_self ec gT k
    have he3 : Finsupp.embDomain eb cb (ec k) = 0 := by
      rw [Finsupp.embDomain_of_notMem_range]
      rintro ⟨j, hj⟩; simp [heb, hec] at hj
    rw [he1, he2, he3] at this
    simpa using this
  -- Therefore the original relation `l` is zero.
  ext x
  cases x with
  | inl i =>
      have : gA i = 0 := by rw [hgA0]; rfl
      simpa [hgA, Finsupp.comapDomain_apply] using this
  | inr k =>
      have : gT k = 0 := by rw [hgT0]; rfl
      simpa [hgT, Finsupp.comapDomain_apply] using this

/--
The left half of `Basis.sumExtend` returns the original family vectors: the
extension only adds the new (right-indexed) basis vectors.
-/
theorem sumExtend_inl_eq {V : Type uE} [AddCommGroup V] [Module K V] {ι : Type*}
    {v : ι → V} (hs : LinearIndependent K v) (i : ι) :
    Basis.sumExtend hs (Sum.inl i) = v i := by
  classical
  rw [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
  show (((Equiv.ofInjective v hs.injective).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumDiffSubset _) (Sum.inl i) : V) = v i
  rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumDiffSubset_apply_inl]
  exact congrArg Subtype.val (Equiv.ofInjective_apply v hs.injective i)

/--
Two families that are bases of `A ⊓ C` and `B ⊓ C` respectively combine to a
linearly independent family, provided `A ⊓ B = ⊥`.
-/
theorem sumElim_pure_linearIndependent
    {A B C : Submodule K E} (hAB : A ⊓ B = ⊥)
    {a : ιa → E} {b : ιb → E}
    (ha_li : LinearIndependent K a) (hb_li : LinearIndependent K b)
    (ha_span : Submodule.span K (Set.range a) = A ⊓ C)
    (hb_span : Submodule.span K (Set.range b) = B ⊓ C) :
    LinearIndependent K (Sum.elim a b) := by
  refine LinearIndependent.sum_type ha_li hb_li ?_
  rw [ha_span, hb_span, Submodule.disjoint_def]
  intro x hxA hxB
  have hx : x ∈ A ⊓ B := ⟨hxA.1, hxB.1⟩
  rw [hAB] at hx
  simpa using hx

/--
**Lemma A.1 (full statement, ambient form).**
If `A ⊓ B = ⊥` and `C ≤ A ⊔ B`, then there are families

* `a : ιa → E` in `A` (a basis of `A ⊓ C`),
* `b : ιb → E` in `B` (a basis of `B ⊓ C`),
* graph corrections `a' : τ → E` in `A`, `b' : τ → E` in `B`,

such that the matched family `{a_i} ∪ {b_j} ∪ {a'_k + b'_k}` is a basis of `C`
(linearly independent with span `C`), and (the paper's substantive claim) the
projected families `{a_i} ∪ {a'_k}` (in `A`) and `{b_j} ∪ {b'_k}` (in `B`) are
each linearly independent.
-/
theorem exists_matchedBasis
    (A B C : Submodule K E) (hAB : A ⊓ B = ⊥) (hCAB : C ≤ A ⊔ B) :
    ∃ (ιa' ιb' τ' : Type uE) (a : ιa' → E) (b : ιb' → E) (a' : τ' → E) (b' : τ' → E),
      (∀ i, a i ∈ A) ∧ (∀ j, b j ∈ B) ∧ (∀ k, a' k ∈ A) ∧ (∀ k, b' k ∈ B) ∧
      LinearIndependent K (Sum.elim (Sum.elim a b) (fun k => a' k + b' k)) ∧
      Submodule.span K
          (Set.range (Sum.elim (Sum.elim a b) (fun k => a' k + b' k))) = C ∧
      LinearIndependent K (Sum.elim a a') ∧
      LinearIndependent K (Sum.elim b b') := by
  classical
  -- Pure-coordinate bases of `A ⊓ C` and `B ⊓ C`, lifted to `E`.
  set AC : Submodule K E := A ⊓ C with hAC
  set BC : Submodule K E := B ⊓ C with hBC'
  let bA := Basis.ofVectorSpace K AC
  let bB := Basis.ofVectorSpace K BC
  set a : Basis.ofVectorSpaceIndex K AC → E := fun i => ((bA i : AC) : E)
    with ha_def
  set b : Basis.ofVectorSpaceIndex K BC → E := fun j => ((bB j : BC) : E)
    with hb_def
  have haA : ∀ i, a i ∈ A := fun i => (bA i).2.1
  have haC : ∀ i, a i ∈ C := fun i => (bA i).2.2
  have hbB : ∀ j, b j ∈ B := fun j => (bB j).2.1
  have hbC : ∀ j, b j ∈ C := fun j => (bB j).2.2
  have ha_li : LinearIndependent K a :=
    (bA.linearIndependent).map' AC.subtype
      (by simp)
  have hb_li : LinearIndependent K b :=
    (bB.linearIndependent).map' BC.subtype
      (by simp)
  have ha_span : Submodule.span K (Set.range a) = A ⊓ C := by
    rw [← hAC]
    have hcomp : (Set.range a) = AC.subtype '' (Set.range bA) := by
      rw [ha_def, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, bA.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hb_span : Submodule.span K (Set.range b) = B ⊓ C := by
    rw [← hBC']
    have hcomp : (Set.range b) = BC.subtype '' (Set.range bB) := by
      rw [hb_def, ← Set.range_comp]; rfl
    rw [hcomp, ← Submodule.map_span, bB.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hab_li : LinearIndependent K (Sum.elim a b) :=
    sumElim_pure_linearIndependent hAB ha_li hb_li ha_span hb_span
  -- Lift the pure family into `C` and extend it to a basis of `C`.
  have habC : ∀ x, (Sum.elim a b) x ∈ C := by
    rintro (i | j)
    · exact haC i
    · exact hbC j
  set g : (Basis.ofVectorSpaceIndex K (↥AC) ⊕ Basis.ofVectorSpaceIndex K (↥BC)) → C :=
    fun x => ⟨(Sum.elim a b) x, habC x⟩ with hg_def
  have hg_li : LinearIndependent K g := by
    apply LinearIndependent.of_comp C.subtype
    have : C.subtype ∘ g = Sum.elim a b := by funext x; rfl
    rw [this]; exact hab_li
  let τ' := Basis.sumExtendIndex hg_li
  let cB : Basis ((Basis.ofVectorSpaceIndex K (↥AC) ⊕ Basis.ofVectorSpaceIndex K (↥BC)) ⊕ τ')
      K (↥C) := Basis.sumExtend hg_li
  -- The new (graph) basis vectors of `C`, read in `E`.
  set cnew : τ' → E := fun k => ((cB (Sum.inr k) : C) : E) with hcnew_def
  have hcnewC : ∀ k, cnew k ∈ C := fun k => (cB (Sum.inr k)).2
  -- Decompose each new vector along `A ⊔ B`.
  have hdecomp : ∀ k, ∃ x ∈ A, ∃ y ∈ B, cnew k = x + y := by
    intro k
    have hmem : cnew k ∈ A ⊔ B := hCAB (hcnewC k)
    rw [Submodule.mem_sup] at hmem
    obtain ⟨x, hx, y, hy, hxy⟩ := hmem
    exact ⟨x, hx, y, hy, hxy.symm⟩
  choose aA haA' bB' hbB' hcnew_eq using hdecomp
  -- The matched family equals the basis `cB` lifted to `E`.
  set fam : ((Basis.ofVectorSpaceIndex K (↥AC) ⊕ Basis.ofVectorSpaceIndex K (↥BC)) ⊕ τ') → E :=
    Sum.elim (Sum.elim a b) (fun k => aA k + bB' k) with hfam_def
  have hfamEq : fam = fun x => ((cB x : C) : E) := by
    funext x
    cases x with
    | inl y =>
        have hy : (cB (Sum.inl y) : C) = g y := sumExtend_inl_eq hg_li y
        cases y with
        | inl i => simp [hfam_def, hy, hg_def]
        | inr j => simp [hfam_def, hy, hg_def]
    | inr k =>
        rw [hfam_def]
        simp only [Sum.elim_inr]
        rw [← hcnew_eq k, hcnew_def]
  -- The matched family is a basis of `C`: independent and spanning `C`.
  have hfam_li : LinearIndependent K fam := by
    rw [hfamEq]
    have hmap : LinearIndependent K (fun x => ((cB x : C) : E)) := by
      have := cB.linearIndependent.map' C.subtype
        (by simp)
      simpa [Function.comp_def] using this
    exact hmap
  have hfam_span : Submodule.span K (Set.range fam) = C := by
    rw [hfamEq]
    have hrange : (Set.range fun x => ((cB x : C) : E)) = C.subtype '' (Set.range cB) := by
      rw [← Set.range_comp]; rfl
    rw [hrange, ← Submodule.map_span, cB.span_eq, Submodule.map_top, Submodule.range_subtype]
  -- Core projection independence in `A` (paper's main claim).
  have hBspan : Submodule.span K (Set.range b) = B ⊓ C := hb_span
  have hproj_A : LinearIndependent K (Sum.elim a aA) := by
    apply projected_linearIndependent B a b aA bB' hbB'
    · simpa [hfam_def] using hfam_li
    · intro x hx
      have hxspan : x ∈ Submodule.span K (Set.range b) := by
        rw [hBspan]
        have : Submodule.span K
            (Set.range (Sum.elim (Sum.elim a b) (fun k => aA k + bB' k))) = C := by
          simpa [hfam_def] using hfam_span
        rw [this] at hx
        exact ⟨hx.1, hx.2⟩
      exact hxspan
  -- Symmetric projection independence in `B`.
  have hAspan : Submodule.span K (Set.range a) = A ⊓ C := ha_span
  have hswap_li :
      LinearIndependent K (Sum.elim (Sum.elim b a) (fun k => bB' k + aA k)) := by
    have hperm :
        Sum.elim (Sum.elim b a) (fun k => bB' k + aA k) =
          (Sum.elim (Sum.elim a b) (fun k => aA k + bB' k)) ∘
            (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl τ')) := by
      funext x
      cases x with
      | inl y => cases y with
        | inl j => simp
        | inr i => simp
      | inr k => simp [add_comm]
    rw [hperm]
    exact (LinearIndependent.comp (by simpa [hfam_def] using hfam_li) _
      (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl τ')).injective)
  have hproj_B : LinearIndependent K (Sum.elim b bB') := by
    apply projected_linearIndependent A b a bB' aA haA'
    · exact hswap_li
    · intro x hx
      rw [hAspan]
      have hfull :
          Submodule.span K
            (Set.range (Sum.elim (Sum.elim b a) (fun k => bB' k + aA k))) = C := by
        have hrange :
            Set.range (Sum.elim (Sum.elim b a) (fun k => bB' k + aA k)) =
              Set.range (Sum.elim (Sum.elim a b) (fun k => aA k + bB' k)) := by
          ext z
          constructor
          · rintro ⟨w, rfl⟩
            cases w with
            | inl y => cases y with
              | inl j => exact ⟨Sum.inl (Sum.inr j), rfl⟩
              | inr i => exact ⟨Sum.inl (Sum.inl i), rfl⟩
            | inr k => exact ⟨Sum.inr k, by simp [add_comm]⟩
          · rintro ⟨w, rfl⟩
            cases w with
            | inl y => cases y with
              | inl i => exact ⟨Sum.inl (Sum.inr i), rfl⟩
              | inr j => exact ⟨Sum.inl (Sum.inl j), rfl⟩
            | inr k => exact ⟨Sum.inr k, by simp [add_comm]⟩
        rw [hrange]; simpa [hfam_def] using hfam_span
      rw [hfull] at hx
      exact ⟨hx.1, hx.2⟩
  refine ⟨Basis.ofVectorSpaceIndex K (↥AC), Basis.ofVectorSpaceIndex K (↥BC), ↑τ',
    a, b, aA, bB', haA, hbB, haA', hbB', ?_, ?_, hproj_A, hproj_B⟩
  · simpa [hfam_def] using hfam_li
  · simpa [hfam_def] using hfam_span

/--
**Lemma A.1, bundled `Basis` form.**  Same hypotheses as
`exists_matchedBasis`, but the matched family is given as a `Module.Basis` of the
subspace `C`.  This is the form used by the Lemma A.2 / A.3 normal-form constructions.
-/
theorem exists_matchedBasisBundled
    (A B C : Submodule K E) (hAB : A ⊓ B = ⊥) (hCAB : C ≤ A ⊔ B) :
    ∃ (ιa' ιb' τ' : Type uE) (a : ιa' → E) (b : ιb' → E) (a' : τ' → E) (b' : τ' → E),
      (∀ i, a i ∈ A) ∧ (∀ j, b j ∈ B) ∧ (∀ k, a' k ∈ A) ∧ (∀ k, b' k ∈ B) ∧
      LinearIndependent K (Sum.elim a a') ∧
      LinearIndependent K (Sum.elim b b') ∧
      ∃ _basis : Basis ((ιa' ⊕ ιb') ⊕ τ') K C,
        ∀ x, ((_basis x : C) : E) =
          Sum.elim (Sum.elim a b) (fun k => a' k + b' k) x := by
  classical
  obtain ⟨ιa', ιb', τ', a, b, a', b', haA, hbB, haA', hbB',
    hfam_li, hfam_span, hproj_A, hproj_B⟩ :=
    exists_matchedBasis A B C hAB hCAB
  refine ⟨ιa', ιb', τ', a, b, a', b', haA, hbB, haA', hbB', hproj_A, hproj_B, ?_⟩
  -- Lift the matched family into `C` and read off a basis.
  have hmemC : ∀ x, Sum.elim (Sum.elim a b) (fun k => a' k + b' k) x ∈ C := by
    intro x
    have : Sum.elim (Sum.elim a b) (fun k => a' k + b' k) x ∈
        Submodule.span K
          (Set.range (Sum.elim (Sum.elim a b) (fun k => a' k + b' k))) :=
      Submodule.subset_span ⟨x, rfl⟩
    rwa [hfam_span] at this
  set famC : ((ιa' ⊕ ιb') ⊕ τ') → C :=
    fun x => ⟨Sum.elim (Sum.elim a b) (fun k => a' k + b' k) x, hmemC x⟩ with hfamC_def
  have hfamC_li : LinearIndependent K famC := by
    apply LinearIndependent.of_comp C.subtype
    have hcomp : C.subtype ∘ famC =
        Sum.elim (Sum.elim a b) (fun k => a' k + b' k) := by funext x; rfl
    rw [hcomp]; exact hfam_li
  have hfamC_span : Submodule.span K (Set.range famC) = ⊤ := by
    apply (Submodule.map_injective_of_injective C.subtype_injective)
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
    have hrange : C.subtype '' (Set.range famC) =
        Set.range (Sum.elim (Sum.elim a b) (fun k => a' k + b' k)) := by
      rw [← Set.range_comp]; rfl
    rw [hrange, hfam_span]
  refine ⟨Basis.mk hfamC_li (by rw [hfamC_span]), ?_⟩
  intro x
  rw [Basis.mk_apply]

end LemmaA1

end FinePartition
end Grassmann.Pseudorandom
