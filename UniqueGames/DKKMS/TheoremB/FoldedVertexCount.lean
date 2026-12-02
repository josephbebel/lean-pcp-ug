import UniqueGames.DKKMS.TheoremB.DenominatorSize
import UniqueGames.DKKMS.TheoremB.FoldedEnumerate

/-!
# Cardinality bounds for folded left vertices

This file bounds the number of folded left vertices of the reduction of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games Conjecture?".
`card_foldedVertex_le_poly` proves `Nat.card (FoldedVertex hthin k ell) ≤ |E|^k · 2^{3kℓ}`, a
degree-`k` polynomial in the source instance size for fixed `k` and `ell`.  Together with the
vertex-count identities of `UniqueGames.DKKMS.TheoremB.DenominatorSize`, it gives
(`convertedBundled_foldedBundled_nA_le`)

```
nA = nB ≤ |E|^k · 2^{3kℓ} + 1 .
```

The argument uses the field `card_U : U.card = k` of `AVertex`: every vertex tuple belongs to
`legitTuples inst k`, which has at most `|E|^k` elements, and its subspace lies in the
`ell`-dimensional Grassmannian of `X_U`, with `dim X_U = 3k`.  Choosing a representative of each
folded class transfers this bound to the quotient.

The lower bound `two_pow_le_card_foldedVertex` gives `2^{k-ell}` classes on one legitimate
`k`-tuple satisfying `LegitB`, when `1 ≤ ell ≤ k`.  The instance `blockInst`, whose equations sit
on disjoint variable triples, realizes it with `k = |E|`.  So the count is exponential in the
target parameter `k`, and polynomial in the source size only because `k` is fixed; without the
restriction to `k`-tuples the upper bound would fail.

For the lower bound, choose one representative variable per equation and a fixed set `F` of
`ell-1` representatives.  The spaces `X_F + ⟨1_T⟩` meet `H_U` trivially, because a vector of
`H_U` is constant on each equation triple.  Fixing one further representative in `T` and varying
the other `|U|-ell` gives distinct folded classes (§§3–5).  The file also shows that a class is
determined by its representative subspace (`repSpace_injective`).
-/

noncomputable section

namespace UniqueGames.DKKMS

open scoped BigOperators

open Boolean Boolean UniqueGames.DKKMS.ThreeLin Boolean

namespace FoldedVertexCount
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {ell k : ℕ}

/-! ## §1  Two classes on the same tuple are distinguished by `L + H_U`

`FoldRel` is stated with both equation spaces added.  When the two vertices have the same tuple
the second copy is redundant, so if two vertices on a fixed `U` are in the same class, then
`L_a + H_U = L_b + H_U`.  This is the definition of `FoldRel` unfolded. -/

theorem sup_eq_of_mk_eq_mk {hthin : inst.PairwiseThin} {a b : AVertex inst k ell}
    (hU : a.U = b.U)
    (h : (FoldedVertex.mk a : FoldedVertex hthin k ell) = FoldedVertex.mk b) :
    a.L ⊔ a.H = b.L ⊔ a.H := by
  have hrel : FoldRel a b := FoldedVertex.mk_eq_mk_iff.1 h
  have hH : b.H = a.H := by
    show inst.eqSpace b.U = inst.eqSpace a.U
    rw [hU]
  rw [FoldRel, hH, sup_assoc, sup_idem, sup_assoc, sup_idem] at hrel
  exact hrel

/-! ## §2  The classes are determined by their representative subspaces

By the folding lemma of Section 4.2 of DKKMS, membership in a class is detected by
`L' + H_{U'} = R + H_{U'}`.  So the class is determined by `R`: two classes with the same
representative subspace are related through that subspace by `foldRel_of_span_eq`. -/

theorem repSpace_injective (hthin : inst.PairwiseThin) (ell : ℕ) :
    Function.Injective
      (FoldedVertex.repSpace : FoldedVertex hthin k ell → Submodule F2 (Space ι)) := by
  intro c d h
  have hc : c.rep.L ⊔ c.rep.H = c.repSpace ⊔ c.rep.H :=
    FoldedVertex.sup_eq_of_mk_eq (FoldedVertex.mk_rep c)
  have hd : d.rep.L ⊔ d.rep.H = d.repSpace ⊔ d.rep.H :=
    FoldedVertex.sup_eq_of_mk_eq (FoldedVertex.mk_rep d)
  rw [h] at hc
  have hrel : FoldRel c.rep d.rep := foldRel_of_span_eq hc hd
  rw [← FoldedVertex.mk_rep c, ← FoldedVertex.mk_rep d]
  exact FoldedVertex.mk_eq_mk_iff.2 hrel

/-! ## §3  One variable out of each equation of a tuple -/

/-- `reprSet inst U`: the distinguished variable `inst.repr e` of each equation `e` of `U`. -/
def reprSet (inst : ThreeLin ι E) (U : Finset E) : Finset ι :=
  U.image inst.repr

omit [Fintype ι] [DecidableEq E] in
theorem mem_reprSet {U : Finset E} {i : ι} :
    i ∈ reprSet inst U ↔ ∃ e ∈ U, inst.repr e = i := by
  simp [reprSet]

omit [Fintype ι] [DecidableEq E] in
theorem reprSet_subset_biUnion (inst : ThreeLin ι E) (U : Finset E) :
    reprSet inst U ⊆ U.biUnion inst.vars := by
  intro i hi
  obtain ⟨e, he, rfl⟩ := mem_reprSet.1 hi
  exact Finset.mem_biUnion.2 ⟨e, he, inst.repr_mem e⟩

omit [Fintype ι] in
/-- On a legitimate tuple the distinguished variables are distinct, so there is one per
equation. -/
theorem card_reprSet {U : Finset E} (hU : inst.Legit U) :
    (reprSet inst U).card = U.card := by
  refine Finset.card_image_of_injOn ?_
  intro e he e' he' h
  by_contra hne
  exact (Finset.disjoint_left.1 (hU e he e' he' hne)) (inst.repr_mem e)
    (h ▸ inst.repr_mem e')

omit [Fintype ι] in
/-- On a legitimate tuple, every equation `e ∈ U` has a variable outside `reprSet inst U`. -/
theorem exists_notMem_reprSet {U : Finset E} (hU : inst.Legit U) {e : E} (he : e ∈ U) :
    ∃ q ∈ inst.vars e, q ∉ reprSet inst U := by
  classical
  have hcard : (inst.vars e \ {inst.repr e}).card = 2 := by
    rw [Finset.card_sdiff, inst.card_vars e,
      Finset.singleton_inter_of_mem (inst.repr_mem e), Finset.card_singleton]
  have hne : (inst.vars e \ {inst.repr e}).Nonempty := by
    rw [← Finset.card_pos, hcard]; norm_num
  obtain ⟨q, hq⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hq
  refine ⟨q, hq.1, ?_⟩
  intro hmem
  obtain ⟨e', he', hqe⟩ := mem_reprSet.1 hmem
  by_cases hee : e' = e
  · exact hq.2 (hee ▸ hqe).symm
  · exact (Finset.disjoint_left.1 (hU e he e' he' (Ne.symm hee))) hq.1
      (hqe ▸ inst.repr_mem e')

omit [Fintype ι] in
/-- `H_U` meets the coordinate space of `reprSet` trivially.  An element of `H_U` is constant on
each equation of `U` (`eqSpace_constant`), and each equation has a variable outside `reprSet`
(`exists_notMem_reprSet`) where a vector of `X_{reprSet}` vanishes; so it vanishes at every
variable of `U`, hence everywhere. -/
theorem eqSpace_inf_coordSpace_reprSet {U : Finset E} (hU : inst.Legit U) :
    inst.eqSpace U ⊓ coordSpace (reprSet inst U) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro y hy
  obtain ⟨hy1, hy2⟩ := hy
  rw [Submodule.mem_bot]
  funext i
  by_cases hi : i ∈ U.biUnion inst.vars
  · obtain ⟨e, he, hie⟩ := Finset.mem_biUnion.1 hi
    obtain ⟨q, hq, hqr⟩ := exists_notMem_reprSet hU he
    have hyq : y q = 0 := mem_coordSpace.1 hy2 q hqr
    have := eqSpace_constant hU hy1 he hie hq
    rw [this, hyq]
    rfl
  · have := inst.eqSpace_le_varSpace U hy1
    rw [inst.mem_varSpace] at this
    rw [this i hi]
    rfl

/-! ## §4  The vertices `(U, X_F + ⟨1_T⟩)` -/

/-- The `{0,1}`-indicator of a set of variables. -/
def markVec (T : Finset ι) : Space ι := fun i => if i ∈ T then (1 : F2) else 0

omit [Fintype ι] in
@[simp] theorem markVec_apply (T : Finset ι) (i : ι) :
    markVec T i = if i ∈ T then (1 : F2) else 0 := rfl

omit [Fintype ι] in
theorem markVec_mem_coordSpace {T V : Finset ι} (h : T ⊆ V) :
    markVec T ∈ coordSpace (ι := ι) V := by
  intro i hi
  simp only [markVec_apply, ite_eq_right_iff]
  intro hiT
  exact absurd (h hiT) hi

omit [Fintype ι] in
theorem markVec_ne_zero {T : Finset ι} (hT : T.Nonempty) : markVec T ≠ 0 := by
  obtain ⟨i, hi⟩ := hT
  intro h
  have : markVec T i = 0 := by rw [h]; rfl
  rw [markVec_apply, ite_eq_left hi] at this
  exact one_ne_zero this

/-- The subspace `X_F + ⟨1_T⟩` attached to a pair of variable sets. -/
def markSpace (F T : Finset ι) : Submodule F2 (Space ι) :=
  coordSpace F ⊔ Submodule.span F2 {markVec T}

omit [Fintype ι] in
theorem markSpace_le_coordSpace {F T V : Finset ι} (hF : F ⊆ V) (hT : T ⊆ V) :
    markSpace F T ≤ coordSpace (ι := ι) V := by
  refine sup_le ?_ ?_
  · intro v hv i hi
    exact mem_coordSpace.1 hv i fun h => hi (hF h)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact markVec_mem_coordSpace hT

omit [Fintype ι] in
theorem coordSpace_inf_span_markVec {F T : Finset ι} (hT : T.Nonempty)
    (hTF : ∀ i ∈ T, i ∉ F) :
    coordSpace (ι := ι) F ⊓ Submodule.span F2 {markVec T} = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hxF, hxs⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxs
  rw [Submodule.mem_bot]
  obtain ⟨i, hi⟩ := hT
  have hval : (c • markVec T) i = 0 := mem_coordSpace.1 hxF i (hTF i hi)
  rw [Pi.smul_apply, markVec_apply, ite_eq_left hi, smul_eq_mul, mul_one] at hval
  subst hval
  simp

variable [Module.Finite F2 (Space ι)]

omit [Fintype ι] in
theorem finrank_markSpace {F T : Finset ι} (hT : T.Nonempty) (hTF : ∀ i ∈ T, i ∉ F)
    (hell : 1 ≤ ell) (hF : F.card = ell - 1) :
    Module.finrank F2 (markSpace F T) = ell := by
  have hinf := coordSpace_inf_span_markVec (ι := ι) hT hTF
  have hkey := Submodule.finrank_sup_add_finrank_inf_eq
    (coordSpace (ι := ι) F) (Submodule.span F2 {markVec T})
  rw [hinf, finrank_bot, finrank_coordSpace, hF,
    finrank_span_singleton (markVec_ne_zero hT)] at hkey
  rw [markSpace]
  omega

omit [DecidableEq ι] [Fintype ι] [Module.Finite F2 (Space ι)] in
theorem coordSpace_le_coordSpace {V W : Finset ι} (h : V ⊆ W) :
    coordSpace (ι := ι) V ≤ coordSpace W := by
  intro v hv i hi
  exact mem_coordSpace.1 hv i fun hiV => hi (h hiV)

/-- The left vertex `(U, X_F + ⟨1_T⟩)`, for `F ⊆ reprSet U` with `ℓ-1` elements and `T ⊆ reprSet U`
nonempty and disjoint from `F`.  `F` supplies `ℓ-1` of the dimensions and is fixed; `T` supplies
the last one and varies. -/
def markVertex {U : Finset E} {F T : Finset ι} (hUcard : U.card = k) (hU : inst.Legit U)
    (hUB : inst.LegitB U)
    (hF : F ⊆ reprSet inst U) (hFcard : F.card = ell - 1)
    (hT : T ⊆ reprSet inst U) (hTF : ∀ i ∈ T, i ∉ F) (hTne : T.Nonempty) (hell : 1 ≤ ell) :
    AVertex inst k ell where
  U := U
  card_U := hUcard
  legit := hU
  legitB := hUB
  L := markSpace F T
  finrank_L := finrank_markSpace hTne hTF hell hFcard
  L_le := le_trans (markSpace_le_coordSpace hF hT) (by
    rw [inst.varSpace_eq_coordSpace U]
    exact coordSpace_le_coordSpace (reprSet_subset_biUnion inst U))
  L_inf := le_bot_iff.1 (by
    calc markSpace F T ⊓ inst.eqSpace U
        ≤ coordSpace (reprSet inst U) ⊓ inst.eqSpace U :=
          inf_le_inf_right _ (markSpace_le_coordSpace hF hT)
      _ = ⊥ := by rw [inf_comm]; exact eqSpace_inf_coordSpace_reprSet hU)

omit [Fintype ι] in
@[simp] theorem markVertex_U {U : Finset E} {F T : Finset ι} (hUcard : U.card = k)
    (hU : inst.Legit U)
    (hUB : inst.LegitB U) (hF : F ⊆ reprSet inst U) (hFcard : F.card = ell - 1)
    (hT : T ⊆ reprSet inst U) (hTF : ∀ i ∈ T, i ∉ F) (hTne : T.Nonempty) (hell : 1 ≤ ell) :
    (markVertex hUcard hU hUB hF hFcard hT hTF hTne hell).U = U := rfl

omit [Fintype ι] in
@[simp] theorem markVertex_L {U : Finset E} {F T : Finset ι} (hUcard : U.card = k)
    (hU : inst.Legit U)
    (hUB : inst.LegitB U) (hF : F ⊆ reprSet inst U) (hFcard : F.card = ell - 1)
    (hT : T ⊆ reprSet inst U) (hTF : ∀ i ∈ T, i ∉ F) (hTne : T.Nonempty) (hell : 1 ≤ ell) :
    (markVertex hUcard hU hUB hF hFcard hT hTF hTne hell).L = markSpace F T := rfl

omit [Fintype ι] in
@[simp] theorem markVertex_H {U : Finset E} {F T : Finset ι} (hUcard : U.card = k)
    (hU : inst.Legit U)
    (hUB : inst.LegitB U) (hF : F ⊆ reprSet inst U) (hFcard : F.card = ell - 1)
    (hT : T ⊆ reprSet inst U) (hTF : ∀ i ∈ T, i ∉ F) (hTne : T.Nonempty) (hell : 1 ≤ ell) :
    (markVertex hUcard hU hUB hF hFcard hT hTF hTne hell).H = inst.eqSpace U := rfl

/-- If the vertices for `T` and `T'` are in the same class, then `T ⊆ T'`.  Since the tuple is the
same, `X_F + ⟨1_T⟩ + H_U = X_F + ⟨1_{T'}⟩ + H_U` (§1); the `H_U` part vanishes because both sides
lie in `X_{reprSet}`, which `H_U` meets trivially (§3); and reading off a coordinate of `T`, which
lies outside `F`, puts it in `T'`. -/
theorem subset_of_mk_markVertex_eq {hthin : inst.PairwiseThin} {U : Finset E} {F T T' : Finset ι}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U)
    (hF : F ⊆ reprSet inst U) (hFcard : F.card = ell - 1)
    (hT : T ⊆ reprSet inst U) (hTF : ∀ i ∈ T, i ∉ F) (hTne : T.Nonempty)
    (hT' : T' ⊆ reprSet inst U) (hTF' : ∀ i ∈ T', i ∉ F) (hTne' : T'.Nonempty)
    (hell : 1 ≤ ell)
    (h : (FoldedVertex.mk (markVertex hUcard hU hUB hF hFcard hT hTF hTne hell) :
            FoldedVertex hthin k ell)
          = FoldedVertex.mk (markVertex hUcard hU hUB hF hFcard hT' hTF' hTne' hell)) :
    T ⊆ T' := by
  have hsup := sup_eq_of_mk_eq_mk (a := markVertex hUcard hU hUB hF hFcard hT hTF hTne hell)
    (b := markVertex hUcard hU hUB hF hFcard hT' hTF' hTne' hell) rfl h
  rw [markVertex_L, markVertex_L, markVertex_H] at hsup
  have hmemT : markVec T ∈ markSpace F T :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self (markVec T))
  have hmem : markVec T ∈ markSpace F T' ⊔ inst.eqSpace U := by
    rw [← hsup]
    exact Submodule.mem_sup_left hmemT
  obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.1 hmem
  -- the `H_U` part vanishes
  have hzc : z ∈ coordSpace (reprSet inst U) := by
    have hzeq : z = markVec T - w := eq_sub_of_add_eq' hwz
    rw [hzeq]
    exact Submodule.sub_mem _ (markVec_mem_coordSpace hT) (markSpace_le_coordSpace hF hT' hw)
  have hz0 : z = 0 := by
    have : z ∈ inst.eqSpace U ⊓ coordSpace (reprSet inst U) := ⟨hz, hzc⟩
    rw [eqSpace_inf_coordSpace_reprSet hU] at this
    exact this
  have hTw : markVec T ∈ markSpace F T' := by
    rw [hz0, add_zero] at hwz
    rw [← hwz]
    exact hw
  -- read off the coordinates
  obtain ⟨u, hu, y, hy, huy⟩ := Submodule.mem_sup.1 hTw
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  intro i hi
  have hui : u i = 0 := mem_coordSpace.1 hu i (hTF i hi)
  by_contra hiT'
  have hval := congrFun huy i
  rw [Pi.add_apply, hui, zero_add, Pi.smul_apply, markVec_apply, ite_eq_right hiT',
    smul_zero, markVec_apply, ite_eq_left hi] at hval
  exact zero_ne_one hval

variable [Fintype E]

instance instFiniteFoldedVertex {hthin : inst.PairwiseThin} :
    Finite (FoldedVertex hthin k ell) := by
  have : Finite (AVertex inst k ell) := instFiniteAVertex
  exact Quotient.finite _

/-! ## §5  The matching lower bound

Every legitimate `k`-tuple `U` carries `2 ^ (k - ℓ)` distinct classes, so the count is
exponential in the target parameter `k`, as the factor `2^{3kℓ}` of §6 allows.  The field `card_U`
keeps `|U|` equal to `k`; without it the same proof would apply to every legitimate `U`, however
large, and the count would be exponential in the instance size (§7). -/

open Boolean
open Classical in
/-- For a legitimate `k`-tuple `U` satisfying `LegitB` and `1 ≤ ℓ ≤ |U|`,
`2 ^ (|U| - ℓ) ≤ Nat.card (FoldedVertex hthin k ell)`.  Since `|U| = k`, this is `2 ^ (k - ℓ)`. -/
theorem two_pow_le_card_foldedVertex (hthin : inst.PairwiseThin) {U : Finset E}
    (hUcard : U.card = k) (hU : inst.Legit U) (hUB : inst.LegitB U) (hell : 1 ≤ ell)
    (hcard : ell ≤ U.card) :
    2 ^ (U.card - ell) ≤ Nat.card (FoldedVertex hthin k ell) := by
  classical
  have hrepr : (reprSet inst U).card = U.card := card_reprSet hU
  -- a fixed `(ℓ-1)`-element set of representatives
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq
    (show ell - 1 ≤ (reprSet inst U).card by omega)
  have hdiff : ((reprSet inst U) \ F).card = U.card - (ell - 1) := by
    rw [Finset.card_sdiff, hrepr, Finset.inter_eq_left.2 hFsub, hFcard]
  obtain ⟨i₀, hi₀⟩ : ((reprSet inst U) \ F).Nonempty := by
    rw [← Finset.card_pos, hdiff]; omega
  set S : Finset ι := ((reprSet inst U) \ F).erase i₀ with hS
  have hScard : S.card = U.card - ell := by
    rw [hS, Finset.card_erase_of_mem hi₀, hdiff]
    omega
  -- the family, defined for every `T` by clamping into `S`
  have hsub : ∀ T : Finset ι, insert i₀ (T ∩ S) ⊆ reprSet inst U := by
    intro T i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (Finset.mem_sdiff.1 hi₀).1
    · exact (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase
        (Finset.mem_inter.1 hi).2)).1
  have hnF : ∀ T : Finset ι, ∀ i ∈ insert i₀ (T ∩ S), i ∉ F := by
    intro T i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (Finset.mem_sdiff.1 hi₀).2
    · exact (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase
        (Finset.mem_inter.1 hi).2)).2
  have hne : ∀ T : Finset ι, (insert i₀ (T ∩ S)).Nonempty := fun T => ⟨i₀, Finset.mem_insert_self _ _⟩
  set G : Finset ι → FoldedVertex hthin k ell := fun T =>
    FoldedVertex.mk (markVertex hUcard hU hUB hFsub hFcard (hsub T) (hnF T) (hne T) hell) with hG
  have hi₀S : i₀ ∉ S := Finset.notMem_erase _ _
  have hinj : Set.InjOn G ↑S.powerset := by
    intro T₁ h₁ T₂ h₂ h
    have hs₁ : T₁ ⊆ S := Finset.mem_powerset.1 h₁
    have hs₂ : T₂ ⊆ S := Finset.mem_powerset.1 h₂
    have hkey : insert i₀ (T₁ ∩ S) = insert i₀ (T₂ ∩ S) :=
      Finset.Subset.antisymm
        (subset_of_mk_markVertex_eq hUcard hU hUB hFsub hFcard (hsub T₁) (hnF T₁) (hne T₁)
          (hsub T₂) (hnF T₂) (hne T₂) hell h)
        (subset_of_mk_markVertex_eq hUcard hU hUB hFsub hFcard (hsub T₂) (hnF T₂) (hne T₂)
          (hsub T₁) (hnF T₁) (hne T₁) hell h.symm)
    rw [Finset.inter_eq_left.2 hs₁, Finset.inter_eq_left.2 hs₂] at hkey
    have h₁' : (insert i₀ T₁).erase i₀ = T₁ := Finset.erase_insert (fun hc => hi₀S (hs₁ hc))
    have h₂' : (insert i₀ T₂).erase i₀ = T₂ := Finset.erase_insert (fun hc => hi₀S (hs₂ hc))
    rw [← h₁', ← h₂', hkey]
  have : Fintype (FoldedVertex hthin k ell) := Fintype.ofFinite _
  calc 2 ^ (U.card - ell)
      = S.powerset.card := by rw [Finset.card_powerset, hScard]
    _ ≤ (Finset.univ : Finset (FoldedVertex hthin k ell)).card :=
        Finset.card_le_card_of_injOn G (fun a _ => Finset.mem_univ _) hinj
    _ = Nat.card (FoldedVertex hthin k ell) := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]

/-! ## §6  Polynomial bound from the tuple cardinality

`AVertex` has the field `card_U : U.card = k`, so its tuple is a member of `𝒰 = legitTuples inst k`
(`aVertex_mem_legitTuples`).  So the hypothesis of `card_foldedVertex_le_of_small_representatives`
holds for every class, and `card_foldedVertex_le_poly` is the resulting bound

```
Nat.card (FoldedVertex hthin k ell) ≤ |E|^k · 2^{3kℓ} ,
```

a degree-`k` polynomial in the instance size at fixed `k`, `ell`.  Folding does not change tuples:
`FoldRel` is a relation between vertices with no intermediate tuples, and `reducedVertex`, from
which `repSpace` and the transitivity proof `foldRel_trans_of_regular` take their representatives,
keeps the tuple it is given (`reducedVertex_U`). -/

section Poly

omit [Fintype ι] [DecidableEq E] [Module.Finite F2 (Space ι)] in
/-- The tuple of an `A`-vertex is a member of `𝒰`, by its fields `card_U`, `legit` and `legitB`. -/
theorem aVertex_mem_legitTuples (a : AVertex inst k ell) : a.U ∈ legitTuples inst k :=
  mem_legitTuples.2 ⟨a.card_U, a.legit, a.legitB⟩

open Grassmann Boolean
open Classical in
/-- If every class has a representative whose tuple is in `legitTuples inst k`, then
`Nat.card Ã ≤ |E|^k · 2^{3kℓ}`: a degree-`k` polynomial in the instance size times a constant of
the target parameters, like the bounds for `nE` in §10.4 of
`UniqueGames.DKKMS.TheoremB.DenominatorSize`. -/
theorem card_foldedVertex_le_of_small_representatives (hthin : inst.PairwiseThin) (ell k : ℕ)
    (hrep : ∀ c : FoldedVertex hthin k ell, ∃ a : AVertex inst k ell,
      a.U ∈ legitTuples inst k ∧ (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) :
    Nat.card (FoldedVertex hthin k ell) ≤ (Fintype.card E) ^ k * 2 ^ (3 * k * ell) := by
  classical
  choose a ha hmk using hrep
  have : Fintype (FoldedVertex hthin k ell) := Fintype.ofFinite _
  set G : FoldedVertex hthin k ell → (_ : Finset E) × GrVertex ell (Space ι) := fun c =>
    ⟨(a c).U, ⟨(a c).L, (a c).finrank_L⟩⟩ with hG
  have hinj : Set.InjOn G ↑(Finset.univ : Finset (FoldedVertex hthin k ell)) := by
    intro c _ c' _ h
    rw [hG] at h
    injection h with h1 h2
    have h2' : ((a c).L : Submodule F2 (Space ι)) = (a c').L :=
      congrArg Subtype.val h2
    rw [← hmk c, ← hmk c', ThreeLin.AVertex.ext' h1 h2']
  have hmem : ∀ c : FoldedVertex hthin k ell,
      G c ∈ (legitTuples inst k).sigma fun U => zoom ell (⊥ : Submodule F2 (Space ι))
        (inst.varSpace U) := by
    intro c
    refine Finset.mem_sigma.2 ⟨ha c, ?_⟩
    exact mem_zoom.2 ⟨bot_le, (a c).L_le⟩
  have hzoom : ∀ U ∈ legitTuples inst k,
      (zoom ell (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).card ≤ 2 ^ (3 * k * ell) := by
    intro U hU
    have h := DenominatorSize.card_zoom_le_two_pow ell (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)
    rwa [finrank_varSpace (legit_of_mem_legitTuples hU), card_of_mem_legitTuples hU] at h
  calc Nat.card (FoldedVertex hthin k ell)
      = (Finset.univ : Finset (FoldedVertex hthin k ell)).card := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    _ ≤ ((legitTuples inst k).sigma fun U =>
          zoom ell (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).card :=
        Finset.card_le_card_of_injOn G (fun c _ => hmem c) hinj
    _ = ∑ U ∈ legitTuples inst k,
          (zoom ell (⊥ : Submodule F2 (Space ι)) (inst.varSpace U)).card := Finset.card_sigma _ _
    _ ≤ ∑ _U ∈ legitTuples inst k, 2 ^ (3 * k * ell) := Finset.sum_le_sum hzoom
    _ = (legitTuples inst k).card * 2 ^ (3 * k * ell) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Fintype.card E) ^ k * 2 ^ (3 * k * ell) :=
        Nat.mul_le_mul_right _ (DenominatorSize.card_legitTuples_le inst k)

/-- **The `A` side of the folded game is polynomial**: `Nat.card Ã ≤ |E|^k · 2^{3kℓ}`.  Every class
has a representative, `FoldedVertex.rep`, whose tuple is a legitimate `k`-tuple because `AVertex`
has the field `card_U`.  With `DenominatorSize.convertedBundled_foldedBundled_nA_eq` this bounds
both vertex counts of the emitted Unique Game by `|E|^k · 2^{3kℓ} + 1`. -/
theorem card_foldedVertex_le_poly (hthin : inst.PairwiseThin) (ell k : ℕ) :
    Nat.card (FoldedVertex hthin k ell) ≤ (Fintype.card E) ^ k * 2 ^ (3 * k * ell) :=
  card_foldedVertex_le_of_small_representatives hthin ell k
    fun c => ⟨c.rep, aVertex_mem_legitTuples _, FoldedVertex.mk_rep c⟩

open Classical in
/-- **The vertex counts of the emitted Unique Game are polynomial.**  By `card_foldedVertex_le_poly`
and `DenominatorSize.convertedBundled_foldedBundled_nA_eq`, the left vertex count (and by
`DenominatorSize.convertedBundled_foldedBundled_nB_eq` the right one) is at most
`|E|^k · 2^{3kℓ} + 1`, a degree-`k` polynomial in the source instance size at fixed `k`, `ell`.

The bounds for `nE`, `sA` and `sB` are in §10.4 and §10.6 of
`UniqueGames.DKKMS.TheoremB.DenominatorSize`. -/
theorem convertedBundled_foldedBundled_nA_le [Fintype (Space ι)]
    (hthin : inst.PairwiseThin) {β : ℝ}
    (h0 : 0 ≤ β) (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k)
    (hlk : ell + 2 < k)
    (hG : (foldedBundled hthin h0 h1 hne hell hlk).IsDTo1 2) {δ : ℝ} (hδ : 0 ≤ δ) :
    (WeightedUnique.convertedBundled (foldedBundled hthin h0 h1 hne hell hlk) hG δ hδ).nA
      ≤ (Fintype.card E) ^ k * 2 ^ (3 * k * ell) + 1 := by
  rw [DenominatorSize.convertedBundled_foldedBundled_nA_eq hthin h0 h1 hne hell hlk hG hδ]
  exact Nat.succ_le_succ (card_foldedVertex_le_poly hthin ell k)

end Poly

end FoldedVertexCount

/-! ## §7  The lower bound is attained

A `3`-Lin instance whose equations sit on pairwise disjoint variable triples satisfies every
hypothesis of §5 with `U = E` and `k = |E|`: it is pairwise thin, and `E` itself is legitimate in
both senses.  So at that choice of `k`, which depends on the instance and is therefore not one the
reduction makes, it has at least `2 ^ (|E| - ℓ)` folded left vertices on `3|E|` variables. -/

namespace BlockInst

variable (E : Type*) [DecidableEq E]

/-- The `3`-Lin instance on `E × Fin 3` whose `e`-th equation is the block `{e} × Fin 3`. -/
def blockInst : ThreeLin (E × Fin 3) E where
  vars e := Finset.univ.image fun j : Fin 3 => (e, j)
  card_vars e := by
    rw [Finset.card_image_of_injective _ fun j j' h => congrArg Prod.snd h]
    simp
  rhs _ := 0

variable {E}

@[simp] theorem mem_vars_blockInst {e : E} {p : E × Fin 3} :
    p ∈ (blockInst E).vars e ↔ p.1 = e := by
  simp only [blockInst, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨j, rfl⟩; rfl, fun h => ⟨p.2, by rw [← h]⟩⟩

theorem blockInst_disjoint {e e' : E} (h : e ≠ e') :
    Disjoint ((blockInst E).vars e) ((blockInst E).vars e') := by
  rw [Finset.disjoint_left]
  intro p hp hp'
  exact h ((mem_vars_blockInst.1 hp).symm.trans (mem_vars_blockInst.1 hp'))

theorem blockInst_pairwiseThin : (blockInst E).PairwiseThin := by
  intro e e' hne
  rw [Finset.disjoint_iff_inter_eq_empty.1 (blockInst_disjoint hne)]
  simp

theorem blockInst_legit (U : Finset E) : (blockInst E).Legit U :=
  fun _ _ _ _ hne => blockInst_disjoint hne

theorem blockInst_legitB (U : Finset E) : (blockInst E).LegitB U := by
  intro e _ e' _ hne x hx y hy f hxf hyf
  exact hne (((mem_vars_blockInst.1 hx).symm.trans (mem_vars_blockInst.1 hxf)).trans
    ((mem_vars_blockInst.1 hyf).symm.trans (mem_vars_blockInst.1 hy)))

/-- On `blockInst E` all of `E` is a legitimate tuple, so for `1 ≤ ℓ ≤ |E|` and `k = |E|` there are
at least `2 ^ (|E| - ℓ)` folded left vertices on `3|E|` variables.  The reduction never takes `k`
growing with the instance; this shows the count is exponential in `k`, and is exponential in the
instance size only when `k` grows with it. -/
theorem two_pow_le_card_foldedVertex_blockInst [Fintype E] {ell : ℕ} (hell : 1 ≤ ell)
    (hcard : ell ≤ Fintype.card E) :
    2 ^ (Fintype.card E - ell)
      ≤ Nat.card (FoldedVertex (blockInst_pairwiseThin (E := E)) (Fintype.card E) ell) := by
  have h := FoldedVertexCount.two_pow_le_card_foldedVertex
    (inst := blockInst E) blockInst_pairwiseThin (U := (Finset.univ : Finset E))
    (Finset.card_univ) (blockInst_legit _) (blockInst_legitB _) hell (by rwa [Finset.card_univ])
  rwa [Finset.card_univ] at h

omit [DecidableEq E] in
/-- The variable count of `blockInst E`: `n = 3|E|`, so the previous bound reads
`2 ^ (n/3 - ℓ)`. -/
theorem card_vars_blockInst [Fintype E] :
    Fintype.card (E × Fin 3) = 3 * Fintype.card E := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- Ten equations on thirty variables, at `k = 10`, `ℓ = 1`: at least `2^9 = 512` folded left
vertices.  `card_foldedVertex_le_poly` bounds the same number by `10^10 · 2^30`. -/
theorem two_pow_nine_le_card_foldedVertex_fin_ten :
    2 ^ 9 ≤ Nat.card (FoldedVertex (blockInst_pairwiseThin (E := Fin 10)) 10 1) := by
  have h := two_pow_le_card_foldedVertex_blockInst (E := Fin 10) (ell := 1) le_rfl
    (by simp)
  simpa using h

end BlockInst

namespace ThreeLin.FoldedEnumerate

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
  {inst : ThreeLin ι E}


/-! ## Length of the folded vertex lists

Two facts about the list.  The first bounds its length polynomially, the bound needed for the `nA`
field of the emitted game.  The second is an instance where the list is long, so `IsPVertex` and
`repList` are not vacuous. -/

section Payoff

variable [Module.Finite F2 (Space ι)]

/-- The list has at most `|E|^k · 2^{3kℓ}` entries: `FoldedVertexCount.card_foldedVertex_le_poly`
transferred to the list.  At fixed `k`, `ell` this is a degree-`k` polynomial in the number of
equations. -/
theorem foldedVertexList_length_le_poly (hthin : inst.PairwiseThin) (k ell : ℕ) :
    (foldedVertexList hthin k ell).length ≤ (Fintype.card E) ^ k * 2 ^ (3 * k * ell) := by
  rw [foldedVertexList_length hthin k ell]
  exact FoldedVertexCount.card_foldedVertex_le_poly hthin ell k

/-- The same, on the presented side. -/
theorem repList_length_le_poly (hthin : inst.PairwiseThin) (k ell : ℕ) :
    (repList hthin k ell).length ≤ (Fintype.card E) ^ k * 2 ^ (3 * k * ell) := by
  rw [repList_length hthin k ell]
  exact FoldedVertexCount.card_foldedVertex_le_poly hthin ell k

end Payoff

/-- On `BlockInst.blockInst (Fin 10)` (ten equations on thirty variables), at `k = 10`, `ℓ = 1`, the
list of classes has at least `2^9 = 512` entries, so `IsPVertex` is satisfiable.  This is
`BlockInst.two_pow_nine_le_card_foldedVertex_fin_ten` read through `foldedVertexList_length`. -/
theorem two_pow_nine_le_length_foldedVertexList_fin_ten :
    2 ^ 9 ≤ (foldedVertexList
      (UniqueGames.DKKMS.BlockInst.blockInst_pairwiseThin (E := Fin 10)) 10 1).length := by
  rw [foldedVertexList_length]
  exact UniqueGames.DKKMS.BlockInst.two_pow_nine_le_card_foldedVertex_fin_ten

end ThreeLin.FoldedEnumerate

end UniqueGames.DKKMS
