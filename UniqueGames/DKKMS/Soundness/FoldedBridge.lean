import UniqueGames.DKKMS.Reduction.FoldedGame
import UniqueGames.DKKMS.Soundness.LemS

/-!
# DKKMS Section 5.2: the bridge from `G_folded` to invariant unfolded tables

The soundness lemma of DKKMS §5.2 (`lem_s`) is stated for a pair of tables `(A, B)` for
`G_unfolded` whose `A`-side is `(H_U, h_U)`-**invariant** in the sense of
`Occurrence.IsInvariant`, because that is how the paper's proof starts:

> Fix an assignment to `G_folded` of value `δ`.  … By the definitions the table `F_U[·]` is
> invariant under `(H_U, h_U)`.

This file connects an assignment of `G_folded` to such a pair, in two halves.

1. **`unfoldTable`** turns a folded `A`-side labelling `σ : ∀ 𝒞, LocalFun R_𝒞` into an ordinary
   table `A : Finset E → Assignment ℓ (X)`, by unfolding at `(U, L)` whenever `(U,L)` is a vertex
   of the paper's `A`, and by the *global* functional `⟪w_U, ·⟫` otherwise.  The junk branch is
   not arbitrary: `h_U` is by construction the restriction of `⟪w_U,·⟫` (`ThreeLin.eqFun`), so
   the junk branch is itself `(H_U,h_U)`-invariant, which is what makes
   `isInvariant_unfoldTable` hold at *every* `L`, as `IsInvariant` demands.

2. **`goodMass_mul_value_le_unfoldedValue`** compares the two values.  The naive
   `G_folded.value ≤ unfoldedValue` is false, because `foldedGame`'s weight is renormalized by
   the kept mass (`UniqueGames/DKKMS/ERRATA.md` E233: the paper's edge distribution is
   implicitly conditioned on `L ∩ H_U = {0}` and the paper never renormalizes).  The true inequality
   carries that factor, and `value_le_unfoldedValue_add` is the usable form: the unfolded value
   loses at most the discarded mass, which `badEdgeWeight_small` bounds by `2^{ℓ+2}/2^k`.

`foldedValue_bridge` combines the two halves: an assignment of `G_folded` of value `≥ δ` yields a
pair of tables with an invariant `A` side and unfolded value `≥ δ - 2^{ℓ+2}/2^k`, which is
the hypothesis the soundness lemma takes.
-/

noncomputable section

namespace UniqueGames.DKKMS

open ConstantRegime Grassmann.Pseudorandom

open scoped BigOperators
open Grassmann Boolean

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}

/-! ## When a pair `(U, L)` is a vertex of `A` -/

/-- The data making `(U, L)` a vertex of the paper's

```
A = { (U, L) | U ∈ 𝒰, L ∈ Gr(X_U, ℓ), L ∩ H_U = {0} } .
```

`AVertex` is the same information as a structure; this is its `Prop`-valued form, so that it can
be branched on. -/
structure IsAData (inst : ThreeLin ι E) (k : ℕ) (U : Finset E) (L : GrVertex ell (Space ι)) :
    Prop where
  /-- `U` is a `k`-tuple — the paper's `U ∈ 𝒰`. -/
  card : U.card = k
  /-- Legitimacy condition (a). -/
  legit : inst.Legit U
  /-- Legitimacy condition (b). -/
  legitB : inst.LegitB U
  /-- `L ⊆ X_U`. -/
  le : (L : Submodule F2 (Space ι)) ≤ inst.varSpace U
  /-- `L ∩ H_U = {0}`. -/
  inf : (L : Submodule F2 (Space ι)) ⊓ inst.eqSpace U = ⊥

/-- The `A`-vertex determined by such a pair. -/
def aVertexOfData {U : Finset E} {L : GrVertex ell (Space ι)} (h : IsAData inst k U L) :
    AVertex inst k ell where
  U := U
  card_U := h.card
  legit := h.legit
  legitB := h.legitB
  L := (L : Submodule F2 (Space ι))
  finrank_L := L.2
  L_le := h.le
  L_inf := h.inf

omit [DecidableEq E] [Fintype E] in
/-- **Being a vertex of `A` depends on `L` only through `L + H_U`.**  This is what makes the
unfolded table invariant: `IsInvariant` quantifies over a whole coset `L + H_U`, and either every
member of it is a vertex of `A` or none is.

The `L ∩ H_U = {0}` clause transfers by a rank count (`inf_eq_bot_of_sup_eq`): `L` and `L'` have
the same dimension and the same span with `H_U`. -/
theorem IsAData.of_sup_eq {U : Finset E} {L L' : GrVertex ell (Space ι)} (h : IsAData inst k U L)
    (hsup : (L' : Submodule F2 (Space ι)) ⊔ inst.eqSpace U
      = (L : Submodule F2 (Space ι)) ⊔ inst.eqSpace U) :
    IsAData inst k U L' where
  card := h.card
  legit := h.legit
  legitB := h.legitB
  le := (le_sup_left.trans (le_of_eq hsup)).trans (sup_le h.le (inst.eqSpace_le_varSpace U))
  inf := inf_eq_bot_of_sup_eq hsup.symm (L'.2.trans L.2.symm) h.inf

/-! ## Unfolding a folded `A`-side labelling -/

variable {hthin : inst.PairwiseThin}

/-- The unfolding of a folded assignment, factored through the *whole* coset `L + H_U`: this is
the paper's `σ̃_U`, seen on `L + H_U` rather than on `R + H_U`.  The two spaces coincide
(`sup_eq_of_mk_eq`), and it is this presentation that `IsInvariant` asks for. -/
def cosetFun {c : FoldedVertex hthin k ell} (σ : LocalFun c.repSpace) {a : AVertex inst k ell}
    (h : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) : LocalFun (a.L ⊔ a.H) :=
  resLE (le_of_eq (FoldedVertex.sup_eq_of_mk_eq h))
    (unfoldFull (FoldedVertex.repSpace_inf h) σ)

omit [Fintype E] in
/-- The unfolding at a member of the class is the restriction of `cosetFun` to that member. -/
theorem resLE_cosetFun {c : FoldedVertex hthin k ell} (σ : LocalFun c.repSpace)
    {a : AVertex inst k ell} (h : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) :
    resLE (le_sup_left : a.L ≤ a.L ⊔ a.H) (cosetFun σ h) = FoldedVertex.unfold σ h := by
  rw [cosetFun, resLE_trans]
  rfl

omit [Fintype E] in
/-- `cosetFun` respects the side condition: it restricts to `h_U` on `H_U`, because the
`(H_U,h_U)`-extension does. -/
theorem resLE_cosetFun_eqSpace {c : FoldedVertex hthin k ell} (σ : LocalFun c.repSpace)
    {a : AVertex inst k ell} (h : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) :
    resLE (le_sup_right : a.H ≤ a.L ⊔ a.H) (cosetFun σ h) = inst.eqFun a.U := by
  rw [cosetFun, resLE_trans]
  exact extend_restrict_right (FoldedVertex.repSpace_inf h) σ (inst.eqFun a.U)

omit [Fintype E] in
/-- Unfolding does not depend on which name of the class is used.  The two proofs of membership
are propositions, so the only content is `subst`ing the equality of classes. -/
theorem unfold_congr_class {c₁ c₂ : FoldedVertex hthin k ell} (hc : c₁ = c₂)
    (σ : ∀ c : FoldedVertex hthin k ell, LocalFun c.repSpace) {a : AVertex inst k ell}
    (h₁ : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c₁)
    (h₂ : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c₂) :
    FoldedVertex.unfold (σ c₁) h₁ = FoldedVertex.unfold (σ c₂) h₂ := by
  subst hc
  rfl

open Grassmann Boolean
open Classical in
/-- **The `A`-side table of a folded assignment.**  At a pair `(U, L)` that *is* a vertex of `A`
this is the paper's unfolding `σ̃_U|_L`; at any other pair it is the restriction of the global
functional `⟪w_U, ·⟫` whose restriction to `H_U` is `h_U` by construction (`ThreeLin.eqFun`).

The junk branch is forced: `IsInvariant` is a statement about *every* `ℓ`-space meeting `H_U`
trivially, including those outside `X_U`, where the folded game says nothing.  Choosing a global
functional there — rather than, say, `0` — is what keeps the table invariant off `X_U` as well. -/
def unfoldTable (hthin : inst.PairwiseThin)
    (σ : ∀ c : FoldedVertex hthin k ell, LocalFun c.repSpace)
    (U : Finset E) (L : GrVertex ell (Space ι)) : VertexFun L :=
  if h : IsAData inst k U L then
    FoldedVertex.unfold (σ (FoldedVertex.mk (aVertexOfData h))) rfl
  else globalRes (dotFun (inst.rhsWitness U)) (L : Submodule F2 (Space ι))

open Grassmann
omit [Fintype E] in
open Classical in
theorem unfoldTable_of_isAData (σ : ∀ c : FoldedVertex hthin k ell, LocalFun c.repSpace)
    {U : Finset E} {L : GrVertex ell (Space ι)} (h : IsAData inst k U L) :
    unfoldTable hthin σ U L
      = FoldedVertex.unfold (σ (FoldedVertex.mk (aVertexOfData h))) rfl := by
  rw [unfoldTable]
  exact dite_eq_left h

open Grassmann Boolean
omit [Fintype E] in
open Classical in
theorem unfoldTable_of_not_isAData (σ : ∀ c : FoldedVertex hthin k ell, LocalFun c.repSpace)
    {U : Finset E} {L : GrVertex ell (Space ι)} (h : ¬ IsAData inst k U L) :
    unfoldTable hthin σ U L
      = globalRes (dotFun (inst.rhsWitness U)) (L : Submodule F2 (Space ι)) := by
  rw [unfoldTable]
  exact dite_eq_right h

open Grassmann
omit [Fintype E] in
open Classical in
/-- **The unfolding claim of §4.2, as an evaluation law for the unfolded table.**  If the same
`ell`-space is a valid `A`-vertex for two tuples, unfolding a folded assignment at either tuple
gives the same local function on that space.

This is the cross-tuple identity used when the paper defines `F_V[L] := A(U,L)` for any
`U ⊇ V`.  It is stronger than per-tuple invariance: the two vertices lie in the same folded
class, and `generalPosition` supplies the joint transversality needed by `unfold_agree`. -/
theorem unfoldTable_eq_of_isAData
    (σ : ∀ c : FoldedVertex hthin k ell, LocalFun c.repSpace)
    {U₁ U₂ : Finset E} {L : GrVertex ell (Space ι)}
    (h₁ : IsAData inst k U₁ L) (h₂ : IsAData inst k U₂ L) :
    unfoldTable hthin σ U₁ L = unfoldTable hthin σ U₂ L := by
  let a₁ := aVertexOfData h₁
  let a₂ := aVertexOfData h₂
  let c : FoldedVertex hthin k ell := FoldedVertex.mk a₁
  have hrel : FoldRel a₂ a₁ := by
    unfold FoldRel
    dsimp [a₁, a₂, aVertexOfData]
  have hcls : (FoldedVertex.mk a₂ : FoldedVertex hthin k ell) = c := by
    exact FoldedVertex.mk_eq_mk_iff.2 hrel
  have hagree : FoldedVertex.unfold (σ c) (a := a₁) rfl
      = FoldedVertex.unfold (σ c) (a := a₂) hcls := by
    have h := FoldedVertex.unfold_agree (σ c) (a := a₁) (b := a₂) rfl hcls
      (generalPosition c a₁ a₂ rfl hcls) (D := L) le_rfl le_rfl
    simpa [a₁, a₂, aVertexOfData] using h
  have htransport : FoldedVertex.unfold (σ (FoldedVertex.mk a₂)) (a := a₂) rfl
      = FoldedVertex.unfold (σ c) (a := a₂) hcls :=
    unfold_congr_class hcls σ rfl hcls
  rw [unfoldTable_of_isAData σ h₁, unfoldTable_of_isAData σ h₂]
  exact hagree.trans htransport.symm

open Classical in
/-- **The paper's canonical `ell`-space table after folding.**  At `L`, choose any tuple for
which `(U,L)` is a valid `A`-vertex and read the unfolding there.  The unfolding claim of §4.2
makes the choice immaterial.  If no valid parent exists, the value is irrelevant to the folded game
and is set to zero.

For a restriction variable set `V`, the paper's `F_V` is the restriction of this table to
`Gr(X_V, ell)`.  The soundness proof only uses the table on the carrier where the current tuple is a
valid parent; the complementary conditional window is bounded separately. -/
def foldedWindowTable (hthin : inst.PairwiseThin)
    (σ : ∀ c : FoldedVertex hthin k ell, LocalFun c.repSpace) : Assignment ell (Space ι) :=
  fun L =>
    if h : ∃ U : Finset E, IsAData inst k U L then
      unfoldTable hthin σ h.choose L
    else 0

open Grassmann Boolean
open Classical in
/-- A valid parent evaluates the canonical folded-window table.  This is the precise
choice-independence identity used in the proof of the soundness lemma when it writes
`F_V[L] := A(U,L)` for an arbitrary parent tuple. -/
theorem foldedWindowTable_eq_unfoldTable
    (σ : ∀ c : FoldedVertex hthin k ell, LocalFun c.repSpace)
    {U : Finset E} {L : GrVertex ell (Space ι)} (hU : IsAData inst k U L) :
    foldedWindowTable hthin σ L = unfoldTable hthin σ U L := by
  let hex : ∃ U' : Finset E, IsAData inst k U' L := ⟨U, hU⟩
  rw [foldedWindowTable, dite_eq_left hex]
  exact unfoldTable_eq_of_isAData σ (Classical.choose_spec hex) hU

/-! ## The unfolded table is `(H_U, h_U)`-invariant -/

omit [Fintype E] in
set_option maxHeartbeats 1000000 in
/-- **The `A`-side of an unfolded folded assignment is `(H_U, h_U)`-invariant** (the paper's
Definition (Invariant assignment), §3).  This is the paper's

> By the definitions the table `F_U[·]` is invariant under `(H_U, h_U)`,

and it is the hypothesis the soundness lemma takes.

The proof splits on whether `(U,L)` is a vertex of `A`.

* If it is, the single function on `L + H_U` is `cosetFun` — the `(H_U,h_U)`-extension of the
  class label, read on `L + H_U = R + H_U`.  Every `L'` in the same coset is again a vertex of
  `A` (`IsAData.of_sup_eq`) and lies in the *same* class (`foldRel_of_sup_eq`), so its table
  entry is a restriction of the same function.
* If it is not, then no `L'` in the coset is either (same lemma, run backwards), and the whole
  coset is labelled by one global functional, which restricts to `h_U` on `H_U` by definition of
  `eqFun`.

Note that the hypothesis `L ∩ H_U = {0}` of `IsInvariant` is *not* enough to put `(U,L)` in `A`
— `L ⊆ X_U` and legitimacy of `U` are also needed — which is exactly why the junk branch has to
be invariant too. -/
theorem isInvariant_unfoldTable (σ : ∀ c : FoldedVertex hthin k ell, LocalFun c.repSpace)
    (U : Finset E) :
    IsInvariant (unfoldTable hthin σ U) (inst.sideCondition U) := by
  classical
  intro L _
  by_cases hA : IsAData inst k U L
  · -- the coset of an `A`-vertex
    refine ⟨cosetFun (σ (FoldedVertex.mk (aVertexOfData hA))) rfl, ?_, ?_⟩
    · exact resLE_cosetFun_eqSpace (σ (FoldedVertex.mk (aVertexOfData hA))) rfl
    · intro L' hL'
      have hA' : IsAData inst k U L' := hA.of_sup_eq hL'
      have hcls : (FoldedVertex.mk (aVertexOfData hA') : FoldedVertex hthin k ell)
          = FoldedVertex.mk (aVertexOfData hA) :=
        FoldedVertex.mk_eq_mk_iff.2 (foldRel_of_sup_eq rfl hL')
      rw [unfoldTable_of_isAData σ hA', unfold_congr_class hcls σ rfl hcls,
        FoldedVertex.unfold, unfoldAt, cosetFun]
      -- both sides are the same restriction of the same `(H_U,h_U)`-extension: the two
      -- inclusion proofs are propositions, and `L' ⊆ L + H_U ⊆ R + H_U` factors the restriction
      rfl
  · -- the junk coset
    refine ⟨globalRes (dotFun (inst.rhsWitness U))
      ((L : Submodule F2 (Space ι)) ⊔ (inst.sideCondition U).H), ?_, ?_⟩
    · rw [resLE_globalRes]
      rfl
    · intro L' hL'
      have hA' : ¬ IsAData inst k U L' := fun hc => hA (hc.of_sup_eq hL'.symm)
      rw [unfoldTable_of_not_isAData σ hA', resLE_globalRes]

/-! ## The `B`-side table -/

open Grassmann Boolean
open Classical in
/-- **The `B`-side table of a folded assignment.**  The folded game's right vertices are the
structure `BVertex`, which bundles `L' ⊆ X_V` with `V`; the tables the soundness lemma speaks about
are indexed by `(V, L')` with no such constraint, so the entries at unconstrained pairs are junk. -/
def bTable (σB : ∀ b : BVertex ι ell, LocalFun b.L) (V : Finset ι)
    (Lp : GrVertex (ell - 1) (Space ι)) : VertexFun Lp :=
  if h : (Lp : Submodule F2 (Space ι)) ≤ coordSpace V then
    σB ⟨V, (Lp : Submodule F2 (Space ι)), Lp.2, h⟩
  else 0

open Boolean Grassmann
omit [Fintype ι] in
open Classical in
theorem bTable_of_le (σB : ∀ b : BVertex ι ell, LocalFun b.L) {V : Finset ι}
    {Lp : GrVertex (ell - 1) (Space ι)} (h : (Lp : Submodule F2 (Space ι)) ≤ coordSpace V) :
    bTable σB V Lp = σB ⟨V, (Lp : Submodule F2 (Space ι)), Lp.2, h⟩ := by
  rw [bTable, dite_eq_left h]

/-! ## Comparing the two values -/

variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- On a good edge, `(U, L)` is a vertex of `A`: `goodEdges` adds exactly the missing clause
`L ∩ H_U = {0}` to `edgeSupport`. -/
theorem isAData_of_mem_goodEdges {x : EdgeIndex ι E ell} (hx : x ∈ goodEdges inst ell k) :
    IsAData inst k x.1.1 x.2.2 where
  card := card_of_mem_legitTuples (mem_legitTuples_of_mem_edgeSupport (mem_goodEdges.1 hx).1)
  legit := legit_of_mem_legitTuples (mem_legitTuples_of_mem_edgeSupport (mem_goodEdges.1 hx).1)
  legitB := legitB_of_mem_legitTuples (mem_legitTuples_of_mem_edgeSupport (mem_goodEdges.1 hx).1)
  le := varSpace_of_mem_edgeSupport (mem_goodEdges.1 hx).1
  inf := (mem_goodEdges.1 hx).2

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The folded constraint implies the unfolded one.**  On a good edge the folded aggregate
constraint holds at every member of the class, in particular at the edge's own left endpoint,
where it *is* the unfolded constraint `σ|_{L'} = σ'`. -/
theorem unfoldedAccepts_of_accepts
    (σ : ∀ c : FoldedVertex hthin k ell, LocalFun c.repSpace)
    (σB : ∀ b : BVertex ι ell, LocalFun b.L) {x : EdgeIndex ι E ell}
    (hx : x ∈ goodEdges inst ell k)
    (h : (foldedEdgeOf hthin hx).Accepts (σ (FoldedVertex.mk (aVertexOf hx))) (σB (bVertexOf hx))) :
    unfoldedAccepts inst ell (unfoldTable hthin σ) (bTable σB) x := by
  classical
  have hnest := le_of_mem_edgeSupport (inst := inst) (k := k) (mem_goodEdges.1 hx).1
  refine ⟨hnest, ?_⟩
  have hA : IsAData inst k x.1.1 x.2.2 := isAData_of_mem_goodEdges hx
  have hres := ((foldedEdgeOf hthin hx).accepts_iff _ _).1 h
  rw [unfoldTable_of_isAData σ hA,
    bTable_of_le σB (coordSpace_of_mem_edgeSupport (mem_goodEdges.1 hx).1)]
  exact hres

variable {β : ℝ} {h0 : 0 ≤ β} {h1 : β ≤ 1}
  {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k} {hlk : ell + 2 < k}

open Classical in
/-- **The value comparison, exact form.**  `G_folded`'s weight is `G_unfolded`'s renormalized by
the kept mass, so the folded value is *inflated* by `1/goodMass`; the inequality carries that
factor.  See `UniqueGames/DKKMS/ERRATA.md` E233: the paper conditions on `L ∩ H_U = {0}`
without saying so and never renormalizes. -/
theorem goodMass_mul_value_le_unfoldedValue
    (c : (foldedGame hthin β h0 h1 hne hell hlk).Assignment) :
    goodMass inst β ell k * (foldedGame hthin β h0 h1 hne hell hlk).value c
      ≤ unfoldedValue inst β ell k (unfoldTable hthin c.labelA) (bTable c.labelB) := by
  classical
  have hpos := goodMass_pos (inst := inst) (β := β) (ell := ell) (k := k) h0 h1 hne hell hlk
  -- rewrite the folded value as a sum over the good edges
  have hval : goodMass inst β ell k * (foldedGame hthin β h0 h1 hne hell hlk).value c
      = ∑ x ∈ validGoodEdges inst ell k, edgeWeight inst β ell k x.1 *
          (if (foldedGame hthin β h0 h1 hne hell hlk).Satisfies c x then (1 : ℝ) else 0) := by
    rw [WeightedGame.value, wexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [foldedGame_weight]
    field_simp
  rw [hval]
  -- pointwise: the folded constraint implies the unfolded one
  have hstep : ∀ x ∈ validGoodEdges inst ell k,
      edgeWeight inst β ell k x.1 *
        (if (foldedGame hthin β h0 h1 hne hell hlk).Satisfies c x then (1 : ℝ) else 0)
      ≤ edgeWeight inst β ell k x.1 *
        (if unfoldedAccepts inst ell (unfoldTable hthin c.labelA) (bTable c.labelB) x.1
          then (1 : ℝ) else 0) := by
    intro x _
    refine mul_le_mul_of_nonneg_left ?_ (edgeWeight_nonneg h0 h1 k _)
    by_cases hs : (foldedGame hthin β h0 h1 hne hell hlk).Satisfies c x
    · rw [ite_eq_left hs, ite_eq_left (unfoldedAccepts_of_accepts c.labelA c.labelB x.2 hs)]
    · rw [ite_eq_right hs]
      split <;> norm_num
  refine le_trans (Finset.sum_le_sum hstep) ?_
  -- the dropped indices carry no mass, so widening back to all good edges is free
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_) ?_
  · intro x _ _
    refine mul_nonneg (edgeWeight_nonneg h0 h1 k _) ?_
    split <;> norm_num
  -- and the good edges are a subset of the support
  have hattach : ∑ x ∈ (Finset.univ : Finset (GoodEdge inst ell k)), edgeWeight inst β ell k x.1 *
        (if unfoldedAccepts inst ell (unfoldTable hthin c.labelA) (bTable c.labelB) x.1
          then (1 : ℝ) else 0)
      = ∑ x ∈ goodEdges inst ell k, edgeWeight inst β ell k x *
        (if unfoldedAccepts inst ell (unfoldTable hthin c.labelA) (bTable c.labelB) x
          then (1 : ℝ) else 0) := by
    rw [← Finset.attach_eq_univ]
    exact Finset.sum_attach (goodEdges inst ell k) fun x => edgeWeight inst β ell k x *
      (if unfoldedAccepts inst ell (unfoldTable hthin c.labelA) (bTable c.labelB) x
        then (1 : ℝ) else 0)
  rw [hattach, unfoldedValue]
  refine Finset.sum_le_sum_of_subset_of_nonneg goodEdges_subset fun x _ _ => ?_
  refine mul_nonneg (edgeWeight_nonneg h0 h1 k _) ?_
  split <;> norm_num

/-- The arithmetic of the renormalization: if `m·v ≤ u` with `v ∈ [0,1]` and `1 - m ∈ [0, B]`,
then `v ≤ u + B`. -/
theorem value_le_add_of_mul_le {v m u B : ℝ} (hv1 : v ≤ 1) (hmv : m * v ≤ u)
    (hm0 : 0 ≤ 1 - m) (hmB : 1 - m ≤ B) : v ≤ u + B := by
  nlinarith

open Classical in
/-- **The value comparison, usable form.**  Unfolding a folded assignment costs at most the mass
of the edges the folded game discards, and `badEdgeWeight_small` bounds that by `2^{ℓ+2}/2^k`.

This is the inequality the soundness lemma needs: a folded assignment of value `≥ δ` produces a
pair of tables of unfolded value `≥ δ - 2^{ℓ+2}/2^k`, and in the regime of the soundness lemma
(`ℓ` fixed, `k → ∞`) the loss is negligible. -/
theorem value_le_unfoldedValue_add
    (c : (foldedGame hthin β h0 h1 hne hell hlk).Assignment) :
    (foldedGame hthin β h0 h1 hne hell hlk).value c
      ≤ unfoldedValue inst β ell k (unfoldTable hthin c.labelA) (bTable c.labelB)
        + (2 : ℝ) ^ (ell + 2) / 2 ^ k := by
  classical
  have hsum := goodMass_add_badMass (inst := inst) (β := β) (ell := ell) (k := k) h0 h1 hne hell
  have hbad := badEdgeWeight_small inst β h0 h1 ell k hell
  have hbad0 : 0 ≤ ∑ x ∈ badEdges inst ell k, edgeWeight inst β ell k x :=
    Finset.sum_nonneg fun x _ => edgeWeight_nonneg h0 h1 k x
  refine value_le_add_of_mul_le
    ((foldedGame hthin β h0 h1 hne hell hlk).value_le_one c)
    (goodMass_mul_value_le_unfoldedValue c) (by linarith) (by linarith)

/-! ## The bridge -/

open Grassmann
open Classical in
/-- **The folded → unfolded bridge.**  An assignment to `G_folded` of value at least `δ` yields a
pair of tables for `G_unfolded` whose `A`-side is `(H_U, h_U)`-invariant for every `U` and whose
unfolded value is at least `δ - 2^{ℓ+2}/2^k`.

This is the shape of the soundness lemma's hypothesis, so `lem_s` applies to `G_folded` up to
the `2^{ℓ+2}/2^k` loss, which is the renormalization of `UniqueGames/DKKMS/ERRATA.md` E233 and is
absorbed by taking `k` large at fixed `ℓ`, as the soundness lemma does. -/
theorem foldedValue_bridge (c : (foldedGame hthin β h0 h1 hne hell hlk).Assignment) {δ : ℝ}
    (hδ : δ ≤ (foldedGame hthin β h0 h1 hne hell hlk).value c) :
    ∃ (A : Finset E → ∀ L : GrVertex ell (Space ι), VertexFun L)
      (B : Finset ι → ∀ Lp : GrVertex (ell - 1) (Space ι), VertexFun Lp),
      (∀ U : Finset E, IsInvariant (A U) (inst.sideCondition U)) ∧
        δ - (2 : ℝ) ^ (ell + 2) / 2 ^ k ≤ unfoldedValue inst β ell k A B := by
  refine ⟨unfoldTable hthin c.labelA, bTable c.labelB,
    fun U => isInvariant_unfoldTable c.labelA U, ?_⟩
  have := value_le_unfoldedValue_add (hthin := hthin) (h0 := h0) (h1 := h1) (hne := hne)
    (hell := hell) (hlk := hlk) c
  linarith

end ThreeLin

end UniqueGames.DKKMS
