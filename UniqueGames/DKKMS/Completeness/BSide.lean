import UniqueGames.DKKMS.Completeness.ClassAssignment

/-!
# DKKMS Section 5.1: the `B` side of the completeness lemma

The completeness proof of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the
2-to-1 Games Conjecture?* (Lemma (Completeness), Section 5.1), assigns *both* sides of
`G_unfolded` by the same recipe:

> Instead, we assign all `(U,L)` except those for which `I_U(L)` contains some equation from
> `Eq'`.  Similarly we assign all `(V,L')` except those for which `I_V(L')` contains some
> equation from `Eq'`. …
> Note that if `(U,L)` is assigned then so is `(V,L')` since `V ⊆ U` and `L' ⊆ L` implies that
> `I_U(L) ⊇ I_V(L')`.

The `B` vertices carry a variable set `V` rather than a tuple of equations.  The singled-out
set is nevertheless expressible directly from `V`.  The paper defines it by

> For each `i ∈ U` there is a single equation containing `i` whose variables are contained in `U`,

i.e. it refers to the *variable set* of the tuple and to the equations lying inside it.  So the
`B`-side notion is `varSingledSet`: the coordinates singled out by a vector of `L'` with respect
to an equation *all of whose variables survive into `V`*.

The main question is whether `{e | vars e ⊆ V}` can contain equations outside
`U`: three variables of `V` coming from three *different* equations of `U` would, a priori, be
allowed to form a further equation of the instance, since regularity only forbids two distinct
equations from sharing two variables.  `mem_of_vars_subset` rules this out: legitimacy condition
(b) forbids two variables from different equations of `U` co-occurring in *any* equation of the
instance, so an equation inside `V ⊆ vars(U)` has all three variables inside a single `e ∈ U`,
and `PairwiseThin` then forces it to *be* `e`.  This is the same argument as
`mem_of_vars_subset_singledSet`, with `V` in place of `I_U(L)`.

Consequently the `B`-side statements follow from the `A`-side results at the sub-tuple
`U_V = {e ∈ U | vars e ⊆ V}` (`restrTuple`), which is again legitimate; `varSingledSet` *is*
`singledSet` at `U_V` (`singledSet_restrTuple`).  Thus `AssignableB` and the local repair follow
by applying the same argument to this sub-tuple.

## Label consistency and the repair construction

`decompRes_eq_of_restriction` (module `UniqueGames.DKKMS.Completeness.LabelConsistency`) proves
that the canonical decomposition-based `B` label agrees with the restricted `A` label for valid
restrictions.  The restriction structure matters: each equation is kept whole or reduced to one
variable (`restrictVars_inter_vars`, `weightOn_le_one_of_some` below).  A decomposition need not
exist for an arbitrary `(V,L')`, and two admissible repair witnesses can differ on `L'` when
`I_V(L')` is strictly smaller than `I_U(L)`, so the existential repair
`exists_localSatB_of_assignableB` alone does not give a canonical label.
-/

noncomputable section

namespace UniqueGames.DKKMS


namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E}

/-! ## The equations that survive into `V` -/
omit [Fintype ι] in

/-- **There are no unexpected equations inside `V`.**  If every variable of `V` is a variable of
the legitimate tuple `U`, then an equation of the instance all of whose variables lie in `V`
belongs to `U`.

This is what makes the paper's `I_V(L')` a function of the variable set alone: "the unique
equation containing `i` whose variables are contained in `V`" is unambiguous, and it is an
equation of `U`.

The proof is `mem_of_vars_subset_singledSet`'s, with `V` in place of `I_U(L)`: two distinct
variables of `e` lie in equations `f, g ∈ U`; legitimacy condition (b) forbids `f ≠ g`, and then
`f` shares two variables with `e`, so `PairwiseThin` gives `e = f ∈ U`. -/
theorem mem_of_vars_subset {U : Finset E} {V : Finset ι} (hthin : inst.PairwiseThin)
    (hb : inst.LegitB U) (hV : V ⊆ U.biUnion inst.vars) {e : E} (he : inst.vars e ⊆ V) :
    e ∈ U := by
  classical
  have hcard : 1 < (inst.vars e).card := by
    rw [inst.card_vars e]
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 hcard
  have hmem : ∀ {x : ι}, x ∈ inst.vars e → ∃ f ∈ U, x ∈ inst.vars f :=
    fun hx => Finset.mem_biUnion.1 (hV (he hx))
  obtain ⟨f, hf, hpf⟩ := hmem hp
  obtain ⟨g, hg, hqg⟩ := hmem hq
  by_cases hfg : f = g
  · -- a single equation of `U` meets `e` twice, so it *is* `e`
    subst hfg
    by_contra hne
    have h2 := two_le_card_inter hpq hp hpf hq hqg
    have h1 := hthin e f (fun hh => hne (hh ▸ hf))
    omega
  · -- two equations of `U` supplying variables that co-occur in `e` is forbidden by (b)
    exact absurd (hb f hf g hg hfg p hpf q hqg e hp hq) (by simp)

open Classical in
/-- `U_V`, the sub-tuple of `U` surviving whole into `V`.  By `mem_of_vars_subset` this *is* the
set of all equations of the instance lying inside `V`. -/
def restrTuple (inst : ThreeLin ι E) (U : Finset E) (V : Finset ι) : Finset E :=
  U.filter fun e => inst.vars e ⊆ V

omit [Fintype ι] [DecidableEq E] in
open Classical in
theorem mem_restrTuple {U : Finset E} {V : Finset ι} {e : E} :
    e ∈ restrTuple inst U V ↔ e ∈ U ∧ inst.vars e ⊆ V := by
  classical
  rw [restrTuple, Finset.mem_filter]

omit [Fintype ι] [DecidableEq E] in
open Classical in
theorem restrTuple_subset {U : Finset E} {V : Finset ι} : restrTuple inst U V ⊆ U :=
  Finset.filter_subset _ _

omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- A sub-tuple of a legitimate tuple is legitimate. -/
theorem legit_restrTuple {U : Finset E} {V : Finset ι} (hU : inst.Legit U) :
    inst.Legit (restrTuple inst U V) :=
  fun e he e' he' hne =>
    hU e (restrTuple_subset he) e' (restrTuple_subset he') hne

open Boolean
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- Legitimacy condition (b) also passes to a sub-tuple. -/
theorem legitB_restrTuple {U : Finset E} {V : Finset ι} (hb : inst.LegitB U) :
    inst.LegitB (restrTuple inst U V) :=
  fun e he e' he' hne x hx y hy f hxf hyf =>
    hb e (restrTuple_subset he) e' (restrTuple_subset he') hne x hx y hy f hxf hyf

/-! ## `I_V(L')` -/

/-- **The `B`-side singled-out condition.**  The paper's `I_V(x)`, read off the variable set:
the equation witnessing that `i` is singled out is required to lie *inside* `V`, which is the
paper's "the unique equation containing `i` whose variables are contained in `V`". -/
def VarSingledAt (inst : ThreeLin ι E) (V : Finset ι) (x : Space ι) (i : ι) : Prop :=
  ∃ e : E, inst.vars e ⊆ V ∧ i ∈ inst.vars e ∧ ∀ j ∈ inst.vars e, j ≠ i → x j ≠ x i

/-- `I_V(L')`: the coordinates singled out by some vector of `L'` with respect to an equation lying
inside `V`.  It is the `B`-side analogue of the paper's `I_U(L)` (Section 4.3). -/
def varSingledSet (inst : ThreeLin ι E) (V : Finset ι) (L : Submodule F2 (Space ι)) : Set ι :=
  {i | ∃ x ∈ L, VarSingledAt inst V x i}

omit [Fintype ι] [DecidableEq E] in
/-- `I_V(L') ⊆ V`: only variables of `V` are singled out. -/
theorem varSingledSet_subset (V : Finset ι) (L : Submodule F2 (Space ι)) :
    varSingledSet inst V L ⊆ (V : Set ι) := by
  rintro i ⟨-, -, e, heV, hie, -⟩
  exact heV hie

open Boolean
omit [Fintype ι] in
open Classical in
/-- **`I_V(L')` is `I_{U_V}(L')`.**  The `B`-side notion is the `A`-side notion at the sub-tuple
`U_V`; this is what lets every `A`-side lemma be reused verbatim on the `B` side.

The `⊇` direction is where `mem_of_vars_subset` is used: an equation inside `V` is automatically
an equation of `U`, hence of `U_V`. -/
theorem singledSet_restrTuple {U : Finset E} {V : Finset ι} (hthin : inst.PairwiseThin)
    (hb : inst.LegitB U) (hV : V ⊆ U.biUnion inst.vars) (L : Submodule F2 (Space ι)) :
    singledSet inst (restrTuple inst U V) L = varSingledSet inst V L := by
  classical
  ext i
  constructor
  · rintro ⟨x, hx, e, he, hie, hcond⟩
    exact ⟨x, hx, e, (mem_restrTuple.1 he).2, hie, hcond⟩
  · rintro ⟨x, hx, e, heV, hie, hcond⟩
    exact ⟨x, hx, e, mem_restrTuple.2 ⟨mem_of_vars_subset hthin hb hV heV, heV⟩, hie, hcond⟩

omit [Fintype ι] in
/-- **`I_U(L) ⊇ I_V(L')`** — the paper's step "`V ⊆ U` and `L' ⊆ L` implies that
`I_U(L) ⊇ I_V(L')`".  Both inclusions of the hypothesis are used: `V ⊆ vars(U)` puts the
witnessing equation inside `U`, and `L' ⊆ L` puts the witnessing vector inside `L`. -/
theorem varSingledSet_subset_singledSet {U : Finset E} {V : Finset ι}
    {L' L : Submodule F2 (Space ι)} (hthin : inst.PairwiseThin) (hb : inst.LegitB U)
    (hV : V ⊆ U.biUnion inst.vars) (hL : L' ≤ L) :
    varSingledSet inst V L' ⊆ singledSet inst U L := by
  rintro i ⟨x, hx, e, heV, hie, hcond⟩
  exact ⟨x, hL hx, e, mem_of_vars_subset hthin hb hV heV, hie, hcond⟩

/-! ## Assignability on the `B` side -/

/-- **The paper's `B`-side assignment condition**: `I_V(L')` contains no equation from `Eq'`. -/
def AssignableB (inst : ThreeLin ι E) (x : Space ι) (V : Finset ι)
    (L : Submodule F2 (Space ι)) : Prop :=
  ∀ e : E, (inst.vars e : Set ι) ⊆ varSingledSet inst V L → inst.Satisfies x e

/-- Assignability passes from `(U,L)` to `(V,L')`, by `varSingledSet_subset_singledSet`. -/
theorem assignableB_of_assignable {U : Finset E} {V : Finset ι}
    {L' L : Submodule F2 (Space ι)} (hthin : inst.PairwiseThin) (hb : inst.LegitB U)
    (hV : V ⊆ U.biUnion inst.vars) (hL : L' ≤ L) {x : Space ι}
    (hass : Assignable inst x U L) :
    AssignableB inst x V L' :=
  fun e he => hass e (he.trans (varSingledSet_subset_singledSet hthin hb hV hL))

open Boolean
open Classical in
/-- **The `B`-side local assignment.**  At an assignable `(V, L')` there is a global assignment
satisfying every equation lying inside `V` and agreeing with `x` on `I_V(L')`: the analogue of
`exists_localSat_of_assignable`, obtained from it at the sub-tuple `U_V`.

The repair assignment is not unique; the canonical decomposition-based label and its consistency
are `decompRes_eq_of_restriction`. -/
theorem exists_localSatB_of_assignableB {U : Finset E} {V : Finset ι}
    {L' : Submodule F2 (Space ι)} (hthin : inst.PairwiseThin) (hU : inst.Legit U)
    (hb : inst.LegitB U) (hV : V ⊆ U.biUnion inst.vars) {x : Space ι}
    (hass : AssignableB inst x V L') :
    ∃ y : Space ι, (∀ e ∈ restrTuple inst U V, inst.Satisfies y e) ∧
      ∀ i ∈ varSingledSet inst V L', y i = x i := by
  classical
  have hrw := singledSet_restrTuple (inst := inst) (U := U) (V := V) hthin hb hV L'
  have hassA : Assignable inst x (restrTuple inst U V) L' := by
    intro e he
    exact hass e (by rwa [hrw] at he)
  obtain ⟨y, hy, hagree⟩ := exists_localSat_of_assignable (legit_restrTuple hU) hassA
  exact ⟨y, hy, fun i hi => hagree i (by rwa [hrw])⟩

/-! ## The restriction structure seen inside a single equation

The variable set `V = restrictVars U c` produced by the edge distribution has one structural
property used by the `B`-side label: inside any equation of `U`, `V` retains *either* all three
variables *or* exactly one.  Nothing above uses this, since `varSingledSet` is defined for an
arbitrary `V`; the `B`-side label does, because a vector of `X_V` is then automatically light on
every equation that did not survive whole.
-/

omit [Fintype ι] in
/-- **The trace of `V` on an equation of `U` is that equation's kept variables.**  Legitimacy is
what makes this exact: a variable of `V` lying in `vars e` can only have been contributed by `e`
itself, since the equations of `U` are pairwise variable-disjoint. -/
theorem restrictVars_inter_vars {U : Finset E} {c : Restriction ι E}
    (hU : inst.Legit U) (hc : inst.ValidRestriction U c) {e : E} (he : e ∈ U) :
    restrictVars inst U c ∩ inst.vars e = keptVars inst c e := by
  classical
  apply Finset.Subset.antisymm
  · intro i hi
    obtain ⟨hiV, hie⟩ := Finset.mem_inter.1 hi
    obtain ⟨f, hf, hif⟩ := mem_restrictVars.1 hiV
    by_cases hfe : f = e
    · rwa [hfe] at hif
    · exact absurd (keptVars_subset hc hf hif)
        (fun hmem => Finset.disjoint_left.1 (hU e he f hf (Ne.symm hfe)) hie hmem)
  · intro i hi
    exact Finset.mem_inter.2
      ⟨mem_restrictVars.2 ⟨e, he, hi⟩, keptVars_subset hc he hi⟩

omit [Fintype ι] in
/-- A vector supported on `V` is light on every equation of `U` that `V` did not keep whole: its
weight on `vars e` is at most the number of kept variables of `e`. -/
theorem weightOn_le_card_keptVars {U : Finset E} {c : Restriction ι E}
    (hU : inst.Legit U) (hc : inst.ValidRestriction U c) {e : E} (he : e ∈ U)
    {z : Space ι} (hz : z ∈ coordSpace (restrictVars inst U c)) :
    weightOn z (inst.vars e) ≤ (keptVars inst c e).card := by
  classical
  refine Finset.card_le_card ?_
  intro i hi
  obtain ⟨hie, hzi⟩ := Finset.mem_filter.1 hi
  rw [← restrictVars_inter_vars hU hc he]
  refine Finset.mem_inter.2 ⟨?_, hie⟩
  by_contra hiV
  rw [(mem_coordSpace.1 hz) i hiV] at hzi
  exact absurd hzi (by decide)

omit [Fintype ι] in
/-- **The light-equation fact.**  If the restriction singled out a variable of `e` rather than
keeping `e` whole, every vector of `X_V` has weight at most one on `e`. -/
theorem weightOn_le_one_of_some {U : Finset E} {c : Restriction ι E}
    (hU : inst.Legit U) (hc : inst.ValidRestriction U c) {e : E} (he : e ∈ U) {i : ι}
    (hce : c e = some i) {z : Space ι} (hz : z ∈ coordSpace (restrictVars inst U c)) :
    weightOn z (inst.vars e) ≤ 1 := by
  have h := weightOn_le_card_keptVars hU hc he hz
  rwa [keptVars_some hce, Finset.card_singleton] at h

/-! ## When the `B` label is canonical

The `A` side never needs a decomposition at all: `repSpace_support_subset` says the class
representative `R` is supported on `I(𝒞)`, so for `z ∈ R` the paper's `z = z_I + y` holds with
`y = 0` and the label is forced to be `⟪x, z⟫`.  Reducedness is what buys that.

The `B` side has no reducedness, and `VarSingledAt` asks for an equation lying *entirely* inside
`V`, so a variable that the restriction singled out on its own — one of the `c e = some i`
coordinates — is typically **not** in `I_V(L')`.  A vector of `L'` may therefore have support
outside `I_V(L')`, and that is exactly where two admissible repairs are free to disagree.

What is true, and proved here, is the converse: on the part of `L'` that *is* supported on
`I_V(L')` every admissible label agrees, so the whole difficulty is confined to the complement. -/

omit [DecidableEq E] in
/-- **Admissible `B` labels agree on vectors supported on the singled-out set.**  Two global
assignments that both agree with `x` on `I_V(L')` pair identically with any such vector, so the
label is independent of which repair produced it. -/
theorem dotFun_eq_of_agree_on_varSingledSet {V : Finset ι} {L' : Submodule F2 (Space ι)}
    {x y y' : Space ι}
    (hy : ∀ i ∈ varSingledSet inst V L', y i = x i)
    (hy' : ∀ i ∈ varSingledSet inst V L', y' i = x i)
    {z : Space ι} (hz : ∀ i, z i ≠ 0 → i ∈ varSingledSet inst V L') :
    dotFun y z = dotFun y' z := by
  classical
  rw [dotFun_apply, dotFun_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  by_cases h : z i = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hy i (hz i h), hy' i (hz i h)]

omit [DecidableEq E] in
/-- Repair witnesses induce the same functional on `L'` when every vector in `L'` is supported
in the singled-out set.  This conditional uniqueness is separate from the canonical
decomposition-based consistency theorem `decompRes_eq_of_restriction`, which uses the structure of
valid restrictions instead of this support condition. -/
theorem localSatB_unique_of_support {V : Finset ι} {L' : Submodule F2 (Space ι)}
    (hsupp : ∀ z ∈ L', ∀ i, z i ≠ 0 → i ∈ varSingledSet inst V L')
    {x y y' : Space ι}
    (hy : ∀ i ∈ varSingledSet inst V L', y i = x i)
    (hy' : ∀ i ∈ varSingledSet inst V L', y' i = x i) :
    globalRes (dotFun y) L' = globalRes (dotFun y') L' := by
  ext z
  exact dotFun_eq_of_agree_on_varSingledSet hy hy' (hsupp (z : Space ι) z.2)

end ThreeLin

end UniqueGames.DKKMS
