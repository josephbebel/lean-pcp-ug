import UniqueGames.DKKMS.Completeness.Counting

/-!
# DKKMS Section 5.1: the assignment used in the completeness lemma

This file belongs to the formalization of the completeness lemma of Section 5.1 of the paper of
Dinur, Khot, Kindler, Minzer and Safra (DKKMS). `UniqueGames.DKKMS.Completeness.GlobalStrategy`
proves completeness for the *crude* event "`x` satisfies every equation of `U`", and
`UniqueGames.DKKMS.Completeness.Counting` counts that event.  The paper explicitly rejects that
accounting on the folded side:

> If `U` involves some unsatisfied equation, it seems tempting to leave it unassigned since these
> amount to a `kε` fraction of `𝒰`, at most.  This would be fine for `G_unfolded` however when we
> move to `G_folded`, it turns out likely that nearly every equivalence class `𝒞` contains some
> `U` that has an equation in `Eq'`.  So we cannot afford to ignore these.  Instead, we assign all
> `(U,L)` except those for which `I_U(L)` contains some equation from `Eq'`.

This file models that finer event and proves the paper's two checks.

## What is here

* `Assignable x U L`: "`I_U(L)` contains no equation from `Eq'`", i.e. every equation *all* of
  whose variables are singled out by `L` is satisfied by `x`.  (`I_U(L)` is `singledSet`, from
  `UniqueGames.DKKMS.Reduction.Folding`.)
* `assignable_of_foldRel`: assignability is a **class invariant**, immediately from the claim of
  Section 4.3 that equivalent vertices single out the same set
  (`singledSet_eq_of_foldRel_of_regular`).  This is what makes the paper's refinement work.
* `assignable_of_forall_sat`: the crude event implies the fine one, via
  `mem_of_vars_subset_singledSet` (an equation inside `I_U(L)` belongs to `U`).  This is what
  lets `completeness_fraction` apply to the folded statement; it is the paper's own
  "`I_U(L) ⊆ U` and `U` itself contains no equation from `Eq'` with probability `1-kε`".
* `exists_localSat_of_assignable`: the paper's `σ(z) = ⟪a, z_I⟫ + h(y)`, realized as a *global*
  linear function.  Rather than decomposing `z = z_I + y`, we repair the assignment: flip one
  variable **outside** `I_U(L)` in each unsatisfied equation of `U`.  Legitimacy makes the flips
  independent, so the repaired `y` satisfies every equation of `U` while still agreeing with `x`
  on `I_U(L)`; pairing against `y` then reproduces the paper's `σ` verbatim, because
  `⟪y, z_I⟫ = ⟪x, z_I⟫` and `⟪y, x_e⟫ = b_e = h(x_e)`.
* `repSpace_support_subset`: **the class representative is supported on `I(𝒞)`**.  This is the
  fact that makes the paper's item 1 work: `R` is a *reduced* space, so on every equation not
  inside `I(𝒞)` its vectors have weight at most one, and a weight-one coordinate is singled out.
* `unfold_globalRes_of_agree`: **the paper's item 1**: the unfolding of the class label
  `⟪x, ·⟫|_R` at a member `(U,L)` is `⟪y, ·⟫|_L` for the repaired `y`.  Because `R` lives on
  `I(𝒞)`, the class label does not see the repair at all, so it is the *same* function `⟪x, ·⟫|_R`
  for every class; no per-class choice is needed.
* `foldedEdge_accepts_of_agree` and its corollaries: the folded constraint is satisfied.

## Existential repair and canonical labels

The `B` label here is `⟪y, ·⟫|_{L'}` for a repair attached to the edge witness.  When `x`
satisfies every equation of the drawn `U`, the repair is `x` itself; see
`foldedEdge_accepts_globalRes_of_witness_sat`.

In the assignable regime this file proves acceptance with an existential repair label.
`UniqueGames.DKKMS.Completeness.BSide` expresses `I_V(L')` as `varSingledSet` on the variable set
`V`. `UniqueGames.DKKMS.Completeness.LabelConsistency` proves consistency for canonical
decomposition-based labels under the valid-restriction hypotheses.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean Grassmann

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E} {k ell : ℕ}

/-! ## `F₂` arithmetic -/

/-- In `F₂` two distinct elements differ by `1`. -/
theorem f2_add_one_of_ne {a b : F2} (h : a ≠ b) : a + 1 = b := by
  rcases f2_eq_zero_or_one a with rfl | rfl <;> rcases f2_eq_zero_or_one b with rfl | rfl
  · exact absurd rfl h
  · norm_num
  · decide
  · exact absurd rfl h

/-! ## Assignability: `I_U(L)` contains no equation from `Eq'` -/

/-- **The paper's assignment condition.**  A pair `(U, L)` is *assignable* for `x` when every
equation all of whose variables are singled out by `L` is satisfied by `x` — that is, when
`I_U(L)` contains no equation from `Eq'`.

Note that the quantifier is over *all* equations of the instance, not only those of `U`; that is
the paper's reading ("`I_U(L)` contains some equation from `Eq'`"), and by
`mem_of_vars_subset_singledSet` the two agree for a legitimate `U` in a regular instance. -/
def Assignable (inst : ThreeLin ι E) (x : Space ι) (U : Finset E)
    (L : Submodule F2 (Space ι)) : Prop :=
  ∀ e : E, (inst.vars e : Set ι) ⊆ singledSet inst U L → inst.Satisfies x e

/-- **Assignability is a class invariant.**  This is the point of the paper's refinement:
it is *not* true that all members of a class have all their equations satisfied, but it *is* true
that assignability transfers, because equivalent vertices single out the same set
(`singledSet_eq_of_foldRel_of_regular`, the claim of Section 4.3). -/
theorem assignable_of_foldRel {a b : AVertex inst k ell} (hthin : inst.PairwiseThin)
    (h : FoldRel a b) {x : Space ι} (hass : Assignable inst x a.U a.L) :
    Assignable inst x b.U b.L := by
  intro e he
  refine hass e ?_
  rwa [singledSet_eq_of_foldRel_of_regular hthin a.legitB b.legitB h]

/-- **The crude event implies the fine one.**  If `x` satisfies every equation of `U` then
`(U, L)` is assignable, because an equation contained in `I_U(L)` must be an equation of `U`
(`mem_of_vars_subset_singledSet`).

`UniqueGames.DKKMS.Completeness.Counting` counts the crude event, and this lemma turns that
count into a statement about the *assignable* pairs, which is what the folded graph uses. -/
theorem assignable_of_forall_sat {U : Finset E} {L : Submodule F2 (Space ι)}
    (hthin : inst.PairwiseThin) (hb : inst.LegitB U) {x : Space ι}
    (hx : ∀ e ∈ U, inst.Satisfies x e) :
    Assignable inst x U L :=
  fun e he => hx e (mem_of_vars_subset_singledSet hthin hb he)

/-! ## The repair: realizing the paper's `σ` as a global linear function

The paper defines the assignment at an assignable `(U,L)` by decomposing each `z ∈ L` as
`z = z_I + y` with `z_I` supported on `I_U(L)` and `y ∈ H_U`, and setting
`σ(z) = ⟪a, z_I⟫ + h_U(y)`.

We obtain the same function without performing the decomposition, by repairing the *assignment*:
in every equation of `U` that `x` fails, flip one variable lying outside `I_U(L)`.  Assignability
is exactly what guarantees such a variable exists, and legitimacy (the equations of `U` are
pairwise variable-disjoint) makes the flips non-interacting.  The repaired `y` then satisfies
`⟪y, x_e⟫ = b_e = h_U(x_e)` for every `e ∈ U` and `y|_{I_U(L)} = x|_{I_U(L)}`, so pairing against
`y` computes the paper's `σ`.
-/

open Grassmann Boolean
open Classical in
/-- The equations of `U` that `x` fails; the repair flips one variable in each of them. -/
private def flipSet (inst : ThreeLin ι E) (x : Space ι) (U : Finset E) : Finset E :=
  U.filter fun e => ¬ inst.Satisfies x e

/-- **The repaired assignment.**  If `(U, L)` is assignable then some `y` satisfies every equation
of `U` and agrees with `x` on `I_U(L)`.

This is the paper's `σ`, presented as the restriction of a global linear functional. -/
theorem exists_localSat_of_assignable {U : Finset E} {L : Submodule F2 (Space ι)}
    (hU : inst.Legit U) {x : Space ι} (hass : Assignable inst x U L) :
    ∃ y : Space ι, (∀ e ∈ U, inst.Satisfies y e) ∧
      ∀ i ∈ singledSet inst U L, y i = x i := by
  classical
  set I : Set ι := singledSet inst U L with hI
  -- for each failed equation of `U`, assignability supplies a variable outside `I`
  -- phrased totally in `e`, so that `choose` produces a total function even when `E` is empty
  have hpick : ∀ e : E, ∃ i : ι, i ∈ inst.vars e ∧ (e ∈ flipSet inst x U → i ∉ I) := by
    intro e
    by_cases he : e ∈ flipSet inst x U
    · have he' := he
      rw [flipSet, Finset.mem_filter] at he'
      have : ∃ i ∈ inst.vars e, i ∉ I := by
        by_contra hcon
        push Not at hcon
        exact he'.2 (hass e fun i hi => hcon i (by simpa using hi))
      obtain ⟨i, hi, hni⟩ := this
      exact ⟨i, hi, fun _ => hni⟩
    · obtain ⟨i, hi⟩ := inst.vars_nonempty e
      exact ⟨i, hi, fun h => absurd h he⟩
  choose pick hpick_mem hpick_notMem using hpick
  refine ⟨x + ∑ e ∈ flipSet inst x U, unitVec (pick e), ?_, ?_⟩
  · -- every equation of `U` is now satisfied
    intro e₀ he₀
    rw [satisfies_iff]
    have hsum : ∀ i : ι, (x + ∑ e ∈ flipSet inst x U, unitVec (pick e)) i
        = x i + ∑ e ∈ flipSet inst x U, (if i = pick e then (1 : F2) else 0) := by
      intro i
      simp [Finset.sum_apply]
    have hstep : ∑ i ∈ inst.vars e₀, (x + ∑ e ∈ flipSet inst x U, unitVec (pick e)) i
        = (∑ i ∈ inst.vars e₀, x i)
          + ∑ e ∈ flipSet inst x U, (if pick e ∈ inst.vars e₀ then (1 : F2) else 0) := by
      rw [Finset.sum_congr rfl fun i _ => hsum i, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases hmem : pick e ∈ inst.vars e₀
      · rw [ite_eq_left hmem, Finset.sum_eq_single (pick e)]
        · rw [ite_eq_left rfl]
        · intro i _ hne
          rw [ite_eq_right hne]
        · intro hcon
          exact absurd hmem hcon
      · rw [ite_eq_right hmem]
        refine Finset.sum_eq_zero fun i hi => ite_eq_right fun hh => hmem ?_
        rw [← hh]
        exact hi
    -- only `e₀` itself can contribute, because the equations of `U` are variable-disjoint
    have honly : ∀ e ∈ flipSet inst x U, pick e ∈ inst.vars e₀ ↔ e = e₀ := by
      intro e he
      have heU : e ∈ U := (Finset.mem_filter.1 he).1
      constructor
      · intro hmem
        by_contra hne
        exact (Finset.disjoint_left.1 (hU e heU e₀ he₀ hne) (hpick_mem e)) hmem
      · rintro rfl
        exact hpick_mem e
    have hcount : ∑ e ∈ flipSet inst x U, (if pick e ∈ inst.vars e₀ then (1 : F2) else 0)
        = if e₀ ∈ flipSet inst x U then 1 else 0 := by
      rw [Finset.sum_congr rfl fun e he => by
        rw [if_congr (honly e he) rfl rfl]]
      by_cases h0 : e₀ ∈ flipSet inst x U
      · rw [ite_eq_left h0, Finset.sum_ite_eq' (flipSet inst x U) e₀ (fun _ => (1 : F2)), ite_eq_left h0]
      · rw [ite_eq_right h0, Finset.sum_ite_eq' (flipSet inst x U) e₀ (fun _ => (1 : F2)), ite_eq_right h0]
    rw [hstep, hcount]
    by_cases h0 : e₀ ∈ flipSet inst x U
    · rw [ite_eq_left h0]
      have hns : ¬ inst.Satisfies x e₀ := (Finset.mem_filter.1 h0).2
      rw [satisfies_iff] at hns
      exact f2_add_one_of_ne hns
    · rw [ite_eq_right h0, add_zero]
      have hs : inst.Satisfies x e₀ := by
        by_contra hcon
        exact h0 (Finset.mem_filter.2 ⟨he₀, hcon⟩)
      rwa [satisfies_iff] at hs
  · -- the repair is invisible on `I_U(L)`
    intro i hi
    have hz : ∑ e ∈ flipSet inst x U, unitVec (pick e) i = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      rw [unitVec_apply, ite_eq_right]
      rintro rfl
      exact hpick_notMem e he hi
    show x i + (∑ e ∈ flipSet inst x U, unitVec (pick e)) i = x i
    rw [Finset.sum_apply, hz, add_zero]

/-! ## The class representative lives on `I(𝒞)`

This is the structural fact behind the paper's item 1 ("the unfolding of `Ã(𝒞)` coincides with
`A` for every `(U,L) ∈ 𝒞`").  A reduced space has weight at most one on every equation not
contained in `I(𝒞)`, and a weight-one coordinate is singled out; so no vector of the
representative can be nonzero off `I(𝒞)`.
-/

omit [DecidableEq E] in
/-- **A reduced representative is supported on the coordinates it singles out.** -/
theorem support_subset_singledSet_reducedVertex (a : AVertex inst k ell)
    {z : Space ι} (hz : z ∈ (reducedVertex a).L) {p : ι} (hp : z p ≠ 0) :
    p ∈ singledSet inst a.U (reducedVertex a).L := by
  have hp1 : z p = 1 := (f2_eq_zero_or_one (z p)).resolve_left hp
  rcases singledAt_of_reduced_of_eq_one (reducedVertex_reduced a z hz)
    (reducedVertex_le a hz) hp1 with h | h
  · exact h
  · exact ⟨z, hz, h⟩

omit [DecidableEq E] in
/-- A vertex and its reduced representative lie in the same class. -/
theorem foldRel_reducedVertex_self (a : AVertex inst k ell) : FoldRel a (reducedVertex a) :=
  foldRel_of_sup_eq rfl (reducedVertex_span a)

/-- Reducing does not change the singled-out set (`singledSet_eq_of_foldRel_of_regular`). -/
theorem singledSet_reducedVertex (hthin : inst.PairwiseThin) (a : AVertex inst k ell) :
    singledSet inst a.U (reducedVertex a).L = singledSet inst a.U a.L :=
  (singledSet_eq_of_foldRel_of_regular hthin a.legitB (reducedVertex a).legitB
    (foldRel_reducedVertex_self a)).symm

/-! ## The class-level singled-out set `I(𝒞)` -/

variable {hthin : inst.PairwiseThin}

open FoldedVertex in
/-- `I(𝒞)`, computed at the class's chosen member.  By `singledSet_eq_of_foldRel_of_regular` the
choice is immaterial (`singledSet_eq_of_mk_eq`). -/
def classSingled (c : FoldedVertex hthin k ell) : Set ι :=
  singledSet inst c.rep.U c.rep.L

open FoldedVertex in
/-- Every member of the class computes `I(𝒞)`. -/
theorem singledSet_eq_of_mk_eq {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) :
    singledSet inst a.U a.L = classSingled c :=
  singledSet_eq_of_foldRel_of_regular hthin a.legitB c.rep.legitB
    (FoldedVertex.mk_eq_mk_iff.1 (by rw [ha, mk_rep]))

open FoldedVertex in
/-- **The representative subspace `R` is supported on `I(𝒞)`.** -/
theorem repSpace_support_subset {c : FoldedVertex hthin k ell}
    {z : Space ι} (hz : z ∈ c.repSpace) {p : ι} (hp : z p ≠ 0) :
    p ∈ classSingled c := by
  have h := support_subset_singledSet_reducedVertex c.rep hz hp
  rwa [singledSet_reducedVertex hthin c.rep] at h

open FoldedVertex in
/-- **The class label does not see the repair.**  Two global assignments agreeing on `I(𝒞)`
restrict to the same function on the representative subspace — because `R` lives on `I(𝒞)`.

This is why the folded `A`-assignment can be the *single* global function `⟪x, ·⟫|_R`, with no
per-class choice, even though the unfolded assignment at each member uses a different repair. -/
theorem globalRes_repSpace_congr {c : FoldedVertex hthin k ell} {y y' : Space ι}
    (h : ∀ i ∈ classSingled c, y i = y' i) :
    globalRes (dotFun y) c.repSpace = globalRes (dotFun y') c.repSpace := by
  ext z
  rw [globalRes_apply, globalRes_apply, dotFun_apply, dotFun_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hzi : (z : Space ι) i = 0
  · rw [hzi, mul_zero, mul_zero]
  · rw [h i (repSpace_support_subset (c := c) z.2 hzi)]

/-! ## The paper's item 1, and completeness of the folded constraint -/

open UniqueGames.DKKMS.ThreeLin.FoldedVertex Boolean
/-- **Item 1 of the completeness lemma.**  The unfolding of the class label `⟪x, ·⟫|_R` at a member
`(U, L)` of the class is `⟪y, ·⟫|_L`, where `y` is *any* global assignment satisfying the equations
of `U` and agreeing with `x` on `I(𝒞)`.

Both hypotheses are exactly what `exists_localSat_of_assignable` produces at an assignable
member, so this says: the paper's `Ã(𝒞)` unfolds to the paper's `A(U,L)`. -/
theorem unfold_globalRes_of_agree {c : FoldedVertex hthin k ell} {a : AVertex inst k ell}
    (ha : (FoldedVertex.mk a : FoldedVertex hthin k ell) = c) {x y : Space ι}
    (hy : ∀ e ∈ a.U, inst.Satisfies y e)
    (hxy : ∀ i ∈ classSingled c, x i = y i) :
    FoldedVertex.unfold (globalRes (dotFun x) c.repSpace) ha = globalRes (dotFun y) a.L := by
  rw [show globalRes (dotFun x) c.repSpace = globalRes (dotFun y) c.repSpace from
    globalRes_repSpace_congr hxy]
  exact unfold_globalRes ha hy

/-- **The completeness lemma, folded form.**  The folded aggregate constraint is satisfied by the
pair of labels `(⟪x, ·⟫|_R, ⟪y, ·⟫|_{L'})`, whenever `y` satisfies the equations of the edge's
witness tuple and agrees with `x` on `I(𝒞)`.

Unlike `Completeness.foldedEdge_accepts_globalRes`, which asks `x` to satisfy the equations of
*every* member of the class, this needs only the witness: the aggregate collapses by the unfolding
claim of Section 4.2 (`FoldedEdge.accepts_iff`).  General position is a theorem
(`ThreeLin.generalPosition`), so no hypothesis is needed. -/
theorem foldedEdge_accepts_of_agree (edge : FoldedEdge hthin k ell)
    {x y : Space ι}
    (hy : ∀ e ∈ edge.witness.U, inst.Satisfies y e)
    (hxy : ∀ i ∈ classSingled edge.left, x i = y i) :
    edge.Accepts (globalRes (dotFun x) edge.left.repSpace)
      (globalRes (dotFun y) edge.right.L) := by
  rw [edge.accepts_iff, unfold_globalRes_of_agree edge.witness_mem hy hxy, resLE_globalRes]

/-- **The uniform case.**  If `x` satisfies every equation of the witness tuple, both labels are
read off the *same* global function `⟪x, ·⟫`.  This is the assignment the completeness lemma
exhibits, and its success event is exactly the one `CompletenessCount.completeness_fraction`
bounds. -/
theorem foldedEdge_accepts_globalRes_of_witness_sat (edge : FoldedEdge hthin k ell)
    {x : Space ι}
    (hx : ∀ e ∈ edge.witness.U, inst.Satisfies x e) :
    edge.Accepts (globalRes (dotFun x) edge.left.repSpace)
      (globalRes (dotFun x) edge.right.L) :=
  foldedEdge_accepts_of_agree edge hx fun _ _ => rfl

/-- **The assignable case.**  At an assignable witness (the paper's condition, which is a class
invariant) the folded constraint is satisfied with the class-independent `A`-label
`⟪x, ·⟫|_R` and *some* `B`-label.

The `B`-label is `⟪y, ·⟫|_{L'}` for the repair `y` of `exists_localSat_of_assignable`.
Canonical decomposition-based labels and their consistency are treated separately in
`UniqueGames.DKKMS.Completeness.LabelConsistency`. -/
theorem foldedEdge_accepts_of_assignable (edge : FoldedEdge hthin k ell)
    {x : Space ι}
    (hass : Assignable inst x edge.witness.U edge.witness.L) :
    ∃ y : Space ι, (∀ i ∈ classSingled edge.left, x i = y i) ∧
      edge.Accepts (globalRes (dotFun x) edge.left.repSpace)
        (globalRes (dotFun y) edge.right.L) := by
  obtain ⟨y, hy, hagree⟩ := exists_localSat_of_assignable edge.witness.legit hass
  have hxy : ∀ i ∈ classSingled edge.left, x i = y i := by
    intro i hi
    rw [hagree i (by rwa [singledSet_eq_of_mk_eq edge.witness_mem])]
  exact ⟨y, hxy, foldedEdge_accepts_of_agree edge hy hxy⟩

/-! ## The two halves of the completeness lemma, composed

`CompletenessCount.completeness_fraction` bounds the probability of the *crude* event "`x`
satisfies every equation of the drawn `U`".  `assignable_of_forall_sat` says the crude event
implies the *fine* one, which is what the folded graph uses and which, unlike the crude one,
is a class invariant.  Chaining the two through `graphExp_le_graphExp` is the composition the
paper's proof performs.
-/

variable [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Boolean
open Classical in
/-- **The completeness lemma: the two halves meet.**  A random edge of the reduction has an
*assignable* left endpoint (the paper's condition `I_U(L) ∩ Eq' = ∅`) with probability at least
`1 - (Σ_{e ∈ Eq'} deg e)/|𝒰|`, which is the paper's `1 - kε` under equal tuple degrees
(`sum_tupleDeg`).

The pointwise step is `assignable_of_forall_sat`, which needs legitimacy condition (b); it is
available exactly on `𝒰`, and off `𝒰` the left-hand indicator is `0`, so the comparison holds
everywhere. -/
theorem completeness_assignable_fraction {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) {k : ℕ}
    (hthin : inst.PairwiseThin) (hell : ell ≤ k)
    (hne : (legitTuples inst k).Nonempty) (x : Space ι) :
    1 - (∑ e ∈ unsatEqs inst x, (tupleDeg inst k e : ℝ)) / ((legitTuples inst k).card : ℝ)
      ≤ graphExp inst β ell k
          (fun U L _ => if Assignable inst x U (L : Submodule F2 (Space ι)) then (1 : ℝ) else 0) := by
  classical
  refine le_trans (completeness_fraction h0 h1 hell hne x) ?_
  refine graphExp_le_graphExp h0 h1 ell k fun U L _ => ?_
  by_cases hU : U ∈ satTuples inst x k
  · rw [ite_eq_left hU, ite_eq_left]
    exact assignable_of_forall_sat hthin
      (legitB_of_mem_legitTuples (mem_satTuples.1 hU).1) (mem_satTuples.1 hU).2
  · rw [ite_eq_right hU]
    split
    · norm_num
    · norm_num

end ThreeLin

end UniqueGames.DKKMS
