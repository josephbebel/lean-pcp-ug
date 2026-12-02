import UniqueGames.DKKMS.Completeness.BSide
import UniqueGames.DKKMS.Completeness.Label

/-!
# DKKMS Section 5.1: the `A` and `B` labels agree

In the completeness lemma of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the
2-to-1 Games Conjecture?* (Lemma (Completeness), Section 5.1), the paper says of the two endpoints
of an edge that "it follows directly from the definition that the assignments are consistent".
With the label built by decomposition (`decompLabel`, module
`UniqueGames.DKKMS.Completeness.Label`), that step is a theorem, and this file proves it
(`decompLabel_eq_of_restriction`, `decompRes_eq_of_restriction`).

Both labels are, by `decompLabel_eq_add_sum_defect`, the same global functional `⟪a, ·⟫` corrected
by a sum of defects.  So consistency is an identity between two index sets:

* `A` sums over the equations of `U` that `z` makes heavy and that are not inside `I_U(L)`;
* `B` sums over the equations of `U_V` that `z` makes heavy and that are not inside `I_V(L')`.

`A ⊆ B` because a `z ∈ X_V` can only be heavy on an equation `V` kept *whole*
(`mem_restrTuple_of_heavy`, from `weightOn_le_one_of_some`), which puts the equation in `U_V`;
and because `I_V(L') ⊆ I_U(L)` (`varSingledSet_subset_singledSet`), so escaping the larger set
escapes the smaller.  The extra terms of `B` are the equations lying inside `I_U(L)` but not
inside `I_V(L')`, and those contribute nothing: assignability at `(U, L)` says `a` satisfies every
equation inside `I_U(L)`, so their defect vanishes.

## The `B`-side singled-out set is enlarged, without changing the label

`X_V` is *not* contained in `X_{U_V}`: a variable that the restriction singled out lies in `V` but
belongs to an equation that was not kept whole, so it is not a variable of `U_V`.  A `z ∈ L'` may
be supported there, and such a coordinate is typically not in `I_V(L')` either.  So the `B`-side
decomposition has to allow the singled part to live on

  `I_V(L') ∪ (V \ vars(U_V))`,

which is `singledSetB` below.  This departs from the paper's `I_V(L')`, but does not change the
label: `reductionOff` only consults `vars e ⊆ I` for `e ∈ U_V`, and every such `vars e` is
disjoint from the added part, so enlarging `I` this way leaves the label unchanged
(`decompLabel_singledSetB`).  The enlargement supplies the support hypothesis that linearity
needs.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E]
variable {inst : ThreeLin ι E}

/-! ## Heaviness forces an equation to have survived whole -/

omit [Fintype ι] in
open Classical in
/-- **A vector of `X_V` is heavy only on equations kept whole.**  If the restriction singled out a
variable of `e`, `weightOn_le_one_of_some` caps the weight at one. -/
theorem mem_restrTuple_of_heavy {U : Finset E} {c : Restriction ι E}
    (hU : inst.Legit U) (hc : inst.ValidRestriction U c) {e : E} (he : e ∈ U)
    {z : Space ι} (hz : z ∈ coordSpace (restrictVars inst U c))
    (hheavy : 2 ≤ weightOn z (inst.vars e)) :
    e ∈ restrTuple inst U (restrictVars inst U c) := by
  classical
  have hnone : c e = none := by
    cases hce : c e with
    | none => rfl
    | some i =>
        have := weightOn_le_one_of_some hU hc he hce hz
        omega
  refine mem_restrTuple.2 ⟨he, ?_⟩
  intro i hi
  exact mem_restrictVars.2 ⟨e, he, by rw [keptVars_none hnone]; exact hi⟩

/-! ## The enlarged `B`-side singled-out set -/

open Boolean
open Classical in
/-- `I_V(L')` together with the variables of `V` that no equation of `U_V` uses (the coordinates
a restriction singled out).  The enlargement makes the `B`-side decomposition exist and does not
change the label (`decompLabel_singledSetB`). -/
def singledSetB (inst : ThreeLin ι E) (U : Finset E) (V : Finset ι)
    (L : Submodule F2 (Space ι)) : Set ι :=
  varSingledSet inst V L ∪ ↑(V \ (restrTuple inst U V).biUnion inst.vars)

open Boolean
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- Inside an equation of `U_V`, the enlarged set is no larger than `I_V(L')`: the added
coordinates belong to no equation of `U_V` at all. -/
theorem vars_subset_varSingledSet_of_subset_singledSetB {U : Finset E} {V : Finset ι}
    {L : Submodule F2 (Space ι)} {e : E} (he : e ∈ restrTuple inst U V)
    (hsub : (inst.vars e : Set ι) ⊆ singledSetB inst U V L) :
    (inst.vars e : Set ι) ⊆ varSingledSet inst V L := by
  classical
  intro i hi
  rcases hsub hi with h | h
  · exact h
  · exact absurd (Finset.mem_biUnion.2 ⟨e, he, by simpa using hi⟩)
      (Finset.mem_sdiff.1 (by simpa using h)).2

open Boolean
omit [Fintype ι] in
open Classical in
/-- The singled-out set `singledSet inst (restrTuple inst U V) L` of the decomposition is contained
in the `B` singled-out set. -/
theorem singledSet_subset_singledSetB {U : Finset E} {V : Finset ι} (hthin : inst.PairwiseThin)
    (hb : inst.LegitB U) (hV : V ⊆ U.biUnion inst.vars) (L : Submodule F2 (Space ι)) :
    singledSet inst (restrTuple inst U V) L ⊆ singledSetB inst U V L := by
  rw [singledSet_restrTuple hthin hb hV]
  exact Set.subset_union_left

open Boolean
omit [DecidableEq E] in
open Classical in
/-- **The enlargement does not change the label.**  `reductionOff` only tests `vars e ⊆ I` for
equations `e` of `U_V`, and on those the two sets agree by
`vars_subset_varSingledSet_of_subset_singledSetB`. -/
theorem decompLabel_singledSetB (inst : ThreeLin ι E) (U : Finset E) (V : Finset ι)
    (L : Submodule F2 (Space ι)) (a z : Space ι) :
    decompLabel inst (restrTuple inst U V) (singledSetB inst U V L) a z
      = decompLabel inst (restrTuple inst U V) (varSingledSet inst V L) a z := by
  classical
  have hfilter : (restrTuple inst U V).filter
        (fun e => 2 ≤ weightOn z (inst.vars e) ∧
          ¬ ((inst.vars e : Set ι) ⊆ singledSetB inst U V L))
      = (restrTuple inst U V).filter
        (fun e => 2 ≤ weightOn z (inst.vars e) ∧
          ¬ ((inst.vars e : Set ι) ⊆ varSingledSet inst V L)) := by
    refine Finset.filter_congr ?_
    intro e he
    constructor
    · rintro ⟨hheavy, hoff⟩
      exact ⟨hheavy, fun hsub => hoff (hsub.trans Set.subset_union_left)⟩
    · rintro ⟨hheavy, hoff⟩
      exact ⟨hheavy, fun hsub =>
        hoff (vars_subset_varSingledSet_of_subset_singledSetB he hsub)⟩
  rw [decompLabel, decompLabel, reductionOff, reductionOff, hfilter]

/-! ## Consistency -/

open Boolean
open Classical in
/-- **The two labels agree.**  The paper's "the assignments are consistent", for the label built
by decomposition.

The hypothesis is assignability at the `A` endpoint: every equation lying inside `I_U(L)` is
satisfied by `a`.  Nothing is assumed at the `B` endpoint. -/
theorem decompLabel_eq_of_restriction {U : Finset E} {c : Restriction ι E}
    (hthin : inst.PairwiseThin) (hU : inst.Legit U) (hb : inst.LegitB U)
    (hc : inst.ValidRestriction U c) {L L' : Submodule F2 (Space ι)} (hL' : L' ≤ L)
    {a z : Space ι} (hass : Assignable inst a U L)
    (hz : z ∈ coordSpace (restrictVars inst U c)) :
    decompLabel inst U (singledSet inst U L) a z
      = decompLabel inst (restrTuple inst U (restrictVars inst U c))
          (singledSetB inst U (restrictVars inst U c) L') a z := by
  classical
  have hBA : varSingledSet inst (restrictVars inst U c) L' ⊆ singledSet inst U L :=
    varSingledSet_subset_singledSet hthin hb (restrictVars_subset hc) hL'
  rw [decompLabel_eq_add_sum_defect hU, decompLabel_eq_add_sum_defect (legit_restrTuple hU)]
  congr 1
  refine Finset.sum_subset ?_ ?_
  · -- every term of the `A` sum is a term of the `B` sum
    intro e he
    obtain ⟨heU, hheavy, hoffA⟩ := Finset.mem_filter.1 he
    have heV := mem_restrTuple_of_heavy hU hc heU hz hheavy
    refine Finset.mem_filter.2 ⟨heV, hheavy, fun hsub => hoffA ?_⟩
    exact (vars_subset_varSingledSet_of_subset_singledSetB heV hsub).trans hBA
  · -- the extra terms of the `B` sum lie inside `I_U(L)`, so `a` satisfies them
    intro e he hne
    obtain ⟨heV, hheavy, _⟩ := Finset.mem_filter.1 he
    have hsubA : (inst.vars e : Set ι) ⊆ singledSet inst U L := by
      by_contra hcon
      exact hne (Finset.mem_filter.2 ⟨restrTuple_subset heV, hheavy, hcon⟩)
    exact defect_eq_zero_iff.2 (hass e hsubA)

open Boolean
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- The support hypothesis the `B`-side decomposition needs, supplied by `L' ⊆ X_V` together with
the enlargement: a coordinate of `V` is either a variable of `U_V` or one of the added ones. -/
theorem singledSetB_support {U : Finset E} {V : Finset ι} {L' : Submodule F2 (Space ι)}
    (hLV : L' ≤ coordSpace V) :
    ∀ z ∈ L', ∀ q, z q ≠ 0 →
      q ∈ (restrTuple inst U V).biUnion inst.vars ∨ q ∈ singledSetB inst U V L' := by
  classical
  intro z hz q hq
  have hqV : q ∈ V := by
    by_contra hcon
    exact hq ((mem_coordSpace.1 (hLV hz)) q hcon)
  by_cases hmem : q ∈ (restrTuple inst U V).biUnion inst.vars
  · exact Or.inl hmem
  · exact Or.inr (Or.inr (by simpa using Finset.mem_sdiff.2 ⟨hqV, hmem⟩))

open Boolean
open Classical in
/-- **Consistency as an equality of local functions.**  On `L' ⊆ X_V`, the `B` label at
`(V, L')` is the restriction of the `A` label at `(U, L)`.  This is the form used for the folded
game. -/
theorem decompRes_eq_of_restriction {U : Finset E} {c : Restriction ι E}
    (hthin : inst.PairwiseThin) (hU : inst.Legit U) (hb : inst.LegitB U)
    (hc : inst.ValidRestriction U c) {L L' : Submodule F2 (Space ι)}
    (hL : L ≤ inst.varSpace U) (hL' : L' ≤ L)
    (hLV : L' ≤ coordSpace (restrictVars inst U c))
    {a : Space ι} (hass : Assignable inst a U L) :
    resLE hL' (decompRes hU (Set.Subset.refl (singledSet inst U L))
        (fun _z hz => support_or_mem_of_le_varSpace hL _ hz) a)
      = decompRes (legit_restrTuple hU)
          (singledSet_subset_singledSetB hthin hb (restrictVars_subset hc) L')
          (singledSetB_support hLV) a := by
  ext z
  rw [resLE_apply, decompRes_apply, decompRes_apply]
  exact decompLabel_eq_of_restriction hthin hU hb hc hL' hass (hLV z.2)

end ThreeLin

end UniqueGames.DKKMS
