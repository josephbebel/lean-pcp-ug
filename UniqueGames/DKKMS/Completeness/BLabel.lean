import UniqueGames.DKKMS.Completeness.LabelConsistency

/-!
# DKKMS Section 5.1: the `B` label depends only on the `B` vertex

In the completeness proof of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof of the
2-to-1 Games Conjecture?* (Lemma (Completeness), Section 5.1), the `B` label at `(V, L')` is built
(module `UniqueGames.DKKMS.Completeness.LabelConsistency`) from the sub-tuple
`U_V = restrTuple inst U V`, which mentions the edge's tuple `U`.  An assignment of the game may
not do that: `WeightedGame.Assignment` gives the `B` label a `BVertex`, and nothing else.

The dependence on `U` is only apparent, and this file removes it.  `restrTuple inst U V` is
*defined* as the equations of `U` lying inside `V`, but by `mem_of_vars_subset` an equation lying
inside `V` is automatically an equation of `U`, so the tuple is "every equation of the instance
lying inside `V`", which is `instTuple` below and mentions no `U`.

With that, the `B` label

  `bLabel inst V L' α`

is a function of the `B` vertex and the assignment alone.  Legitimacy of `instTuple` is *not*
automatic (two equations inside `V` could share a variable in general), so it is a hypothesis,
obtained from the edge; but it is a `Prop`, so by proof irrelevance the label does not depend on
which proof is supplied.  `bLabel_eq_resLE_decompRes` is the consistency step of the completeness
proof in this form.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E}

/-! ## The tuple of a variable set -/

open Classical in
/-- Every equation of the instance lying inside `V`.  This is `restrTuple inst U V` with the `U`
removed; `restrTuple_eq_instTuple` says they agree whenever `V` came from a tuple. -/
def instTuple (inst : ThreeLin ι E) (V : Finset ι) : Finset E :=
  Finset.univ.filter fun e => inst.vars e ⊆ V

omit [Fintype ι] [DecidableEq E] in
open Classical in
@[simp] theorem mem_instTuple {V : Finset ι} {e : E} :
    e ∈ instTuple inst V ↔ inst.vars e ⊆ V := by
  rw [instTuple, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [Fintype ι] in
open Classical in
/-- **The `U` was spurious.**  An equation lying inside `V` is automatically an equation of `U`,
so restricting `U` to `V` and taking every equation inside `V` give the same tuple. -/
theorem restrTuple_eq_instTuple {U : Finset E} {V : Finset ι} (hthin : inst.PairwiseThin)
    (hb : inst.LegitB U) (hV : V ⊆ U.biUnion inst.vars) :
    restrTuple inst U V = instTuple inst V := by
  classical
  ext e
  rw [mem_restrTuple, mem_instTuple]
  exact ⟨fun h => h.2, fun h => ⟨mem_of_vars_subset hthin hb hV h, h⟩⟩

/-! ## The `B` singled-out set and label, without a tuple -/

open Boolean
open Classical in
/-- The `B` singled-out set of `(V, L)` without reference to a tuple: the variables of `V` singled
out by `L` (`varSingledSet`), together with the variables of `V` that lie in no equation inside
`V`.  It agrees with `singledSetB` (`singledSetB_eq`). -/
def singledSetB' (inst : ThreeLin ι E) (V : Finset ι) (L : Submodule F2 (Space ι)) : Set ι :=
  varSingledSet inst V L ∪ ↑(V \ (instTuple inst V).biUnion inst.vars)

open Boolean
omit [Fintype ι] in
open Classical in
theorem singledSetB_eq {U : Finset E} {V : Finset ι} (hthin : inst.PairwiseThin)
    (hb : inst.LegitB U) (hV : V ⊆ U.biUnion inst.vars) (L : Submodule F2 (Space ι)) :
    singledSetB inst U V L = singledSetB' inst V L := by
  rw [singledSetB, singledSetB', restrTuple_eq_instTuple hthin hb hV]

open Boolean
omit [Fintype ι] in
open Classical in
/-- The singled-out set `singledSet inst (instTuple inst V) L` of the decomposition is contained in
the tuple-free `B` singled-out set. -/
theorem singledSet_subset_singledSetB' {U : Finset E} {V : Finset ι} (hthin : inst.PairwiseThin)
    (hb : inst.LegitB U) (hV : V ⊆ U.biUnion inst.vars) (L : Submodule F2 (Space ι)) :
    singledSet inst (instTuple inst V) L ⊆ singledSetB' inst V L := by
  rw [← restrTuple_eq_instTuple hthin hb hV, ← singledSetB_eq hthin hb hV]
  exact singledSet_subset_singledSetB hthin hb hV L

open Boolean
omit [Fintype ι] [DecidableEq E] in
open Classical in
/-- Every variable in the support of a vector of `L ≤ coordSpace V` lies in an equation inside `V`
or in the tuple-free `B` singled-out set. -/
theorem singledSetB'_support {V : Finset ι} {L : Submodule F2 (Space ι)}
    (hLV : L ≤ coordSpace V) :
    ∀ z ∈ L, ∀ q, z q ≠ 0 →
      q ∈ (instTuple inst V).biUnion inst.vars ∨ q ∈ singledSetB' inst V L := by
  classical
  intro z hz q hq
  have hqV : q ∈ V := by
    by_contra hcon
    exact hq ((mem_coordSpace.1 (hLV hz)) q hcon)
  by_cases hmem : q ∈ (instTuple inst V).biUnion inst.vars
  · exact Or.inl hmem
  · exact Or.inr (Or.inr (by simpa using Finset.mem_sdiff.2 ⟨hqV, hmem⟩))

open Boolean
open Classical in
/-- **The `B` label.**  A function of the `B` vertex `(V, L')` and the assignment `α` only.

Legitimacy of `instTuple inst V` is a hypothesis rather than a fact — two equations inside `V`
could share a variable for a general instance — but it is a `Prop`, so proof irrelevance makes
the label independent of the proof supplied. -/
def bLabel (inst : ThreeLin ι E) (V : Finset ι) {L : Submodule F2 (Space ι)}
    (hleg : inst.Legit (instTuple inst V)) (hI : singledSet inst (instTuple inst V) L ⊆
      singledSetB' inst V L) (hLV : L ≤ coordSpace V) (α : Space ι) : LocalFun L :=
  decompRes hleg hI (singledSetB'_support hLV) α

open Boolean
omit [DecidableEq E] in
open Classical in
@[simp] theorem bLabel_apply (inst : ThreeLin ι E) (V : Finset ι)
    {L : Submodule F2 (Space ι)} (hleg : inst.Legit (instTuple inst V))
    (hI : singledSet inst (instTuple inst V) L ⊆ singledSetB' inst V L)
    (hLV : L ≤ coordSpace V) (α : Space ι) (z : L) :
    bLabel inst V hleg hI hLV α z
      = decompLabel inst (instTuple inst V) (singledSetB' inst V L) α (z : Space ι) :=
  rfl

/-! ## Consistency, with the tuple-free `B` label -/

open Boolean
open Classical in
/-- **The consistency step of DKKMS Lemma (Completeness), with the tuple-free `B` label.**  On
`L' ⊆ X_V`, the tuple-free `B` label at `(V, L')` is the restriction of the `A` label at `(U, L)`.

This is `decompRes_eq_of_restriction` with `restrTuple_eq_instTuple` substituted; the `B` side
now mentions only its own vertex. -/
theorem bLabel_eq_resLE_decompRes {U : Finset E} {c : Restriction ι E}
    (hthin : inst.PairwiseThin) (hU : inst.Legit U) (hb : inst.LegitB U)
    (hc : inst.ValidRestriction U c) {L L' : Submodule F2 (Space ι)}
    (hL : L ≤ inst.varSpace U) (hL' : L' ≤ L)
    (hLV : L' ≤ coordSpace (restrictVars inst U c))
    {α : Space ι} (hass : Assignable inst α U L)
    (hleg : inst.Legit (instTuple inst (restrictVars inst U c)))
    (hI : singledSet inst (instTuple inst (restrictVars inst U c)) L'
      ⊆ singledSetB' inst (restrictVars inst U c) L') :
    bLabel inst (restrictVars inst U c) hleg hI hLV α
      = resLE hL' (decompRes hU (Set.Subset.refl (singledSet inst U L))
          (fun _z hz => support_or_mem_of_le_varSpace hL _ hz) α) := by
  classical
  ext z
  rw [bLabel_apply, resLE_apply, decompRes_apply,
    ← restrTuple_eq_instTuple hthin hb (restrictVars_subset hc),
    ← singledSetB_eq hthin hb (restrictVars_subset hc)]
  exact (decompLabel_eq_of_restriction hthin hU hb hc hL' hass (hLV z.2)).symm

end ThreeLin

end UniqueGames.DKKMS
