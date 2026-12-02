import UniqueGames.DKKMS.Completeness.ClassLabel
import UniqueGames.DKKMS.Completeness.BLabel
import UniqueGames.DKKMS.Reduction.FoldedGame

/-!
# DKKMS Section 5.1: the folded constraint, with both canonical labels

Part of the completeness lemma of Section 5.1 of the paper of Dinur, Khot, Kindler, Minzer and
Safra (DKKMS). `UniqueGames.DKKMS.Completeness.ClassLabel` gives the `A` label (the class label
`⟪α, ·⟫|_R`, which unfolds at each member to the decomposition label there) and
`UniqueGames.DKKMS.Completeness.BLabel` gives the `B` label (`bLabel`, a function of the `B`
vertex alone).  This file puts them on an edge and proves the completeness lemma for the folded
game (`foldedGame_completeness`) together with the paper's vertex-removal clause
(`exists_removal`).

The two labels are combined here rather than at `FoldedEdge`, because `FoldedEdge` carries *no*
relation between `edge.right.V` and `edge.witness.U`: it has only `nested : right.L ≤ witness.L`.
The relation is supplied by the edge *distribution*: on `goodEdges` the right endpoint's variable
set is `restrVars inst U p`, which is `restrictVars` of a restriction of `U` by definition.  So the
`V ⊆ vars(U)` that `mem_of_vars_subset` and `varSingledSet_subset_singledSet` need is available
exactly here.

The one hypothesis that is *not* free is `ValidRestriction`: `restrictionFinset` ranges over all
of `Option ι` at each coordinate, so an edge index may name a variable outside its equation.
Such an edge has `stepWeight = 0`, hence weight `0`, so it costs nothing to exclude; but that is
a statement about the weight, not about this constraint, so the lemmas about a single edge take
validity as a hypothesis.
-/

noncomputable section

namespace UniqueGames.DKKMS


open scoped BigOperators
open Boolean

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {ell k : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- On a good edge the right endpoint's variable set comes from a restriction of the left
endpoint's tuple.  This is what `FoldedEdge` alone does not record. -/
theorem bVertexOf_V {x : EdgeIndex ι E ell} (hx : x ∈ goodEdges inst ell k) :
    (bVertexOf hx).V = restrictVars inst x.1.1 (toRestriction x.1.1 x.1.2) :=
  rfl

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Legitimacy of the `B` tuple is free on a good edge.**  The equations inside `V` are the
equations of `U` inside `V` (`restrTuple_eq_instTuple`), and a sub-tuple of a legitimate tuple is
legitimate. -/
theorem legit_instTuple_bVertexOf (hthin : inst.PairwiseThin)
    {x : EdgeIndex ι E ell} (hx : x ∈ goodEdges inst ell k)
    (hvalid : inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2)) :
    inst.Legit (instTuple inst (bVertexOf hx).V) := by
  classical
  rw [bVertexOf_V, ← restrTuple_eq_instTuple (U := x.1.1) hthin (aVertexOf hx).legitB
    (restrictVars_subset hvalid)]
  exact legit_restrTuple (aVertexOf hx).legit

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The `B` singled-out inclusion is free on a good edge.** -/
theorem singledSet_subset_singledSetB'_bVertexOf (hthin : inst.PairwiseThin)
    {x : EdgeIndex ι E ell} (hx : x ∈ goodEdges inst ell k)
    (hvalid : inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2)) :
    singledSet inst (instTuple inst (bVertexOf hx).V) (bVertexOf hx).L
      ⊆ singledSetB' inst (bVertexOf hx).V (bVertexOf hx).L :=
  singledSet_subset_singledSetB' hthin (aVertexOf hx).legitB
    (restrictVars_subset hvalid) (bVertexOf hx).L

/-! ## Invalid restrictions carry no weight

`restrictionFinset` ranges over all of `Option ι` at each coordinate, so an edge index may name a
variable outside its equation.  Such an index is not a restriction in the paper's sense, and the
`B` tuple facts above are unavailable for it — but it also carries weight `0`, since
`stepWeight` gives mass only to variables of the equation itself.  So it can be discarded at no
cost, which is what lets `ValidRestriction` be assumed above.
-/

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **An invalid edge index has weight zero.** -/
theorem edgeWeight_eq_zero_of_not_valid {β : ℝ} {x : EdgeIndex ι E ell}
    (hinv : ¬ inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2)) :
    edgeWeight inst β ell k x = 0 := by
  classical
  have hzero : restrictionWeight inst β x.1.1 x.1.2 = 0 := by
    rw [ValidRestriction] at hinv
    push Not at hinv
    obtain ⟨e, he, i, hei, hnot⟩ := hinv
    rw [toRestriction_mem he] at hei
    refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨e, he⟩) ?_
    rw [hei, stepWeight_some, ite_eq_right hnot]
  rw [edgeWeight, hzero]
  ring

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **The completeness lemma on an edge.**  At an assignable left endpoint, the class label and
the tuple-free `B` label satisfy the folded aggregate constraint.

Both labels are canonical: the `A` side is the single global functional `⟪α, ·⟫` restricted to the
class representative, and the `B` side depends only on the `B` vertex.  So unlike
`foldedEdge_accepts_of_assignable`, this can be read as a pair of assignment *functions*. -/
theorem foldedEdgeOf_accepts_of_assignable (hthin : inst.PairwiseThin)
    {x : EdgeIndex ι E ell} (hx : x ∈ goodEdges inst ell k)
    (hvalid : inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2))
    {α : Space ι} (hass : Assignable inst α (aVertexOf hx).U (aVertexOf hx).L) :
    (foldedEdgeOf hthin hx).Accepts
      (globalRes (dotFun α) (foldedEdgeOf hthin hx).left.repSpace)
      (bLabel inst (bVertexOf hx).V (legit_instTuple_bVertexOf hthin hx hvalid)
        (singledSet_subset_singledSetB'_bVertexOf hthin hx hvalid) (bVertexOf hx).L_le α) := by
  classical
  rw [FoldedEdge.accepts_iff]
  have hnested : (bVertexOf hx).L ≤ (aVertexOf hx).L :=
    (foldedEdgeOf hthin hx).nested
  rw [unfold_decompRes' (foldedEdgeOf hthin hx).witness_mem hass]
  exact (bLabel_eq_resLE_decompRes hthin (aVertexOf hx).legit (aVertexOf hx).legitB hvalid
    (aVertexOf hx).L_le hnested (bVertexOf hx).L_le hass _ _).symm

/-! ## The assignment

`WeightedGame.Assignment` asks for a label at *every* vertex, but the `B` label's side conditions
(legitimacy of `instTuple inst V` and the singled-out inclusion) hold only for the `B` vertices
the distribution produces.  `bLabelTotal` therefore falls back to `0` off that set; on a
good edge the fallback is never taken, by `legit_instTuple_bVertexOf` and
`singledSet_subset_singledSetB'_bVertexOf`.
-/

open Boolean
open Classical in
/-- The `B` label, made total.  Off the vertices where the decomposition is available the value is
irrelevant, and `0` is as good as anything. -/
def bLabelTotal (inst : ThreeLin ι E) (b : BVertex ι ell) (α : Space ι) : LocalFun b.L :=
  if h : inst.Legit (instTuple inst b.V) ∧
      singledSet inst (instTuple inst b.V) b.L ⊆ singledSetB' inst b.V b.L then
    bLabel inst b.V h.1 h.2 b.L_le α
  else 0

omit [DecidableEq E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem bLabelTotal_eq (inst : ThreeLin ι E) (b : BVertex ι ell) (α : Space ι)
    (hleg : inst.Legit (instTuple inst b.V))
    (hI : singledSet inst (instTuple inst b.V) b.L ⊆ singledSetB' inst b.V b.L) :
    bLabelTotal inst b α = bLabel inst b.V hleg hI b.L_le α :=
  dite_eq_left ⟨hleg, hI⟩

open Classical in
/-- **The completeness assignment.**  The `A` side is the single global functional `⟪α, ·⟫`
restricted to each class representative; the `B` side is the decomposition label at each `B`
vertex.  Neither mentions an edge. -/
def completenessAssignment (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (α : Space ι) : (foldedGame hthin β h0 h1 hne hell hlk).Assignment where
  labelA c := globalRes (dotFun α) c.repSpace
  labelB b := bLabelTotal inst b α

open Classical in
/-- **The completeness assignment satisfies every assignable edge.**  This is the semantic half of
the completeness lemma, in the form `WeightedGame.value_ge_of_bad_weight` uses. -/
theorem satisfies_completenessAssignment (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    {α : Space ι} (x : GoodEdge inst ell k)
    (hvalid : inst.ValidRestriction x.1.1.1 (toRestriction x.1.1.1 x.1.1.2))
    (hass : Assignable inst α (aVertexOf x.2).U (aVertexOf x.2).L) :
    (foldedGame hthin β h0 h1 hne hell hlk).Satisfies
      (completenessAssignment hthin h0 h1 hne hell hlk α) x := by
  classical
  show (foldedEdgeOf hthin x.2).Accepts
      (globalRes (dotFun α) (FoldedVertex.mk (aVertexOf x.2)).repSpace)
      (bLabelTotal inst (bVertexOf x.2) α)
  rw [bLabelTotal_eq inst (bVertexOf x.2) α (legit_instTuple_bVertexOf hthin x.2 hvalid)
    (singledSet_subset_singledSetB'_bVertexOf hthin x.2 hvalid)]
  exact foldedEdgeOf_accepts_of_assignable hthin x.2 hvalid hass

/-! ## The weight of the edges the assignment misses

`value_ge_of_bad_weight` wants the complement of the satisfied set to be light.  An edge is missed
when it is invalid or its left endpoint is not assignable, and those are bounded separately: the
invalid ones carry weight `0` outright, and the non-assignable ones are exactly what
`completeness_assignable_fraction` counts.
-/

open Boolean
open Classical in
/-- The edges the completeness assignment is proved to satisfy. -/
def CompletenessGood (inst : ThreeLin ι E) (α : Space ι) (x : EdgeIndex ι E ell) : Prop :=
  inst.ValidRestriction x.1.1 (toRestriction x.1.1 x.1.2) ∧
    Assignable inst α x.1.1 (x.2.2 : Submodule F2 (Space ι))

open Boolean
open Classical in
/-- **The non-assignable mass is the paper's `kε`.**  This is
`completeness_assignable_fraction` read through the flattening identity: the assignable
indicator depends only on `(U, L)`, so it is a legitimate `graphExp` integrand. -/
theorem sum_edgeWeight_not_assignable_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hthin : inst.PairwiseThin) (hell : ell ≤ k) (hne : (legitTuples inst k).Nonempty)
    (α : Space ι) :
    ∑ x ∈ edgeSupport inst ell k, edgeWeight inst β ell k x
        * (if Assignable inst α x.1.1 (x.2.2 : Submodule F2 (Space ι)) then (0 : ℝ) else 1)
      ≤ (∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ))
          / ((legitTuples inst k).card : ℝ) := by
  classical
  have hgraph := completeness_assignable_fraction (inst := inst) (ell := ell) h0 h1 hthin hell
    hne α
  rw [graphExp_eq_sum_support] at hgraph
  have htot := sum_edgeWeight_support (inst := inst) (ell := ell) (β := β) h0 h1 hne hell
  have hsplit : ∑ x ∈ edgeSupport inst ell k, edgeWeight inst β ell k x
        * (if Assignable inst α x.1.1 (x.2.2 : Submodule F2 (Space ι)) then (0 : ℝ) else 1)
      = (∑ x ∈ edgeSupport inst ell k, edgeWeight inst β ell k x)
        - ∑ x ∈ edgeSupport inst ell k, edgeWeight inst β ell k x
            * (if Assignable inst α x.1.1 (x.2.2 : Submodule F2 (Space ι)) then (1 : ℝ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> ring
  rw [hsplit, htot]
  linarith

open Boolean
open Classical in
/-- The bad set: the edges of the game whose left endpoint is not assignable.  Validity is not
part of the condition: the game's edge set already excludes the invalid indices. -/
def badCompletenessEdges (inst : ThreeLin ι E) (α : Space ι) (ell k : ℕ) :
    Finset (GoodEdge inst ell k) :=
  (validGoodEdges inst ell k).filter fun x =>
    ¬ Assignable inst α x.1.1.1 (x.1.2.2 : Submodule F2 (Space ι))

open Boolean
open Classical in
/-- **The bad set is light.**  Every member has a non-assignable left
endpoint, so the bound is `sum_edgeWeight_not_assignable_le`. -/
theorem sum_edgeWeight_badCompletenessEdges_le {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hthin : inst.PairwiseThin) (hell : ell ≤ k) (hne : (legitTuples inst k).Nonempty)
    (α : Space ι) :
    ∑ x ∈ badCompletenessEdges inst α ell k, edgeWeight inst β ell k x.1
      ≤ (∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ))
          / ((legitTuples inst k).card : ℝ) := by
  classical
  refine le_trans ?_ (sum_edgeWeight_not_assignable_le h0 h1 hthin hell hne α)
  have hstep : ∑ x ∈ badCompletenessEdges inst α ell k, edgeWeight inst β ell k x.1
      ≤ ∑ x ∈ (Finset.univ : Finset (GoodEdge inst ell k)),
          (if ¬ Assignable inst α x.1.1.1 (x.1.2.2 : Submodule F2 (Space ι)) then
            edgeWeight inst β ell k x.1 else 0) := by
    rw [badCompletenessEdges, Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
    · intro x _ _
      split
      · exact edgeWeight_nonneg h0 h1 k _
      · exact le_rfl
  refine hstep.trans ?_
  have hattach : ∑ x ∈ (Finset.univ : Finset (GoodEdge inst ell k)),
        (if ¬ Assignable inst α x.1.1.1 (x.1.2.2 : Submodule F2 (Space ι)) then
          edgeWeight inst β ell k x.1 else 0)
      = ∑ y ∈ goodEdges inst ell k,
          (if ¬ Assignable inst α y.1.1 (y.2.2 : Submodule F2 (Space ι)) then
            edgeWeight inst β ell k y else 0) := by
    rw [← Finset.attach_eq_univ]
    exact Finset.sum_attach (goodEdges inst ell k) fun y =>
      if ¬ Assignable inst α y.1.1 (y.2.2 : Submodule F2 (Space ι)) then
        edgeWeight inst β ell k y else 0
  rw [hattach]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg goodEdges_subset ?_) ?_
  · intro y _ _
    split
    · exact edgeWeight_nonneg h0 h1 k _
    · exact le_rfl
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hass : Assignable inst α y.1.1 (y.2.2 : Submodule F2 (Space ι))
  · rw [ite_eq_right (by simpa using hass), ite_eq_left hass, mul_zero]
  · rw [ite_eq_left hass, ite_eq_right hass, mul_one]

/-! ## The completeness lemma

The two halves meet: the assignment satisfies every good edge, and the rest is light.
-/

open Boolean
open Classical in
/-- **The completeness lemma of Section 5.1.**  If `α` satisfies all but `Eq'` of the equations,
the completeness assignment has value at least `1 - (Σ_{e ∈ Eq'} deg e)/(|𝒰| · goodMass)`.

The `goodMass` in the denominator renormalizes the edge distribution: the paper's edge
distribution is implicitly conditioned on `L ∩ H_U = {0}`, and `goodMass_add_badMass` bounds the
discarded part by `2^{ℓ+2}/2^k`.  Up to that factor this is the paper's `1 - kε`, with the union
bound weighted by tuple degrees exactly as in `completeness_fraction`. -/
theorem foldedGame_completeness (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) (α : Space ι) :
    1 - (∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ))
          / (((legitTuples inst k).card : ℝ) * goodMass inst β ell k)
      ≤ (foldedGame hthin β h0 h1 hne hell hlk).value
          (completenessAssignment hthin h0 h1 hne hell hlk α) := by
  classical
  have hpos : 0 < goodMass inst β ell k := goodMass_pos h0 h1 hne hell hlk
  refine (foldedGame hthin β h0 h1 hne hell hlk).value_ge_of_bad_weight
    (R := badCompletenessEdges inst α ell k) (Finset.filter_subset _ _) ?_ ?_
  · -- every edge of the game outside the bad set is satisfied
    intro x hxe hx
    have hvalid : inst.ValidRestriction x.1.1.1 (toRestriction x.1.1.1 x.1.1.2) :=
      mem_validGoodEdges.1 hxe
    have hass : Assignable inst α x.1.1.1 (x.1.2.2 : Submodule F2 (Space ι)) := by
      by_contra hcon
      exact hx (Finset.mem_filter.2 ⟨hxe, hcon⟩)
    exact satisfies_completenessAssignment hthin h0 h1 hne hell hlk x hvalid hass
  · -- and the bad set is light
    have hsum : ∑ x ∈ badCompletenessEdges inst α ell k,
        (foldedGame hthin β h0 h1 hne hell hlk).weight x
        = (∑ x ∈ badCompletenessEdges inst α ell k, edgeWeight inst β ell k x.1)
            / goodMass inst β ell k := by
      simp only [foldedGame_weight]
      rw [← Finset.sum_div]
    rw [hsum, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right
      (sum_edgeWeight_badCompletenessEdges_le h0 h1 hthin hell hne α) hpos.le

/-! ## The paper's removal clause

> If `𝒞 ∈ Ã` is such that `I(𝒞)` contains all three variables from some `e ∈ Eq'` we will *not*
> assign it.  For every other `𝒞`, we let `Ã(𝒞) := A(U₀,L₀)`.

That criterion reads only the class, so it deletes *vertices* rather than edges, which is what
the "moreover" clause of the paper's main theorem (`BundledGame.AlmostPerfect`) needs and what a
value bound alone does not give.  Both halves are below: every valid edge avoiding the deleted set
is satisfied, and the deleted set carries the same mass the value bound already charged.

The vertex *fraction* is not bounded here.  `AlmostPerfect` counts deleted vertices against all
vertices, which needs `Ã` as a `Finset` and a vertex measure; what is proved here is the edge
mass, which is what `value_ge_of_removal` uses.
-/

/-- **The paper's criterion for leaving a class unassigned**: `I(𝒞)` contains every variable of
some equation `α` fails. -/
def ClassUnassignable (inst : ThreeLin ι E) (α : Space ι) {hthin : inst.PairwiseThin}
    (c : FoldedVertex hthin k ell) : Prop :=
  ∃ e : E, ¬ inst.Satisfies α e ∧ (inst.vars e : Set ι) ⊆ classSingled c

/-- `Decidable` instances for the criterion, and for it composed with a reindexing map.

Both are `Classical.dec`, but declaring them as *instances* is what matters: the deleted-vertex
`Finset` and the filters that compare against it then resolve to the same term.  Leaving it to
`Classical.propDecidable` from an ambient `open Classical` does not work — the instance is
re-synthesized at each use site, and the resulting `Finset`s print identically yet are not
definitionally equal.  The composed form is needed because `removedClasses` filters on
`ClassUnassignable ∘ foldedVertexEquivFin.symm`, and instance search will not go under the
composition on its own. -/
instance decidableClassUnassignable (inst : ThreeLin ι E) (α : Space ι)
    {hthin : inst.PairwiseThin} (c : FoldedVertex hthin k ell) :
    Decidable (ClassUnassignable inst α c) :=
  Classical.dec _

instance decidablePredClassUnassignable (inst : ThreeLin ι E) (α : Space ι)
    {hthin : inst.PairwiseThin} {γ : Type*} (f : γ → FoldedVertex hthin k ell) :
    DecidablePred fun a => ClassUnassignable inst α (f a) :=
  fun _ => Classical.dec _

open Classical in
/-- **Every valid edge outside the deleted set is satisfied.**  Assignability at the left endpoint
is exactly the negation of the criterion, once `singledSet_eq_of_mk_eq` identifies `I_U(L)` with
`I(𝒞)`. -/
theorem satisfies_of_not_classUnassignable (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    {α : Space ι} (x : GoodEdge inst ell k)
    (hvalid : inst.ValidRestriction x.1.1.1 (toRestriction x.1.1.1 x.1.1.2))
    (hnot : ¬ ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x)) :
    (foldedGame hthin β h0 h1 hne hell hlk).Satisfies
      (completenessAssignment hthin h0 h1 hne hell hlk α) x := by
  classical
  refine satisfies_completenessAssignment hthin h0 h1 hne hell hlk x hvalid ?_
  intro e he
  by_contra hcon
  refine hnot ⟨e, hcon, ?_⟩
  show (inst.vars e : Set ι) ⊆ classSingled (FoldedVertex.mk (aVertexOf x.2))
  rwa [← singledSet_eq_of_mk_eq (a := aVertexOf x.2) rfl]

open Classical in
/-- **The deleted set carries little mass.**  An edge whose class is deleted has a non-assignable
left endpoint, so it is already counted by `sum_edgeWeight_badCompletenessEdges_le`. -/
theorem sum_weight_classUnassignable_le (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β)
    (h1 : β ≤ 1) (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k)
    (α : Space ι) :
    ∑ x ∈ (validGoodEdges inst ell k).filter fun x =>
        ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x),
      (foldedGame hthin β h0 h1 hne hell hlk).weight x
      ≤ (∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ))
          / (((legitTuples inst k).card : ℝ) * goodMass inst β ell k) := by
  classical
  have hpos : 0 < goodMass inst β ell k := goodMass_pos h0 h1 hne hell hlk
  have hsub : ((validGoodEdges inst ell k).filter fun x =>
      ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x))
      ⊆ badCompletenessEdges inst α ell k := by
    intro x hx
    obtain ⟨hxe, hcu⟩ := Finset.mem_filter.1 hx
    obtain ⟨e, hne', hsubv⟩ := hcu
    rw [badCompletenessEdges, Finset.mem_filter]
    refine ⟨hxe, fun hass => hne' ?_⟩
    refine hass e ?_
    show (inst.vars e : Set ι) ⊆ singledSet inst (aVertexOf x.2).U (aVertexOf x.2).L
    rw [singledSet_eq_of_mk_eq (a := aVertexOf x.2) rfl]
    exact hsubv
  have hmono : ∑ x ∈ (validGoodEdges inst ell k).filter fun x =>
        ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x),
      (foldedGame hthin β h0 h1 hne hell hlk).weight x
      ≤ ∑ x ∈ badCompletenessEdges inst α ell k,
          (foldedGame hthin β h0 h1 hne hell hlk).weight x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ =>
      (foldedGame hthin β h0 h1 hne hell hlk).weight_nonneg y
        (Finset.filter_subset _ _ hy)
  refine hmono.trans ?_
  have hsum : ∑ x ∈ badCompletenessEdges inst α ell k,
      (foldedGame hthin β h0 h1 hne hell hlk).weight x
      = (∑ x ∈ badCompletenessEdges inst α ell k, edgeWeight inst β ell k x.1)
          / goodMass inst β ell k := by
    simp only [foldedGame_weight]
    rw [← Finset.sum_div]
  rw [hsum, div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right
    (sum_edgeWeight_badCompletenessEdges_le h0 h1 hthin hell hne α) hpos.le

/-! ## The removal clause in the form `AlmostPerfect` needs

`WeightedBundledGame.AlmostPerfect` asks for vertex sets whose deletion leaves *every* remaining
edge satisfied.  Edge indices whose restriction names a variable outside its equation would
obstruct this: the completeness label says nothing about them, and no vertex deletion removes
them, since such an index can share both endpoints with valid ones.  They carry no mass, so the
*value* bound is unaffected, but `AlmostPerfect` is a combinatorial clause, and a zero-mass edge
still has to be satisfied or deleted.

`foldedGame` (module `UniqueGames.DKKMS.Reduction.FoldedGame`) is therefore built on
`validGoodEdges`, and the two halves below combine: every edge of the game outside the deleted
classes is satisfied, and the deleted classes carry little mass.
-/

open Classical in
/-- **The removal clause, in one piece.**  Deleting the classes whose `I(𝒞)` swallows an
unsatisfied equation leaves every remaining constraint satisfied, and costs little mass. -/
theorem exists_removal (hthin : inst.PairwiseThin) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) (α : Space ι) :
    (∑ x ∈ (foldedGame hthin β h0 h1 hne hell hlk).edges.filter fun x =>
        ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x),
      (foldedGame hthin β h0 h1 hne hell hlk).weight x)
        ≤ (∑ e ∈ unsatEqs inst α, (tupleDeg inst k e : ℝ))
            / (((legitTuples inst k).card : ℝ) * goodMass inst β ell k)
      ∧ ∀ x ∈ (foldedGame hthin β h0 h1 hne hell hlk).edges,
          ¬ ClassUnassignable inst α ((foldedGame hthin β h0 h1 hne hell hlk).left x) →
          (foldedGame hthin β h0 h1 hne hell hlk).Satisfies
            (completenessAssignment hthin h0 h1 hne hell hlk α) x := by
  classical
  refine ⟨sum_weight_classUnassignable_le hthin h0 h1 hne hell hlk α, fun x hxe hnot => ?_⟩
  exact satisfies_of_not_classUnassignable hthin h0 h1 hne hell hlk x
    (mem_validGoodEdges.1 hxe) hnot

end ThreeLin

end UniqueGames.DKKMS
