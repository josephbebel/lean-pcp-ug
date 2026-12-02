import UniqueGames.DKKMS.TheoremB.FoldedVertexCount

/-!
# Surjectivity of good-edge endpoints onto `AVertex`

Every `AVertex` of the DKKMS reduction is the left endpoint of a good edge, and every folded class
contains such an endpoint.  The all-`none` restriction keeps the full variable space `X_U`;
choosing a member of `zoom (ell - 1) ⊥ a.L` then gives the required edge.  The vertex fields
supply the legitimate source tuple, containment in `X_U`, and the condition `a.L ⊓ H_U = ⊥`.

No regularity or `ell + 2 < k` hypothesis is needed.  Nonemptiness of the source-tuple family
is supplied by the given vertex.  At `ell = 0`, natural subtraction gives `ell - 1 = 0` and
`a.L = ⊥`, so the same construction applies.

Surjectivity ensures that enumerating folded classes through good edges, as the Turing-machine
implementation of the reduction does, misses no class.  It does not provide the `PFoldRel`
equality test that first-occurrence numbering needs.  The cardinality corollaries give at least
`2 ^ 9` good edges for `blockInst (Fin 10)` with `k = 10` and `ell = 1`.
-/

noncomputable section

namespace UniqueGames.DKKMS

open Boolean Boolean

namespace ThreeLin
open Grassmann

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq E] [Fintype E]
variable {inst : ThreeLin ι E} {k ell : ℕ}
variable [Fintype (Space ι)] [Module.Finite F2 (Space ι)]

/-! ## §1  The all-`none` restriction keeps `X_U` -/

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- The all-`none` restriction of `U` keeps every equation whole, so its variable set is the
full variable set of `U`. -/
theorem restrVars_none (inst : ThreeLin ι E) (U : Finset E) :
    restrVars inst U (fun _ _ => none) = U.biUnion inst.vars := by
  classical
  refine Finset.ext fun i => ?_
  rw [restrVars, mem_restrictVars, Finset.mem_biUnion]
  have hkept : ∀ e ∈ U, keptVars inst (toRestriction U fun _ _ => none) e = inst.vars e :=
    fun e he => keptVars_none (by rw [toRestriction_mem he])
  exact ⟨fun ⟨e, he, hi⟩ => ⟨e, he, by rwa [hkept e he] at hi⟩,
    fun ⟨e, he, hi⟩ => ⟨e, he, by rwa [hkept e he]⟩⟩

omit [Fintype ι] [Fintype E] [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
/-- Consequently the `B`-side zoom-out of the all-`none` restriction is the full `X_U`. -/
theorem coordSpace_restrVars_none (inst : ThreeLin ι E) (U : Finset E) :
    coordSpace (restrVars inst U (fun _ _ => none)) = inst.varSpace U := by
  rw [restrVars_none, inst.varSpace_eq_coordSpace]

/-! ## §2  Endpoint surjectivity -/

open Boolean
omit [Fintype (Space ι)] in
open Classical in
/-- **`aVertexOf` is surjective onto `AVertex inst k ell`.**  Every `A`-vertex is the left
endpoint of some good edge — indeed of one whose restriction singles nothing out. -/
theorem exists_mem_goodEdges_aVertexOf_eq (a : AVertex inst k ell) :
    ∃ (x : EdgeIndex ι E ell) (hx : x ∈ goodEdges inst ell k), aVertexOf hx = a := by
  classical
  obtain ⟨Lp, hLp⟩ := zoom_nonempty (V := Space ι) (ell := ell - 1) (Q := ⊥)
    (W := (a.L : Submodule F2 (Space ι))) bot_le (by simp)
    (by rw [a.finrank_L]; omega)
  rw [mem_zoom] at hLp
  refine ⟨(⟨a.U, fun _ _ => none⟩, (Lp, ⟨a.L, a.finrank_L⟩)), ?_, rfl⟩
  rw [mem_goodEdges]
  refine ⟨?_, a.L_inf⟩
  rw [edgeSupport, Finset.mem_filter]
  refine ⟨?_, ?_, ?_⟩
  · rw [edgeIndexSet, Finset.mem_product]
    exact ⟨Finset.mem_sigma.2 ⟨mem_legitTuples.2 ⟨a.card_U, a.legit, a.legitB⟩,
      mem_restrictionFinset⟩, Finset.mem_univ _⟩
  · show Lp ∈ zoom (ell - 1) ⊥ (coordSpace (restrVars inst a.U fun _ _ => none))
    rw [coordSpace_restrVars_none]
    exact mem_zoom.2 ⟨bot_le, hLp.2.trans a.L_le⟩
  · exact mem_zoom.2 ⟨hLp.2, a.L_le⟩

omit [Fintype (Space ι)] in
open Classical in
/-- The same statement as a `Function.Surjective`, over the good edges as a subtype. -/
theorem aVertexOf_surjective :
    Function.Surjective fun x : {x : EdgeIndex ι E ell // x ∈ goodEdges inst ell k} =>
      aVertexOf (k := k) x.2 := by
  intro a
  obtain ⟨x, hx, hxa⟩ := exists_mem_goodEdges_aVertexOf_eq a
  exact ⟨⟨x, hx⟩, hxa⟩

omit [Fintype (Space ι)] in
open Classical in
/-- Every folded class is the class of a good edge's left endpoint.  Hence first-occurrence
numbering along good edges covers all of `FoldedVertex hthin k ell`. -/
theorem exists_mem_goodEdges_foldedVertex_mk {hthin : inst.PairwiseThin}
    (c : FoldedVertex hthin k ell) :
    ∃ (x : EdgeIndex ι E ell) (hx : x ∈ goodEdges inst ell k),
      (FoldedVertex.mk (aVertexOf hx) : FoldedVertex hthin k ell) = c := by
  obtain ⟨x, hx, hxa⟩ := exists_mem_goodEdges_aVertexOf_eq (inst := inst) c.rep
  exact ⟨x, hx, by rw [hxa, FoldedVertex.mk_rep]⟩

omit [Fintype (Space ι)] in
open Classical in
/-- The folded left endpoint of the folded game is surjective onto the classes. -/
theorem foldedVertex_mk_aVertexOf_surjective {hthin : inst.PairwiseThin} :
    Function.Surjective fun x : {x : EdgeIndex ι E ell // x ∈ goodEdges inst ell k} =>
      (FoldedVertex.mk (aVertexOf (k := k) x.2) : FoldedVertex hthin k ell) := by
  intro c
  obtain ⟨x, hx, hxc⟩ := exists_mem_goodEdges_foldedVertex_mk c
  exact ⟨⟨x, hx⟩, hxc⟩

/-! ## §3  The statement is not vacuous

`AVertex` is a structure with eight fields; a surjectivity statement about it says nothing if the
type is empty.  It is not: `BlockInst.two_pow_nine_le_card_foldedVertex_fin_ten` exhibits
`2 ^ 9` distinct *folded classes* at `blockInst (Fin 10)`, `k = 10`, `ℓ = 1` — a bound stated at
the `card_U`-carrying `AVertex`, hence at the very type in question.  Pushed through the
surjectivity, it says that instance has at least `2 ^ 9` good edges.
-/

omit [Fintype (Space ι)] in
open Classical in
/-- Surjectivity, counted: the folded classes are at most the good edges. -/
theorem card_foldedVertex_le_card_goodEdges (hthin : inst.PairwiseThin) (k ell : ℕ) :
    Nat.card (FoldedVertex hthin k ell) ≤ (goodEdges inst ell k).card := by
  classical
  refine le_trans (Nat.card_le_card_of_surjective _ foldedVertex_mk_aVertexOf_surjective) ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Not vacuous**: at `blockInst (Fin 10)` with `k = 10`, `ℓ = 1` there are at least `2 ^ 9`
good edges, because there are at least that many folded classes and every one of them is the
class of some good edge's left endpoint. -/
theorem two_pow_nine_le_card_goodEdges_fin_ten :
    2 ^ 9 ≤ (goodEdges (BlockInst.blockInst (Fin 10)) 1 10).card :=
  le_trans BlockInst.two_pow_nine_le_card_foldedVertex_fin_ten
    (card_foldedVertex_le_card_goodEdges _ _ _)

/-! ## Numbering consequences and limitations

Surjectivity supplies coverage for first-occurrence numbering along the good edges, ensuring
that its class count is `Nat.card (FoldedVertex hthin k ell)`, as `UniqueGames.DKKMS.Relabelled`
requires.  It does not remove the need to decide equality of folded endpoints: the machine must
test `PFoldRel` between two good-edge records using the common-frame pair test at `6k` columns.

The class-index output occupies one word per record and is read by subsequent commands, so it
needs room in memory: by `leftIndexBand_does_not_fit` such a band does not fit above the scratch
region once it is wider than the reserve.  `UniqueGames.DKKMS.Machine.Class.FirstOccurrenceLayout`
places the class bands in the reserved region inside `goodEdgeIndex`, above the scratch region.
Its class index and value envelopes equal `goodEdgeIndex` and `goodEdgeValue`.  The numbering
specification is `ThreeLin.ClassIndexListing` in `UniqueGames.DKKMS.Machine.Class.FirstOccurrence`.
-/

end ThreeLin

end UniqueGames.DKKMS
