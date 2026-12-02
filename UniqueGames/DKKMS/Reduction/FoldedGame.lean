import UniqueGames.DKKMS.Reduction.UnfoldedGame
import UniqueGames.DKKMS.Reduction.FoldedGraph

/-!
# DKKMS Section 4.2: `G_folded` as a weighted constraint graph

`UniqueGames.DKKMS.Reduction.UnfoldedGame` builds `G_unfolded` as a weighted game; this file builds
the graph the paper reduces to,

> `G_folded` is the instance obtained from `G_unfolded` by *folding* the left side: the vertices
> are the classes `𝒞(U,L)`, an assignment to a class is a linear function on its representative
> `R`, and the constraint is the aggregate of the unfolded constraints at the members of the
> class.

The paper's `A`-side condition is `L ∩ H_U = {0}`: it is part of the vertex set `A` but the edge
distribution does not condition on it (`ERRATA.md` E233), so the folded graph is built on the edges
that satisfy it and the weight is renormalized. `ThreeLin.badEdgeWeight_small` says the discarded
mass is at most `2^{ℓ+2}/2^k`, so for `ℓ + 2 < k` the renormalizing factor is positive.  That
inequality is the only hypothesis this file adds to those `G_unfolded` needs, and it is weaker
than the paper's own regime `ℓ ≪ k`.

## Contents

The game itself (`foldedGame`), including that the renormalized weights form a probability
distribution, together with the accounting it rests on: `goodMass_add_badMass` (kept and discarded
mass partition the support) and `goodMass_pos`.

The folded constraints are `2`-to-`1` (`foldedGame_isDTo1`).  The proof uses
`ThreeLin.generalPosition`, proved from the properties of Section 4.3, to obtain the
unfolding-extension property for a pair of class members.  General position is a theorem, not a
hypothesis of `foldedGame`.

Completeness and soundness for `G_folded` (the paper's Lemmas (Completeness) and (Soundness) of
§5) are proved in other modules.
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

/-! ## The edges the folded graph keeps -/

open Boolean
open Classical in
/-- The flat edges whose left endpoint satisfies the paper's `A`-side condition `L ∩ H_U = {0}` —
the complement of `badEdges` inside `edgeSupport`. -/
def goodEdges (inst : ThreeLin ι E) (ell k : ℕ) : Finset (EdgeIndex ι E ell) :=
  (edgeSupport inst ell k).filter fun x =>
    (x.2.2 : Submodule F2 (Space ι)) ⊓ inst.eqSpace x.1.1 = ⊥

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem mem_goodEdges {x : EdgeIndex ι E ell} :
    x ∈ goodEdges inst ell k ↔
      x ∈ edgeSupport inst ell k ∧ (x.2.2 : Submodule F2 (Space ι)) ⊓ inst.eqSpace x.1.1 = ⊥ := by
  classical
  rw [goodEdges, Finset.mem_filter]

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem goodEdges_subset : goodEdges inst ell k ⊆ edgeSupport inst ell k :=
  Finset.filter_subset _ _

/-! ## Reading an `AVertex` and a `BVertex` off a good edge -/

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
theorem mem_legitTuples_of_mem_edgeSupport {x : EdgeIndex ι E ell}
    (hx : x ∈ edgeSupport inst ell k) : x.1.1 ∈ legitTuples inst k := by
  classical
  have h := edgeSupport_subset inst ell k hx
  rw [edgeIndexSet, Finset.mem_product, Finset.mem_sigma] at h
  exact h.1.1

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- On the support, `L` lies inside `X_U`: it is drawn from `Zoom[L', X_U]`. -/
theorem varSpace_of_mem_edgeSupport {x : EdgeIndex ι E ell}
    (hx : x ∈ edgeSupport inst ell k) :
    (x.2.2 : Submodule F2 (Space ι)) ≤ inst.varSpace x.1.1 := by
  classical
  rw [edgeSupport, Finset.mem_filter] at hx
  exact (mem_zoom.1 hx.2.2).2

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- On the support, `L'` lies inside `X_V`: it is drawn from `Gr(X_V, ℓ-1)`. -/
theorem coordSpace_of_mem_edgeSupport {x : EdgeIndex ι E ell}
    (hx : x ∈ edgeSupport inst ell k) :
    (x.2.1 : Submodule F2 (Space ι)) ≤ coordSpace (restrVars inst x.1.1 x.1.2) := by
  classical
  rw [edgeSupport, Finset.mem_filter] at hx
  exact (mem_zoom.1 hx.2.1).2

open Boolean
open Classical in
/-- **The left endpoint of a good edge, as a vertex of the paper's `A`.**  Every field is
supplied by membership in `goodEdges`; the last one, `L ∩ H_U = {0}`, is exactly what
`goodEdges` adds to `edgeSupport`. -/
def aVertexOf {x : EdgeIndex ι E ell} (hx : x ∈ goodEdges inst ell k) : AVertex inst k ell where
  U := x.1.1
  card_U := card_of_mem_legitTuples (mem_legitTuples_of_mem_edgeSupport (mem_goodEdges.1 hx).1)
  legit := legit_of_mem_legitTuples (mem_legitTuples_of_mem_edgeSupport (mem_goodEdges.1 hx).1)
  legitB := legitB_of_mem_legitTuples (mem_legitTuples_of_mem_edgeSupport (mem_goodEdges.1 hx).1)
  L := (x.2.2 : Submodule F2 (Space ι))
  finrank_L := x.2.2.2
  L_le := varSpace_of_mem_edgeSupport (mem_goodEdges.1 hx).1
  L_inf := (mem_goodEdges.1 hx).2

open Boolean
open Classical in
/-- The right endpoint of a good edge, as a vertex of `B`. -/
def bVertexOf {x : EdgeIndex ι E ell} (hx : x ∈ goodEdges inst ell k) : BVertex ι ell where
  V := restrVars inst x.1.1 x.1.2
  L := (x.2.1 : Submodule F2 (Space ι))
  finrank_L := x.2.1.2
  L_le := coordSpace_of_mem_edgeSupport (mem_goodEdges.1 hx).1

open Classical in
/-- The folded edge determined by a good flat edge: its witness is the left endpoint itself. -/
def foldedEdgeOf (hthin : inst.PairwiseThin) {x : EdgeIndex ι E ell}
    (hx : x ∈ goodEdges inst ell k) : FoldedEdge hthin k ell where
  left := FoldedVertex.mk (aVertexOf hx)
  right := bVertexOf hx
  witness := aVertexOf hx
  witness_mem := rfl
  nested := le_of_mem_edgeSupport (inst := inst) (k := k) (mem_goodEdges.1 hx).1

/-! ## The renormalizing constant -/

open Boolean
open Classical in
/-- The mass the folded graph keeps. -/
def goodMass (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) : ℝ :=
  ∑ x ∈ goodEdges inst ell k, edgeWeight inst β ell k x

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- The kept and discarded masses partition the support. -/
theorem goodMass_add_badMass {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) :
    goodMass inst β ell k + ∑ x ∈ badEdges inst ell k, edgeWeight inst β ell k x = 1 := by
  classical
  rw [goodMass, goodEdges, badEdges]
  rw [Finset.sum_filter_add_sum_filter_not (edgeSupport inst ell k)
    (fun x => (x.2.2 : Submodule F2 (Space ι)) ⊓ inst.eqSpace x.1.1 = ⊥)]
  exact sum_edgeWeight_support h0 h1 hne hell

open Classical in
/-- **The kept mass is positive** as soon as `ℓ + 2 < k`, by `badEdgeWeight_small`. -/
theorem goodMass_pos {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) :
    0 < goodMass inst β ell k := by
  classical
  have hbad := badEdgeWeight_small inst β h0 h1 ell k hell
  have hsum := goodMass_add_badMass (inst := inst) (β := β) (ell := ell) (k := k) h0 h1 hne hell
  have hlt : (2 : ℝ) ^ (ell + 2) / 2 ^ k < 1 := by
    rw [div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) hlk
  linarith

/-! ## The game -/

open Classical in
/-- The index type of `G_folded`'s edges: the good flat edges. -/
abbrev GoodEdge (inst : ThreeLin ι E) (ell k : ℕ) : Type _ :=
  {x : EdgeIndex ι E ell // x ∈ goodEdges inst ell k}

/-! ## Dropping the indices that are not restrictions

`restrictionFinset` ranges over all of `Option ι` at each coordinate, so an index may name a
variable outside its equation.  Such an index is not a restriction in the paper's sense.  It
carries no mass (`edgeWeight_eq_zero_of_not_valid`), so leaving it in would not change any value,
but it would have to be satisfied by the completeness assignment, and nothing makes it so.  A
vertex-deletion clause like `AlmostPerfect` cannot remove it either, since an invalid index can
share both endpoints with valid ones.

So the game is built on the valid indices only.  `goodEdges`, `goodMass` and `badEdges` are
unchanged: the restriction is made in the game's edge set, where it costs no mass.
-/

open Boolean
open Classical in
/-- The good edges whose index is a restriction in the paper's sense (`ValidRestriction`). -/
def validGoodEdges (inst : ThreeLin ι E) (ell k : ℕ) : Finset (GoodEdge inst ell k) :=
  Finset.univ.filter fun x => inst.ValidRestriction x.1.1.1 (toRestriction x.1.1.1 x.1.1.2)

open Boolean
omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
@[simp] theorem mem_validGoodEdges {x : GoodEdge inst ell k} :
    x ∈ validGoodEdges inst ell k
      ↔ inst.ValidRestriction x.1.1.1 (toRestriction x.1.1.1 x.1.1.2) := by
  rw [validGoodEdges, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [Fintype (Space ι)] [Module.Finite F2 (Space ι)] in
open Classical in
/-- **Dropping the invalid indices costs no mass**: the valid good edges carry all of
`goodMass`. -/
theorem sum_edgeWeight_validGoodEdges (inst : ThreeLin ι E) (β : ℝ) (ell k : ℕ) :
    ∑ x ∈ validGoodEdges inst ell k, edgeWeight inst β ell k x.1 = goodMass inst β ell k := by
  classical
  have hall : ∑ x ∈ (Finset.univ : Finset (GoodEdge inst ell k)), edgeWeight inst β ell k x.1
      = goodMass inst β ell k := by
    rw [goodMass, ← Finset.attach_eq_univ,
      Finset.sum_attach (goodEdges inst ell k) (edgeWeight inst β ell k)]
  have hzero : ∑ x ∈ (Finset.univ : Finset (GoodEdge inst ell k)).filter
      (fun x => ¬ inst.ValidRestriction x.1.1.1 (toRestriction x.1.1.1 x.1.1.2)),
      edgeWeight inst β ell k x.1 = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have hinv := (Finset.mem_filter.1 hx).2
      rw [ValidRestriction] at hinv
      push Not at hinv
      obtain ⟨e, he, i, hei, hnot⟩ := hinv
      rw [toRestriction_mem he] at hei
      have hzeroP : restrictionWeight inst β x.1.1.1 x.1.1.2 = 0 :=
        Finset.prod_eq_zero (Finset.mem_attach _ ⟨e, he⟩) (by rw [hei, stepWeight_some, ite_eq_right hnot])
      rw [edgeWeight, hzeroP]
      ring
  rw [← hall, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (GoodEdge inst ell k))
    (fun x => inst.ValidRestriction x.1.1.1 (toRestriction x.1.1.1 x.1.1.2))
    (fun x => edgeWeight inst β ell k x.1), hzero, add_zero]
  rfl

/-! ## The game -/

open Classical in
/-- **`G_folded`** as a weighted constraint graph.  The left side is the quotient `Ã`, the label
of a class is a linear function on its representative `R`, and the constraint is the paper's
aggregate constraint `FoldedEdge.Accepts`.

The weight is the flat edge weight of `G_unfolded` **renormalized** by the kept mass; that is the
formal counterpart of the paper's implicit conditioning on `L ∩ H_U = {0}`.  `ℓ + 2 < k` is what
makes the normalizer positive. -/
def foldedGame (hthin : inst.PairwiseThin) (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hne : (legitTuples inst k).Nonempty) (hell : ell ≤ k) (hlk : ell + 2 < k) :
    WeightedGame (FoldedVertex hthin k ell) (BVertex ι ell) (GoodEdge inst ell k)
      (fun c => LocalFun c.repSpace) (fun b => LocalFun b.L) where
  edges := validGoodEdges inst ell k
  weight x := edgeWeight inst β ell k x.1 / goodMass inst β ell k
  left x := FoldedVertex.mk (aVertexOf x.2)
  right x := bVertexOf x.2
  accepts x σ σ' := (foldedEdgeOf hthin x.2).Accepts σ σ'
  weight_nonneg x _ := by
    exact div_nonneg (edgeWeight_nonneg h0 h1 k _) (goodMass_pos h0 h1 hne hell hlk).le
  weight_total := by
    classical
    have hpos := goodMass_pos (inst := inst) (β := β) (ell := ell) (k := k) h0 h1 hne hell hlk
    rw [← Finset.sum_div, sum_edgeWeight_validGoodEdges]
    exact div_self (ne_of_gt hpos)

/-! ## Basic properties of `G_folded` -/

variable {hthin : inst.PairwiseThin} {β : ℝ} {h0 : 0 ≤ β} {h1 : β ≤ 1}
  {hne : (legitTuples inst k).Nonempty} {hell : ell ≤ k} {hlk : ell + 2 < k}

@[simp] theorem foldedGame_edges :
    (foldedGame hthin β h0 h1 hne hell hlk).edges = validGoodEdges inst ell k := rfl

@[simp] theorem foldedGame_weight (x : GoodEdge inst ell k) :
    (foldedGame hthin β h0 h1 hne hell hlk).weight x
      = edgeWeight inst β ell k x.1 / goodMass inst β ell k := rfl

/-- **No folded constraint is unsatisfiable.**  This is `FoldedEdge.exists_accepts` — the paper's
own remark that the aggregate constraint "might seem" over-constrained but is not — read on the
packaged game.  `GeneralPosition` is not a hypothesis: `ThreeLin.generalPosition` proves
it for every class. -/
theorem foldedGame_exists_accepts (x : GoodEdge inst ell k)
    (σ' : LocalFun ((foldedGame hthin β h0 h1 hne hell hlk).right x).L) :
    ∃ σ, (foldedGame hthin β h0 h1 hne hell hlk).accepts x σ σ' :=
  (foldedEdgeOf hthin x.2).exists_accepts σ'

/-- **The constraints of `G_folded` are `2`-to-`1`.**  The paper's "it is clear that the
constraints are at most `2:1`": every `B`-label is accepted against exactly two labels of the
class.  This is `FoldedEdge.card_accepts`, which rests on `ThreeLin.generalPosition` — no
hypothesis is carried by `foldedGame` for it. -/
theorem foldedGame_isDTo1 (hell1 : 1 ≤ ell) :
    (foldedGame hthin β h0 h1 hne hell hlk).IsDTo1 2 := by
  classical
  intro x _
  refine ⟨(foldedEdgeOf hthin x.2).projection, ?_,
    (foldedEdgeOf hthin x.2).card_projection hell1⟩
  intro σ σ'
  change (foldedEdgeOf hthin x.2).Accepts σ σ' ↔
    (foldedEdgeOf hthin x.2).projection σ = σ'
  simpa [FoldedEdge.projection] using (foldedEdgeOf hthin x.2).accepts_iff σ σ'

end ThreeLin

end UniqueGames.DKKMS
