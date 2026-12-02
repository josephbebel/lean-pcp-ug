import PCP.SlidingScale.Conjectures
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The label-extended graph and Densest `k`-Subgraph (§6.6 of the column)

§6.6 (*Approximation Algorithms*) of Moshkovitz's column *Sliding Scale Conjectures in PCP*:

> If one wishes to disprove the Sliding Scale Conjecture, perhaps a good starting point would
> be to disprove the more ambitious Projection Games Conjecture, or — yet easier — approximate
> Densest k-Subgraph to within `n^{o(1)}`.  In Densest k-Subgraph the input is an undirected
> graph of size `n` and the goal is to find a dense sub-graph of size `k`.  The connection
> between Densest k-Subgraph and Label Cover is as follows: Consider the label extended graph
> of a Label Cover instance, that is, the graph where each vertex `x ∈ X` is replaced with
> vertices `(x, a)` for `a ∈ Σ_X` corresponding to the different assignments to `x`, and each
> vertex `y ∈ Y` is replaced with vertices `(y, b)` for `b ∈ Σ_Y` corresponding to different
> assignments to `y`.  Connect `(x,a)` and `(y,b)` if `e = (x,y) ∈ E` and `f_e(a) = b`.  Set
> `k = |X ∪ Y|`.  Label Cover focuses on the density of sets that take at most one vertex
> `(v, ·)` for every `v ∈ X ∪ Y`.

## What is here

* `FiniteMultigraph`, a finite undirected multigraph: an edge index type `ι` together with the
  finite set `edges : Finset ι` of indices present and the two endpoints `ends` of each index.
  Mathlib's `SimpleGraph` does not suffice because the label-extended graph of a Label-Cover
  multigraph has parallel edges: two distinct Label-Cover edges `e ≠ e'` between the same
  `x, y` with `f_e(a) = f_{e'}(a) = b` contribute two `(x,a)`–`(y,b)` edges, and both must be
  counted for the density correspondence of §6.6 to be an equality.  Orientation is
  irrelevant: the induced-subgraph predicate `(ends i).1 ∈ S ∧ (ends i).2 ∈ S` is symmetric in
  the two ends.
* `BundledProjectionGame.labelExtended`, the label-extended graph, with its vertex count
  (`card_labelExtendedVertex`) and edge count (`card_labelExtended_edges`).
* The correspondence, in both directions:
  - `selectedSet L`, the "one vertex per original vertex" set of a labeling, with
    `card_selectedSet : (selectedSet L).card = nX + nY = k`;
  - `inducedEdgeCount_selectedSet`, the exact count: the label-extended edges induced by
    `selectedSet L` are in bijection with the Label-Cover edges satisfied by `L`; hence
    `inducedEdgeCount_selectedSet_eq_satFrac_mul`;
  - conversely `PicksAtMostOne`, the §6.6 restriction, `labelingOfSet` reading a labeling off
    such a set, and `inducedEdgeCount_le_of_picksAtMostOne`.
* The two gap-transfer statements `densestKSubgraphYes_of_yes` and
  `inducedEdgeCount_le_of_no`.
* §6.6's strategy, stated for `PCP.SlidingScale.LabelCoverReduction` and
  `PCP.SlidingScale.ProjectionGamesConjecture`: an `α`-approximation of label-extended Densest
  `k`-Subgraph gives a statistic (`approxDensity`) that separates the YES from the NO instances
  of any source problem reducing to Label-Cover, whenever `α · ε < 1`
  (`approxDensity_separates_of_labelCoverReduction`,
  `approxDensity_separates_of_projectionGamesConjecture`).  The final sections explain what of
  §6.6 is not expressible here; see `hasLabelExtendedApproximation_one` and
  `not_hasPolynomialGapFamily`.
-/

namespace PCP.SlidingScale

noncomputable section

open Finset PCP

/-! ## Finite multigraphs and Densest `k`-Subgraph -/

/--
A finite undirected multigraph on the vertex type `V`, presented by an *edge index* type `ι`:
`edges` is the finite set of indices that are present, and `ends i` names the two endpoints of
the edge with index `i`.

Parallel edges are faithfully represented (two indices may have the same pair of ends), which
is what the label-extended graph of a Label-Cover *multigraph* needs.  The graph is undirected:
`ends` returns an ordered pair only for convenience, and every notion below is invariant under
swapping the two components.
-/
structure FiniteMultigraph (V ι : Type*) where
  /-- The edge indices that are actually present. -/
  edges : Finset ι
  /-- The two endpoints of each edge index. -/
  ends : ι → V × V

namespace FiniteMultigraph

variable {V ι : Type*} [DecidableEq V] (g : FiniteMultigraph V ι)

/-- The edges of `g` with **both** endpoints inside `S`. -/
def inducedEdges (S : Finset V) : Finset ι :=
  g.edges.filter fun i => (g.ends i).1 ∈ S ∧ (g.ends i).2 ∈ S

/-- The number of edges of `g` induced by the vertex set `S`, counted with multiplicity. -/
def inducedEdgeCount (S : Finset V) : ℕ := (g.inducedEdges S).card

/-- The density of the subgraph induced by `S`: induced edges per pair of vertices of `S`.
For a multigraph this can exceed `1`. -/
def density (S : Finset V) : ℝ := (g.inducedEdgeCount S : ℝ) / (S.card.choose 2 : ℝ)

theorem inducedEdges_mono {S T : Finset V} (h : S ⊆ T) :
    g.inducedEdges S ⊆ g.inducedEdges T := by
  intro i hi
  simp only [inducedEdges, mem_filter] at hi ⊢
  exact ⟨hi.1, h hi.2.1, h hi.2.2⟩

theorem inducedEdgeCount_mono {S T : Finset V} (h : S ⊆ T) :
    g.inducedEdgeCount S ≤ g.inducedEdgeCount T :=
  card_le_card (g.inducedEdges_mono h)

theorem inducedEdgeCount_le_card_edges (S : Finset V) :
    g.inducedEdgeCount S ≤ g.edges.card :=
  card_le_card (filter_subset _ _)

/-- The YES side of Densest `k`-Subgraph: some `k`-set induces at least `m` edges. -/
def DensestKSubgraphYes (k : ℕ) (m : ℝ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ m ≤ (g.inducedEdgeCount S : ℝ)

/-- The NO side of Densest `k`-Subgraph: no `k`-set induces more than `m` edges. -/
def DensestKSubgraphNo (k : ℕ) (m : ℝ) : Prop :=
  ∀ S : Finset V, S.card = k → (g.inducedEdgeCount S : ℝ) ≤ m

end FiniteMultigraph

namespace BundledProjectionGame

variable (G : BundledProjectionGame)

/-! ## The label-extended graph -/

/-- The vertices of the label-extended graph: `(x, a)` for `x ∈ X`, `a ∈ Σ_X`, and `(y, b)` for
`y ∈ Y`, `b ∈ Σ_Y`. -/
abbrev LabelExtendedVertex : Type :=
  (Fin G.nX × Fin G.sX) ⊕ (Fin G.nY × Fin G.sY)

/-- The edge indices of the label-extended graph: a Label-Cover edge `e` together with a left
label `a` and a right label `b`.  Only the triples with `f_e(a) = b` are present. -/
abbrev LabelExtendedIndex : Type := Fin G.nE × Fin G.sX × Fin G.sY

/--
**The label-extended graph.**  `(x, a)` and `(y, b)` are joined once for every edge `e` of the
Label-Cover instance with `left e = x`, `right e = y` and `f_e(a) = b` — in the partial-
projection presentation, `G.game.project e a = some b`, which in particular forces `a` to be
admissible at `x`.
-/
def labelExtended : FiniteMultigraph G.LabelExtendedVertex G.LabelExtendedIndex where
  edges := (Finset.univ : Finset G.LabelExtendedIndex).filter
    fun p => G.game.project p.1 p.2.1 = some p.2.2
  ends := fun p => (Sum.inl (G.game.left p.1, p.2.1), Sum.inr (G.game.right p.1, p.2.2))

@[simp] theorem mem_labelExtended_edges (p : G.LabelExtendedIndex) :
    p ∈ (G.labelExtended).edges ↔ G.game.project p.1 p.2.1 = some p.2.2 := by
  simp [labelExtended]

@[simp] theorem labelExtended_ends (p : G.LabelExtendedIndex) :
    (G.labelExtended).ends p =
      (Sum.inl (G.game.left p.1, p.2.1), Sum.inr (G.game.right p.1, p.2.2)) := rfl

/-- The label-extended graph has `nX * sX + nY * sY` vertices. -/
@[simp] theorem card_labelExtendedVertex :
    Fintype.card G.LabelExtendedVertex = G.nX * G.sX + G.nY * G.sY := by
  simp

/-- The label-extended graph has one edge per pair `(e, a)` with `f_e(a)` defined: the right
label `b` is determined by `e` and `a`. -/
theorem card_labelExtended_edges :
    (G.labelExtended).edges.card =
      ((Finset.univ : Finset (Fin G.nE × Fin G.sX)).filter
        fun q => (G.game.project q.1 q.2).isSome).card := by
  refine card_bij (fun p _ => (p.1, p.2.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_labelExtended_edges] at hp
    simp [hp]
  · intro p hp q hq hpq
    simp only [mem_labelExtended_edges] at hp hq
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hpq
    have : some p.2.2 = some q.2.2 := by rw [← hp, ← hq, h1, h2]
    exact Prod.ext h1 (Prod.ext h2 (Option.some.inj this))
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq
    refine ⟨(q.1, q.2, (G.game.project q.1 q.2).get hq), ?_, rfl⟩
    rw [mem_labelExtended_edges]
    exact (Option.some_get hq).symm

/-! ## The set of a labeling, and the exact density correspondence -/

/-- The "one vertex per original vertex" set determined by a labeling: `(x, A x)` for every
`x ∈ X` and `(y, B y)` for every `y ∈ Y`.  These are exactly the sets §6.6 restricts to. -/
def selectedSet (L : G.Labeling) : Finset G.LabelExtendedVertex :=
  ((Finset.univ : Finset (Fin G.nX)).image fun x => Sum.inl (x, L.1 x)) ∪
    ((Finset.univ : Finset (Fin G.nY)).image fun y => Sum.inr (y, L.2 y))

@[simp] theorem mem_selectedSet_inl (L : G.Labeling) (x : Fin G.nX) (a : Fin G.sX) :
    (Sum.inl (x, a) : G.LabelExtendedVertex) ∈ G.selectedSet L ↔ a = L.1 x := by
  simp only [selectedSet, mem_union, mem_image, mem_univ, true_and, Sum.inl.injEq,
    reduceCtorEq, exists_false, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨x', hx', ha⟩
    exact ha ▸ hx' ▸ rfl
  · rintro rfl
    exact ⟨x, rfl, rfl⟩

@[simp] theorem mem_selectedSet_inr (L : G.Labeling) (y : Fin G.nY) (b : Fin G.sY) :
    (Sum.inr (y, b) : G.LabelExtendedVertex) ∈ G.selectedSet L ↔ b = L.2 y := by
  simp only [selectedSet, mem_union, mem_image, mem_univ, true_and, Sum.inr.injEq,
    reduceCtorEq, exists_false, false_or, Prod.mk.injEq]
  constructor
  · rintro ⟨y', hy', hb⟩
    exact hb ▸ hy' ▸ rfl
  · rintro rfl
    exact ⟨y, rfl, rfl⟩

/-- `selectedSet L` has exactly `k = |X ∪ Y|` vertices. -/
theorem card_selectedSet (L : G.Labeling) : (G.selectedSet L).card = G.nX + G.nY := by
  have hdisj : Disjoint ((Finset.univ : Finset (Fin G.nX)).image fun x => Sum.inl (x, L.1 x))
      ((Finset.univ : Finset (Fin G.nY)).image fun y => Sum.inr (y, L.2 y)) := by
    simp only [disjoint_left, mem_image, mem_univ, true_and]
    rintro v ⟨x, rfl⟩ ⟨y, hy⟩
    simp at hy
  have hinjX : Function.Injective
      (fun x : Fin G.nX => (Sum.inl (x, L.1 x) : G.LabelExtendedVertex)) := by
    intro x x' h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h
    exact h.1
  have hinjY : Function.Injective
      (fun y : Fin G.nY => (Sum.inr (y, L.2 y) : G.LabelExtendedVertex)) := by
    intro y y' h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    exact h.1
  rw [selectedSet, card_union_of_disjoint hdisj, card_image_of_injective _ hinjX,
    card_image_of_injective _ hinjY]
  simp

/-- Membership in the induced edge set of `selectedSet L`: the triple `(e, a, b)` must be a
label-extended edge and must use exactly the labels `L` assigns. -/
theorem mem_inducedEdges_selectedSet (L : G.Labeling) (p : G.LabelExtendedIndex) :
    p ∈ (G.labelExtended).inducedEdges (G.selectedSet L) ↔
      G.game.project p.1 p.2.1 = some p.2.2 ∧ p.2.1 = L.1 (G.game.left p.1) ∧
        p.2.2 = L.2 (G.game.right p.1) := by
  simp only [FiniteMultigraph.inducedEdges, mem_filter, mem_labelExtended_edges,
    labelExtended_ends, mem_selectedSet_inl, mem_selectedSet_inr]

/--
**The correspondence of §6.6.**  The label-extended edges induced by `selectedSet L` are in
bijection with the Label-Cover edges satisfied by `L`: the bijection sends the triple
`(e, a, b)` to `e`, with inverse `e ↦ (e, A(x_e), B(y_e))`.
-/
theorem inducedEdgeCount_selectedSet (L : G.Labeling) :
    (G.labelExtended).inducedEdgeCount (G.selectedSet L) =
      ((Finset.univ : Finset (Fin G.nE)).filter (G.game.SatisfiesEdge L)).card := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rw [mem_inducedEdges_selectedSet] at hp
    obtain ⟨hproj, ha, hb⟩ := hp
    simp only [mem_filter, mem_univ, true_and]
    show G.game.project p.1 (L.1 (G.game.left p.1)) = some (L.2 (G.game.right p.1))
    rw [← ha, ← hb, hproj]
  · intro p hp q hq hpq
    rw [mem_inducedEdges_selectedSet] at hp hq
    refine Prod.ext hpq (Prod.ext ?_ ?_)
    · rw [hp.2.1, hq.2.1, hpq]
    · rw [hp.2.2, hq.2.2, hpq]
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨(e, L.1 (G.game.left e), L.2 (G.game.right e)), ?_, rfl⟩
    rw [mem_inducedEdges_selectedSet]
    exact ⟨he, rfl, rfl⟩

/-- The same correspondence in the normalized form: the induced edge count of `selectedSet L`
is the satisfied fraction times the number of Label-Cover edges. -/
theorem inducedEdgeCount_selectedSet_eq_satFrac_mul (L : G.Labeling) :
    ((G.labelExtended).inducedEdgeCount (G.selectedSet L) : ℝ) = G.satFrac L * (G.nE : ℝ) := by
  have hne : (G.nE : ℝ) ≠ 0 := by
    have := G.nE_pos
    positivity
  rw [inducedEdgeCount_selectedSet]
  unfold satFrac ProjectionLabelCoverMultigraph.satFrac
  rw [Fintype.card_fin]
  field_simp

/-! ## From a "one vertex per original vertex" set back to a labeling -/

/-- The §6.6 restriction: `S` takes at most one vertex `(v, ·)` for every `v ∈ X ∪ Y`. -/
def PicksAtMostOne (S : Finset G.LabelExtendedVertex) : Prop :=
  (∀ (x : Fin G.nX) (a a' : Fin G.sX),
      (Sum.inl (x, a) : G.LabelExtendedVertex) ∈ S →
      (Sum.inl (x, a') : G.LabelExtendedVertex) ∈ S → a = a') ∧
    (∀ (y : Fin G.nY) (b b' : Fin G.sY),
      (Sum.inr (y, b) : G.LabelExtendedVertex) ∈ S →
      (Sum.inr (y, b') : G.LabelExtendedVertex) ∈ S → b = b')

theorem picksAtMostOne_selectedSet (L : G.Labeling) : G.PicksAtMostOne (G.selectedSet L) := by
  constructor
  · intro x a a' ha ha'
    rw [mem_selectedSet_inl] at ha ha'
    rw [ha, ha']
  · intro y b b' hb hb'
    rw [mem_selectedSet_inr] at hb hb'
    rw [hb, hb']

/--
The labeling read off a vertex set: at `x` take the unique `a` with `(x, a) ∈ S` if there is
one, and an arbitrary label otherwise.  The arbitrary choice is what forces the
hypotheses `0 < sX`, `0 < sY`: a set picking *at most* one vertex per original vertex is only a
*partial* labeling, and a total labeling need not exist over an empty alphabet.
-/
def labelingOfSet (hX : 0 < G.sX) (hY : 0 < G.sY) (S : Finset G.LabelExtendedVertex) :
    G.Labeling :=
  (fun x => if h : ((Finset.univ : Finset (Fin G.sX)).filter
        fun a => (Sum.inl (x, a) : G.LabelExtendedVertex) ∈ S).Nonempty then h.choose
      else ⟨0, hX⟩,
   fun y => if h : ((Finset.univ : Finset (Fin G.sY)).filter
        fun b => (Sum.inr (y, b) : G.LabelExtendedVertex) ∈ S).Nonempty then h.choose
      else ⟨0, hY⟩)

theorem labelingOfSet_fst (hX : 0 < G.sX) (hY : 0 < G.sY) {S : Finset G.LabelExtendedVertex}
    (hS : G.PicksAtMostOne S) {x : Fin G.nX} {a : Fin G.sX}
    (ha : (Sum.inl (x, a) : G.LabelExtendedVertex) ∈ S) :
    (G.labelingOfSet hX hY S).1 x = a := by
  have hne : ((Finset.univ : Finset (Fin G.sX)).filter
      fun a => (Sum.inl (x, a) : G.LabelExtendedVertex) ∈ S).Nonempty := ⟨a, by simp [ha]⟩
  have hchoose := hne.choose_spec
  rw [mem_filter] at hchoose
  show (dite _ _ _) = a
  rw [dite_eq_left hne]
  exact hS.1 x _ a hchoose.2 ha

theorem labelingOfSet_snd (hX : 0 < G.sX) (hY : 0 < G.sY) {S : Finset G.LabelExtendedVertex}
    (hS : G.PicksAtMostOne S) {y : Fin G.nY} {b : Fin G.sY}
    (hb : (Sum.inr (y, b) : G.LabelExtendedVertex) ∈ S) :
    (G.labelingOfSet hX hY S).2 y = b := by
  have hne : ((Finset.univ : Finset (Fin G.sY)).filter
      fun b => (Sum.inr (y, b) : G.LabelExtendedVertex) ∈ S).Nonempty := ⟨b, by simp [hb]⟩
  have hchoose := hne.choose_spec
  rw [mem_filter] at hchoose
  show (dite _ _ _) = b
  rw [dite_eq_left hne]
  exact hS.2 y _ b hchoose.2 hb

/-- A set picking at most one vertex per original vertex is contained in the set of the
labeling it determines. -/
theorem subset_selectedSet_labelingOfSet (hX : 0 < G.sX) (hY : 0 < G.sY)
    {S : Finset G.LabelExtendedVertex} (hS : G.PicksAtMostOne S) :
    S ⊆ G.selectedSet (G.labelingOfSet hX hY S) := by
  rintro (⟨x, a⟩ | ⟨y, b⟩) hv
  · rw [mem_selectedSet_inl, G.labelingOfSet_fst hX hY hS hv]
  · rw [mem_selectedSet_inr, G.labelingOfSet_snd hX hY hS hv]

/-- **The reverse direction of §6.6.**  A set taking at most one vertex `(v, ·)` per original
vertex induces at most as many label-extended edges as the labeling it determines satisfies
Label-Cover edges. -/
theorem inducedEdgeCount_le_of_picksAtMostOne (hX : 0 < G.sX) (hY : 0 < G.sY)
    {S : Finset G.LabelExtendedVertex} (hS : G.PicksAtMostOne S) :
    (G.labelExtended).inducedEdgeCount S ≤
      ((Finset.univ : Finset (Fin G.nE)).filter
        (G.game.SatisfiesEdge (G.labelingOfSet hX hY S))).card := by
  rw [← inducedEdgeCount_selectedSet]
  exact (G.labelExtended).inducedEdgeCount_mono (G.subset_selectedSet_labelingOfSet hX hY hS)

/-- The normalized form of the reverse direction. -/
theorem inducedEdgeCount_le_satFrac_mul (hX : 0 < G.sX) (hY : 0 < G.sY)
    {S : Finset G.LabelExtendedVertex} (hS : G.PicksAtMostOne S) :
    ((G.labelExtended).inducedEdgeCount S : ℝ) ≤
      G.satFrac (G.labelingOfSet hX hY S) * (G.nE : ℝ) := by
  rw [← G.inducedEdgeCount_selectedSet_eq_satFrac_mul]
  exact_mod_cast (G.labelExtended).inducedEdgeCount_mono
    (G.subset_selectedSet_labelingOfSet hX hY hS)

/-! ## Gap transfer -/

/-- **Completeness transfer.**  A labeling of value `t` gives a `k`-set, `k = |X ∪ Y|`,
inducing at least `t · |E|` label-extended edges. -/
theorem densestKSubgraphYes_of_yes {t : ℝ} (h : G.Yes t) :
    (G.labelExtended).DensestKSubgraphYes (G.nX + G.nY) (t * (G.nE : ℝ)) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨G.selectedSet L, G.card_selectedSet L, ?_⟩
  rw [G.inducedEdgeCount_selectedSet_eq_satFrac_mul]
  exact mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)

/-- **Soundness transfer**, restricted as §6.6 requires to sets taking at most one vertex
`(v, ·)` per original vertex. -/
theorem inducedEdgeCount_le_of_no (hX : 0 < G.sX) (hY : 0 < G.sY) {t : ℝ} (h : G.No t)
    {S : Finset G.LabelExtendedVertex} (hS : G.PicksAtMostOne S) :
    ((G.labelExtended).inducedEdgeCount S : ℝ) ≤ t * (G.nE : ℝ) :=
  le_trans (G.inducedEdgeCount_le_satFrac_mul hX hY hS)
    (mul_le_mul_of_nonneg_right (h _) (Nat.cast_nonneg _))

theorem size_pos : 0 < G.size := by
  have := G.nE_pos
  simp only [size]
  omega

end BundledProjectionGame

/-! ## §6.6's strategy: approximating Densest `k`-Subgraph

§6.6 suggests disproving the Projection Games Conjecture by approximating Densest
`k`-Subgraph to within `n^{o(1)}`.  Two remarks limit how much of that is expressible here.

* **The conjecture cannot be refuted from the mere existence of an approximation.**  As the
  module docstrings of `PCP.SlidingScale.Conjectures` and `PCP.SlidingScale.Basic` explain, this
  library has no computational model, so an "approximation algorithm" is just a choice function,
  and the exact optimum is always available by choosing an optimal labeling:
  `hasLabelExtendedApproximation_one` proves `HasLabelExtendedApproximation (fun _ => 1)`.  A
  theorem `… → ¬ ProjectionGamesConjecture P` would therefore either refute an open conjecture
  or be vacuous; it is not stated here.
* **No single instance is both complete and sound.**  `not_hasPolynomialGapFamily` records
  that no Label-Cover instance is simultaneously perfectly satisfiable and of value `< 1`, so
  "the gap" is a relation between two instances, and §6.6's strategy is a separation statement
  about them.

What is proved is the quantitative separation: an `alpha`-approximation of the label-extended
Densest `k`-Subgraph problem gives a statistic, the induced-edge count per Label-Cover edge
(`approxDensity`), which is at least `1/alpha` on perfectly satisfiable instances
(`one_div_le_approxDensity`) and at most `eps` on instances of value at most `eps`
(`approxDensity_le_of_no`).  Whenever `alpha * eps < 1` the two ranges are disjoint
(`approxDensity_lt_approxDensity_of_gap`), so the statistic separates the YES from the NO
instances of any source promise problem reducing to Label-Cover
(`approxDensity_separates_of_labelCoverReduction`,
`approxDensity_separates_of_projectionGamesConjecture`).  The further step, that such a
statistic cannot be computed in polynomial time unless P = NP, needs a computational model.

The condition `alpha * eps < 1` is a hypothesis of the separation theorems.
`gapCondition_of_subPolynomial` shows where it holds when `alpha = n^{o(1)}`: on large instances
whose error is below `size ^ (-δ)`.
-/

/-- `S` is an `alpha`-approximately densest set of the kind §6.6 restricts to: a `k`-set,
`k = |X ∪ Y|`, taking at most one vertex `(v, ·)` per original vertex, whose induced
label-extended edge count is within a factor `alpha` of the count achieved by every labeling. -/
def IsApproxDensest (alpha : ℝ) (G : BundledProjectionGame)
    (S : Finset G.LabelExtendedVertex) : Prop :=
  S.card = G.nX + G.nY ∧ G.PicksAtMostOne S ∧
    ∀ L : G.Labeling,
      G.satFrac L * (G.nE : ℝ) ≤ alpha * ((G.labelExtended).inducedEdgeCount S : ℝ)

/-- The statistic an approximation reports, normalized: induced label-extended edges per
Label-Cover edge.  On a set of the §6.6 restricted kind this is exactly the satisfied fraction
of the labeling the set determines. -/
def approxDensity (G : BundledProjectionGame) (S : Finset G.LabelExtendedVertex) : ℝ :=
  ((G.labelExtended).inducedEdgeCount S : ℝ) / (G.nE : ℝ)

/-- An `alpha`-approximation for the label-extended Densest `k`-Subgraph problem.

Instances with an empty alphabet are excluded: over an empty alphabet the label-extended graph
has fewer than `k` vertices, so no `k`-set exists at all and the notion would be empty for
degenerate reasons. -/
def HasLabelExtendedApproximation (alpha : ℕ → ℝ) : Prop :=
  ∀ G : BundledProjectionGame, 0 < G.sX → 0 < G.sY →
    ∃ S : Finset G.LabelExtendedVertex, IsApproxDensest (alpha G.size) G S

/-- `alpha` is a sub-polynomial approximation factor, i.e. `alpha(n) = n^{o(1)}`. -/
def SubPolynomialFactor (alpha : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → alpha n ≤ (n : ℝ) ^ δ

/-- The set of an optimal labeling is exactly densest among the sets §6.6 restricts to. -/
theorem exists_isApproxDensest_one (G : BundledProjectionGame) (hX : 0 < G.sX)
    (hY : 0 < G.sY) : ∃ S : Finset G.LabelExtendedVertex, IsApproxDensest 1 G S := by
  have : Nonempty (Fin G.sX) := Fin.pos_iff_nonempty.mp hX
  have : Nonempty (Fin G.sY) := Fin.pos_iff_nonempty.mp hY
  obtain ⟨L, hL⟩ := Finite.exists_max (fun L : G.Labeling => G.satFrac L)
  refine ⟨G.selectedSet L, G.card_selectedSet L, G.picksAtMostOne_selectedSet L, fun M => ?_⟩
  rw [one_mul, G.inducedEdgeCount_selectedSet_eq_satFrac_mul]
  exact mul_le_mul_of_nonneg_right (hL M) (Nat.cast_nonneg _)

/--
**The limit of §6.6 without a computational model.**  An exact "approximation" always exists,
so nothing about any conjecture follows from the existence of one: what follows, and what is
proved below, is the quantitative separation such an object provides.
-/
theorem hasLabelExtendedApproximation_one : HasLabelExtendedApproximation (fun _ => 1) :=
  fun G hX hY => exists_isApproxDensest_one G hX hY

/-! ### The two sides of the separation -/

/-- **YES side.**  On a perfectly satisfiable instance an `alpha`-approximate set has density
at least `1/alpha`. -/
theorem one_div_le_approxDensity {alpha : ℝ} (halpha : 0 < alpha) {G : BundledProjectionGame}
    {S : Finset G.LabelExtendedVertex} (h : IsApproxDensest alpha G S) (hperf : G.Perfect) :
    1 / alpha ≤ approxDensity G S := by
  obtain ⟨L, hL⟩ := G.yes_one_of_perfect hperf
  have hnE : (0 : ℝ) < (G.nE : ℝ) := by exact_mod_cast G.nE_pos
  have h1 : (G.nE : ℝ) ≤ alpha * ((G.labelExtended).inducedEdgeCount S : ℝ) :=
    le_trans (by nlinarith [mul_le_mul_of_nonneg_right hL hnE.le]) (h.2.2 L)
  rw [approxDensity, div_le_div_iff₀ halpha hnE, one_mul, mul_comm]
  exact h1

/-- **NO side.**  On an instance of value at most `eps` every set of the §6.6 restricted kind
has density at most `eps`; in particular an `alpha`-approximate one does. -/
theorem approxDensity_le_of_no {alpha eps : ℝ} {G : BundledProjectionGame}
    {S : Finset G.LabelExtendedVertex} (hX : 0 < G.sX) (hY : 0 < G.sY)
    (h : IsApproxDensest alpha G S) (hno : G.No eps) : approxDensity G S ≤ eps := by
  have hnE : (0 : ℝ) < (G.nE : ℝ) := by exact_mod_cast G.nE_pos
  rw [approxDensity, div_le_iff₀ hnE]
  exact G.inducedEdgeCount_le_of_no hX hY hno h.2.1

/--
**The separation of §6.6.**  If `alpha * eps < 1` then the approximate label-extended density
tells a perfectly satisfiable instance apart from an instance of value at most `eps`.
-/
theorem approxDensity_lt_approxDensity_of_gap {alpha1 alpha2 eps : ℝ} (halpha : 0 < alpha1)
    (hgap : alpha1 * eps < 1) {G₁ G₂ : BundledProjectionGame}
    {S₁ : Finset G₁.LabelExtendedVertex} {S₂ : Finset G₂.LabelExtendedVertex}
    (h₁ : IsApproxDensest alpha1 G₁ S₁) (hperf : G₁.Perfect)
    (hX : 0 < G₂.sX) (hY : 0 < G₂.sY) (h₂ : IsApproxDensest alpha2 G₂ S₂) (hno : G₂.No eps) :
    approxDensity G₂ S₂ < approxDensity G₁ S₁ := by
  have hlt : eps < 1 / alpha1 := by
    rw [lt_div_iff₀ halpha]
    linarith [mul_comm alpha1 eps]
  exact lt_of_le_of_lt (approxDensity_le_of_no hX hY h₂ hno)
    (lt_of_lt_of_le hlt (one_div_le_approxDensity halpha h₁ hperf))

/-- Where `alpha = n^{o(1)}` beats an inverse-polynomial error: once the instance is large
enough, `alpha (size) ≤ size ^ δ`, so any error below `size ^ (-δ)` satisfies the gap
condition of `approxDensity_lt_approxDensity_of_gap`. -/
theorem gapCondition_of_subPolynomial {alpha : ℕ → ℝ} (hsub : SubPolynomialFactor alpha)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ G : BundledProjectionGame, N ≤ G.size → ∀ eps : ℝ, 0 ≤ eps →
      eps < ((G.size : ℝ)) ^ (-δ) → alpha G.size * eps < 1 := by
  obtain ⟨N, hN⟩ := hsub δ hδ
  refine ⟨N, fun G hG eps heps hlt => ?_⟩
  have hsize : (0 : ℝ) < (G.size : ℝ) := by exact_mod_cast G.size_pos
  have hpow : (0 : ℝ) < ((G.size : ℝ)) ^ δ := Real.rpow_pos_of_pos hsize δ
  have hmul : ((G.size : ℝ)) ^ δ * (((G.size : ℝ)) ^ (-δ)) = 1 := by
    rw [← Real.rpow_add hsize]
    simp
  calc alpha G.size * eps ≤ ((G.size : ℝ)) ^ δ * eps :=
        mul_le_mul_of_nonneg_right (hN G.size hG) heps
    _ < ((G.size : ℝ)) ^ δ * (((G.size : ℝ)) ^ (-δ)) := by
        exact mul_lt_mul_of_pos_left hlt hpow
    _ = 1 := hmul

/-! ### The elementary trap: a gap is a relation between two instances -/

/-- "Arbitrarily large instances that are simultaneously perfectly satisfiable and of value at
most `size ^ (-c)`" — the naive reading of "a `1/poly` gap family". -/
def HasPolynomialGapFamily (c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ G : BundledProjectionGame,
    N ≤ G.size ∧ 0 < G.sX ∧ 0 < G.sY ∧ G.Perfect ∧ G.No ((G.size : ℝ) ^ (-c))

/-- The naive reading is empty: a perfectly satisfiable instance has value `1`, so it has no
soundness below `1`.  This is why §6.6's strategy is stated above as a separation between a
YES-derived and a NO-derived instance rather than as a property of one instance. -/
theorem not_hasPolynomialGapFamily {c : ℝ} (hc : 0 < c) : ¬ HasPolynomialGapFamily c := by
  intro hfam
  obtain ⟨G, hsize, _, _, hperf, hno⟩ := hfam 2
  obtain ⟨L, hL⟩ := G.yes_one_of_perfect hperf
  have hone : (1 : ℝ) < (G.size : ℝ) := by exact_mod_cast lt_of_lt_of_le one_lt_two hsize
  have hlt : ((G.size : ℝ)) ^ (-c) < 1 := by
    rw [show (1 : ℝ) = ((G.size : ℝ)) ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_left_iff hone |>.mpr (by linarith)
  linarith [hno L]

/-! ### Against Conjecture 2.2 -/

/--
**§6.6 against a Label-Cover reduction.**  Given a reduction from a source promise problem `P`
to Label-Cover with soundness `eps`, and an `alpha`-approximation for label-extended Densest
`k`-Subgraph, the approximate density separates any YES instance `x` of `P` from any NO
instance `y` of the same input size `n`, provided `alpha * eps n < 1` at the size of the
reduced `x`.

The hypothesis `hnd` says that the reduction produces nonempty alphabets.
-/
theorem approxDensity_separates_of_labelCoverReduction {P : SizedPromiseProblem}
    {eps alpha : ℕ → ℝ} (R : LabelCoverReduction P eps)
    (happ : HasLabelExtendedApproximation alpha)
    (hnd : ∀ (n : ℕ) (x : P.Inst n), 0 < (R.reduce x).sX ∧ 0 < (R.reduce x).sY)
    {n : ℕ} (x y : P.Inst n) (hx : P.Yes x) (hy : P.No y)
    (hpos : 0 < alpha ((R.reduce x).size))
    (hgap : alpha ((R.reduce x).size) * eps n < 1) :
    ∃ (Sx : Finset (R.reduce x).LabelExtendedVertex)
      (Sy : Finset (R.reduce y).LabelExtendedVertex),
      IsApproxDensest (alpha ((R.reduce x).size)) (R.reduce x) Sx ∧
        IsApproxDensest (alpha ((R.reduce y).size)) (R.reduce y) Sy ∧
        approxDensity (R.reduce y) Sy < approxDensity (R.reduce x) Sx := by
  obtain ⟨Sx, hSx⟩ := happ (R.reduce x) (hnd n x).1 (hnd n x).2
  obtain ⟨Sy, hSy⟩ := happ (R.reduce y) (hnd n y).1 (hnd n y).2
  exact ⟨Sx, Sy, hSx, hSy, approxDensity_lt_approxDensity_of_gap hpos hgap hSx
    (R.completeness n x hx) (hnd n y).1 (hnd n y).2 hSy (R.soundness n y hy)⟩

/--
**§6.6 against Conjecture 2.2.**  If the Projection Games Conjecture holds for `P` then, for
every admissible error, the reduction it provides has the property that, if its alphabets are
nonempty, an `alpha`-approximation for label-extended Densest `k`-Subgraph separates the YES
instances of `P` from its NO instances at every input size where the approximation factor
beats the error (`alpha * eps n < 1`).

That proviso is a hypothesis of the conclusion; `gapCondition_of_subPolynomial` supplies it for
large instances when `alpha = n^{o(1)}` and the error is below `size ^ (-δ)`.
-/
theorem approxDensity_separates_of_projectionGamesConjecture {P : SizedPromiseProblem}
    {alpha : ℕ → ℝ} (happ : HasLabelExtendedApproximation alpha)
    (hpgc : ProjectionGamesConjecture P) :
    ∃ eps0 : ℕ → ℝ, InversePolyInN eps0 ∧ (∀ n, eps0 n < 1) ∧
      ∀ eps : ℕ → ℝ, (∀ n, 0 < eps n) → (∀ n, eps n < 1) → (∀ n, eps0 n ≤ eps n) →
        ∃ R : LabelCoverReduction P eps, R.HasPolyAlphabet ∧ R.HasPolySize ∧
          ((∀ (n : ℕ) (x : P.Inst n), 0 < (R.reduce x).sX ∧ 0 < (R.reduce x).sY) →
            ∀ (n : ℕ) (x y : P.Inst n), P.Yes x → P.No y →
              0 < alpha ((R.reduce x).size) → alpha ((R.reduce x).size) * eps n < 1 →
              ∃ (Sx : Finset (R.reduce x).LabelExtendedVertex)
                (Sy : Finset (R.reduce y).LabelExtendedVertex),
                IsApproxDensest (alpha ((R.reduce x).size)) (R.reduce x) Sx ∧
                  IsApproxDensest (alpha ((R.reduce y).size)) (R.reduce y) Sy ∧
                  approxDensity (R.reduce y) Sy < approxDensity (R.reduce x) Sx) := by
  obtain ⟨eps0, heps0, hfloor, hR⟩ := hpgc
  refine ⟨eps0, heps0, hfloor, fun eps hpos hlt hge => ?_⟩
  obtain ⟨R, hAlph, hSize⟩ := hR eps hpos hlt hge
  exact ⟨R, hAlph, hSize, fun hnd n x y hx hy hposa hgap =>
    approxDensity_separates_of_labelCoverReduction R happ hnd x y hx hy hposa hgap⟩

end

end PCP.SlidingScale
