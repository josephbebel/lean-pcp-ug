import PCP.Dinur.Spectral.ExpanderFamily

/-!
# Cayley graphs and the edge-expander interface (Dinur Lemma 2.1)

The structure `EdgeExpanderSupply` (in `PCP.Dinur.Spectral.ExpanderFamily`) packages
Dinur's Lemma 2.1: a polynomial-time constructible family `{Xₙ}` of `d₀`-regular graphs
on `Fin n` with edge expansion uniformly `≥ h₀ > 0`. The expander family used in the
formalization of Dinur's proof comes from the Reingold–Vadhan–Wigderson (RVW) affine-plane /
zig-zag construction in `Expanders.ZigZag.Dinur.Supply` and `Expanders.ZigZag.Dinur.Spectral`.

This file develops the *Cayley (circulant) graph* of a finite abelian group with a fixed
finite generator set and proves its combinatorial facts: the edge multiset, the underlying
adjacency, regularity and degree, the edge count, the upper Cheeger-type bound, and the
absence of self-loops. It also gives the structure `CayleyExpanderFamily`, a constant-degree
graph family with a uniform edge-expansion lower bound `expansion_ge`, and its conversion
to `EdgeExpanderSupply`.

Bounded-degree Cayley graphs of abelian groups do not form an expander family (with `k`
generators the diameter is at least of order `n^{1/k}`, while expanders have logarithmic
diameter), so `CayleyExpanderFamily` cannot be inhabited by the abelian Cayley graphs
defined here; its `graph` field is an arbitrary regular graph on `Fin n`.

## What mathlib provides

Mathlib has `Mathlib.Combinatorics.SimpleGraph.Cayley` (`mulCayley s`, the Cayley graph of
a multiplicative structure with connection set `s`) and the lattice/monotonicity API around
it, but no edge-expansion, isoperimetric, or expander-spectral-gap material.

## The construction

For a finite additive abelian group `V` and a `Finset V` of generators `gens`,
the **Cayley graph** `cayleyGraph V S gens` has, for every vertex `i : V` and
every generator `g ∈ gens`, one labelled edge `i → i + g`. Its `adjCount` degree
is `2·|gens|` (`cayleyGraph_isRegular`): the row sum counts each generator once on
each of the two orientations of every underlying edge.

We work over a general finite abelian group `V` (for example `V = ZMod n` for `n > 0`);
the group structure makes regularity a one-line translation-invariance argument.
-/

namespace PCP.Dinur
section
namespace ConstraintGraph

open scoped BigOperators
open Finset

variable {V S : Type*}

/-! ## The Cayley/circulant edge multiset and graph

We work over an arbitrary finite additive group `V` (for example `V = ZMod n` for
`n > 0`, the integers mod `n`). For a `Finset V` of generators `gens`, the **Cayley
constraint graph** has, for each vertex `i` and each generator `g ∈ gens`, one labelled
edge `i → i + g`. Regularity is a one-line translation-invariance argument. -/

/-- A single labelled Cayley edge `i → i + g` (trivial constraint). -/
def cayleyEdge [Add V] (g i : V) : ConstraintEdge V S :=
  ⟨i, i + g, ∅⟩

/-- The multiset of Cayley edges for a fixed set of generators `gens`: one
edge `i → i + g` for every vertex `i` and every generator `g ∈ gens`. -/
def cayleyEdges (V S : Type*) [Add V] [Fintype V] (gens : Finset V) :
    Multiset (ConstraintEdge V S) :=
  (Finset.univ : Finset V).val.bind
    (fun i => gens.val.map (fun g => cayleyEdge (S := S) g i))

/-- The **Cayley constraint graph** of the finite additive group `V` with
generator set `gens`. -/
def cayleyGraph (V S : Type*) [Add V] [Fintype V] (gens : Finset V) :
    ConstraintGraph V S :=
  ⟨cayleyEdges V S gens⟩

/-! ## The underlying endpoint multiset -/

/-- The underlying endpoint-pair multiset of the Cayley graph: for each vertex
`i` and generator `g`, the ordered pair `(i, i + g)`. -/
theorem underlyingMultiset_cayleyGraph [Add V] [Fintype V] (gens : Finset V) :
    underlyingMultiset (cayleyGraph V S gens) =
      (Finset.univ : Finset V).val.bind
        (fun i => gens.val.map (fun g => (i, i + g))) := by
  unfold underlyingMultiset cayleyGraph cayleyEdges
  rw [Multiset.map_bind]
  apply Multiset.bind_congr
  intro i _
  rw [Multiset.map_map]
  rfl

/-- The count of an endpoint pair `(a, b)` in the Cayley underlying multiset is
`1` if the difference `b - a` is a generator, else `0`: the unique edge realising
`(a, b)` is the one at vertex `a` with generator `b - a`. -/
theorem count_underlyingMultiset_cayleyGraph
    [AddCommGroup V] [Fintype V] [DecidableEq V] (gens : Finset V) (a b : V) :
    Multiset.count (a, b) (underlyingMultiset (cayleyGraph V S gens)) =
      if b - a ∈ gens then 1 else 0 := by
  rw [underlyingMultiset_cayleyGraph, Multiset.count_bind]
  rw [Multiset.map_congr rfl
    (g := fun i => if i = a then (if b - a ∈ gens then 1 else 0) else 0) ?_]
  · -- the sum over `i` keeps only the `i = a` term
    rw [show ((Finset.univ : Finset V).val.map
          (fun i => if i = a then (if b - a ∈ gens then 1 else 0) else 0)).sum
            = ∑ i : V, (if i = a then (if b - a ∈ gens then 1 else 0) else 0) from rfl]
    rw [Finset.sum_ite_eq' Finset.univ a (fun _ => if b - a ∈ gens then 1 else 0)]
    simp
  · intro i _
    -- count of `(a, b)` among the edges `(i, i + g)` for `g ∈ gens`
    rw [Multiset.count_map]
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte]
      -- `(i, b) = (i, i + g)` iff `g = b - i`; rewrite the filter to `· = b - i`
      have hfilt : (Multiset.filter (fun g => (i, b) = (i, i + g)) gens.val)
            = Multiset.filter (fun g => g = b - i) gens.val := by
        apply Multiset.filter_congr
        intro g _
        rw [Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; rw [h, add_sub_cancel_left]
        · rintro rfl; exact ⟨rfl, (add_sub_cancel i b).symm⟩
      rw [hfilt]
      -- the multiset filter equals the Finset filter; its card is `0`/`1` by membership
      rw [← Finset.filter_val (fun g => g = b - i) gens, Finset.filter_eq' gens (b - i)]
      by_cases hg : b - i ∈ gens
      · rw [ite_eq_left hg, ite_eq_left hg]; rfl
      · rw [ite_eq_right hg, ite_eq_right hg]; rfl
    · simp only [ite_eq_right hia]
      -- no edge `(i, i + g)` can equal `(a, b)` when `i ≠ a`
      rw [show (Multiset.filter (fun g => (a, b) = (i, i + g)) gens.val) = 0 from by
        rw [Multiset.filter_eq_nil]
        intro g _ h
        exact hia (congrArg Prod.fst h).symm]
      rfl

/-! ## Regularity / degree -/

/-- The number of vertices `j` whose shift `j - c` is a generator equals the
number of generators: the map `j ↦ j - c` is a bijection of the finite group, so
it carries the generator predicate to itself bijectively. -/
theorem sum_sub_mem_gens_eq_card [AddCommGroup V] [Fintype V] [DecidableEq V]
    (gens : Finset V) (c : V) :
    (∑ j : V, (if j - c ∈ gens then (1 : ℕ) else 0)) = gens.card := by
  rw [Finset.sum_boole, Nat.cast_id]
  -- the filter `{j | j - c ∈ gens}` has the same card as `gens` via `j ↦ j - c`
  rw [show (Finset.univ.filter (fun j => j - c ∈ gens)).card
        = (gens.map (Equiv.addRight c).toEmbedding).card from ?_]
  · rw [Finset.card_map]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.coe_addRight]
    constructor
    · intro hj; exact ⟨j - c, hj, by rw [sub_add_cancel]⟩
    · rintro ⟨g, hg, rfl⟩; rwa [add_sub_cancel_right]

/-- The dual count: the number of vertices `j` with `c - j` a generator also
equals the number of generators, via the bijection `j ↦ c - j`. -/
theorem sum_self_sub_mem_gens_eq_card [AddCommGroup V] [Fintype V] [DecidableEq V]
    (gens : Finset V) (c : V) :
    (∑ j : V, (if c - j ∈ gens then (1 : ℕ) else 0)) = gens.card := by
  rw [Finset.sum_boole, Nat.cast_id]
  rw [show (Finset.univ.filter (fun j => c - j ∈ gens)).card
        = (gens.map ⟨fun g => c - g, sub_right_injective⟩).card from ?_]
  · rw [Finset.card_map]
  · congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hj; exact ⟨c - j, hj, by rw [sub_sub_cancel]⟩
    · rintro ⟨g, hg, rfl⟩; rwa [sub_sub_cancel]

/-- **Regularity of the Cayley graph.**  The `adjCount` degree of every vertex
is `2 · |gens|`: the row sum `∑_j adjCount i j = ∑_j (count(i,j) + count(j,i))`
splits into the out-degree `∑_j [j - i ∈ gens] = |gens|` and the in-degree
`∑_j [i - j ∈ gens] = |gens|`.  (The factor `2` is the `adjCount` convention that
sums both orientations of every underlying edge.) -/
theorem cayleyGraph_isRegular [AddCommGroup V] [Fintype V] [DecidableEq V]
    (gens : Finset V) :
    (cayleyGraph V S gens).IsRegularWithLoops (2 * gens.card) := by
  intro i
  have hsplit : ∀ j : V, (cayleyGraph V S gens).adjCount i j
      = (if j - i ∈ gens then (1 : ℕ) else 0) + (if i - j ∈ gens then 1 else 0) := by
    intro j
    unfold adjCount
    rw [count_underlyingMultiset_cayleyGraph, count_underlyingMultiset_cayleyGraph]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib,
    sum_sub_mem_gens_eq_card gens i, sum_self_sub_mem_gens_eq_card gens i]
  ring

/-- **The upper Cheeger-type bound for the Cayley graph.** Edge expansion
is at most the degree `2·|gens|`: every cut has at most `degree · |S|` crossing
edges (`edgeExpansion_le_degree` applied to `cayleyGraph_isRegular`). -/
theorem cayleyGraph_edgeExpansion_le [AddCommGroup V] [Fintype V] [DecidableEq V]
    (gens : Finset V) :
    (cayleyGraph V S gens).edgeExpansion ≤ (2 * gens.card : ℝ) := by
  have := edgeExpansion_le_degree (cayleyGraph_isRegular (S := S) gens)
  exact_mod_cast this

/-- **Edge count of the Cayley graph.**  The number of (labelled) edges is
`|V| · |gens|`: one edge per vertex per generator.  This makes the family
explicitly polynomial-size (Lemma 2.1's constructibility side). -/
theorem numEdges_cayleyGraph [Add V] [Fintype V] (gens : Finset V) :
    (cayleyGraph V S gens).numEdges = Fintype.card V * gens.card := by
  unfold numEdges cayleyGraph cayleyEdges
  rw [Multiset.card_bind]
  simp [Multiset.card_map, Finset.card_univ, mul_comm]

/-- **No self-loops when `0 ∉ gens`.** The diagonal adjacency count `adjCount i i`
of the Cayley graph is `0` exactly when `0` is not a generator: a self-loop at `i`
would be an edge `i → i + g` with `g = 0`. -/
theorem cayleyGraph_adjCount_self_eq_zero [AddCommGroup V] [Fintype V] [DecidableEq V]
    {gens : Finset V} (h0 : (0 : V) ∉ gens) (i : V) :
    (cayleyGraph V S gens).adjCount i i = 0 := by
  unfold adjCount
  rw [count_underlyingMultiset_cayleyGraph, sub_self, ite_eq_right h0]

/-! ## The edge-expansion lower bound (Dinur Lemma 2.1)

The substantive part of Dinur's Lemma 2.1 is the *lower* bound: a constant-degree
family with edge expansion bounded **below** by a uniform `h₀ > 0`. -/
/-- A family of `2k`-regular constraint graphs, one on `Fin n` for every `n`, with edge
expansion at least a uniform `h₀ > 0` for all `n ≥ 2` (`expansion_ge`). Despite the name, the
graphs need not be Cayley graphs: as noted in the module docstring, abelian Cayley graphs of
bounded degree do not satisfy `expansion_ge`, so an instance must use other graphs. -/
structure CayleyExpanderFamily (S : Type*) where
  /-- Half the (constant) degree: `|gens n| = k` for all `n`. -/
  k : ℕ
  /-- The uniform edge-expansion lower bound `h₀ > 0`. -/
  h₀ : ℝ
  /-- `k > 0` (the generator set is nonempty, so the degree `2k` is positive). -/
  k_pos : 0 < k
  /-- The expansion bound is positive. -/
  h₀_pos : 0 < h₀
  /-- The graph on `Fin n` vertices for each `n`. -/
  graph : ∀ n : ℕ, ConstraintGraph (Fin n) S
  /-- Each graph is `2k`-regular. -/
  regular : ∀ n : ℕ, (graph n).IsRegularWithLoops (2 * k)
  /-- The uniform edge-expansion lower bound (for `n ≥ 2`; for `n ≤ 1`,
  `edgeExpansion = 0`). -/
  expansion_ge : ∀ n : ℕ, 2 ≤ n → h₀ ≤ (graph n).edgeExpansion

/-- A `CayleyExpanderFamily` gives an `EdgeExpanderSupply` at degree `d₀ = 2k` and
bound `h₀`: regularity and the expansion bound transfer field by field. -/
def EdgeExpanderSupply.ofCayleyFamily {S : Type*} (F : CayleyExpanderFamily S) :
    EdgeExpanderSupply S where
  d := 2 * F.k
  h := F.h₀
  d_pos := by have := F.k_pos; omega
  h_pos := F.h₀_pos
  graph := F.graph
  regular := F.regular
  expansion_ge := F.expansion_ge

/-- Existence of an `EdgeExpanderSupply` follows from existence of a
`CayleyExpanderFamily`. -/
theorem nonempty_edgeExpanderSupply_of_cayleyFamily {S : Type*}
    (h : Nonempty (CayleyExpanderFamily S)) : Nonempty (EdgeExpanderSupply S) :=
  h.elim fun F => ⟨EdgeExpanderSupply.ofCayleyFamily F⟩

end ConstraintGraph
end
end PCP.Dinur
