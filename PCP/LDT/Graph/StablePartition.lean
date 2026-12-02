import PCP.LDT.Graph.Partition

/-!
# Stable graph components in the Raz–Safra deletion process

The Raz–Safra graph-partition lemma used in the Moshkovitz–Raz (MR) low-degree test is proved by
a graph-deletion process with two operations. Operation 1 deletes every edge at a vertex of a
nontrivial component that has at most `2α |V|` neighbors. Operation 2 picks a vertex `v` whose
defect set `D(v)` (vertices of its component that are neither `v` nor adjacent to `v`) is
nonempty and deletes all edges between the neighbors of `v` and `D(v)`. This file proves what
holds once neither operation applies:

* if Operation 2 is unavailable, every connected component is a clique
  (`graph_component_clique_of_noOperationTwo`);
* if Operation 1 is unavailable, every nontrivial connected component has more than `2α |V|`
  vertices (`graph_nontrivial_component_card_gt_of_noOperationOne`).

It also proves the separation facts used along the process: an isolated vertex reaches only
itself, and after an Operation 2 cut no defect vertex is reachable from the pivot in any later
subgraph (`graph_noReach_defect_after_cut`). The deletion process itself and its edge counting
are in the `PCP.LDT.GraphDeletion` modules.
-/

namespace PCP.Graph



noncomputable section

variable {V : Type*}

/-- Undirected adjacency associated to an ordered relation. -/
def graphAdj (E : V → V → Prop) (u v : V) : Prop :=
  E u v ∨ E v u

/-- Connectivity in the undirected graph associated to an ordered relation. -/
def graphReach (E : V → V → Prop) (u v : V) : Prop :=
  Relation.ReflTransGen (graphAdj E) u v

/-- The finite neighborhood of a vertex in the undirected graph. -/
def graphNeighborFinset [Fintype V] (E : V → V → Prop) (v : V) : Finset V := by
  classical
  exact (Finset.univ : Finset V).filter fun w : V => graphAdj E v w

/-- The finite connected component of a vertex. -/
def graphComponentFinset [Fintype V] (E : V → V → Prop) (v : V) : Finset V := by
  classical
  exact (Finset.univ : Finset V).filter fun w : V => graphReach E v w

/--
The near side of `v` inside its component: `v` itself and the current
neighbors of `v`.
-/
def graphNearSideFinset [Fintype V] (E : V → V → Prop) (v : V) : Finset V := by
  classical
  exact (graphComponentFinset E v).filter fun w : V => w = v ∨ graphAdj E v w

/--
The defect set `D(v)` from the MR deletion proof: vertices in the component of
`v` that are not `v` and are not adjacent to `v`.
-/
def graphDefectFinset [Fintype V] (E : V → V → Prop) (v : V) : Finset V := by
  classical
  exact (graphComponentFinset E v).filter fun w : V => w ≠ v ∧ ¬ graphAdj E v w

/--
Operation 1 is unavailable: any vertex lying in a nontrivial current component
has more than `2α |V|` current neighbors.
-/
def GraphNoOperationOne [Fintype V] (E : V → V → Prop) (α : ℝ) : Prop :=
  ∀ v : V, (∃ u : V, u ≠ v ∧ graphReach E v u) →
    2 * α * (Fintype.card V : ℝ) < ((graphNeighborFinset E v).card : ℝ)

/--
Operation 2 is unavailable: if `D(v)` is nonempty, there is no current edge
from a neighbor of `v` into `D(v)`.
-/
def GraphNoOperationTwo [Fintype V] (E : V → V → Prop) : Prop :=
  ∀ v : V, (graphDefectFinset E v).Nonempty →
    ∀ w u : V, w ∈ graphNeighborFinset E v → u ∈ graphDefectFinset E v →
      ¬ graphAdj E w u

section Basic

variable [Fintype V] {E : V → V → Prop} {u v w : V}

omit [Fintype V] in
theorem graphAdj_symm (h : graphAdj E u v) : graphAdj E v u := by
  rcases h with huv | hvu
  · exact Or.inr huv
  · exact Or.inl hvu

omit [Fintype V] in
theorem graphReach_refl (E : V → V → Prop) (v : V) : graphReach E v v := by
  exact Relation.ReflTransGen.refl

omit [Fintype V] in
theorem graphReach_single (h : graphAdj E u v) : graphReach E u v := by
  exact Relation.ReflTransGen.single h

omit [Fintype V] in
theorem graphReach_tail (huv : graphReach E u v) (hvw : graphAdj E v w) :
    graphReach E u w := by
  exact Relation.ReflTransGen.tail huv hvw

omit [Fintype V] in
theorem graphReach_trans (huv : graphReach E u v) (hvw : graphReach E v w) :
    graphReach E u w := by
  exact Relation.ReflTransGen.trans huv hvw

omit [Fintype V] in
theorem graphReach_symm (huv : graphReach E u v) : graphReach E v u := by
  induction huv with
  | refl =>
      exact graphReach_refl E u
  | tail hpath hab ih =>
      exact graphReach_trans (graphReach_single (graphAdj_symm hab)) ih

theorem mem_graphNeighborFinset_iff :
    w ∈ graphNeighborFinset E v ↔ graphAdj E v w := by
  classical
  simp [graphNeighborFinset]

theorem mem_graphComponentFinset_iff :
    w ∈ graphComponentFinset E v ↔ graphReach E v w := by
  classical
  simp [graphComponentFinset]

theorem mem_graphNearSideFinset_iff :
    w ∈ graphNearSideFinset E v ↔
      graphReach E v w ∧ (w = v ∨ graphAdj E v w) := by
  classical
  simp [graphNearSideFinset, mem_graphComponentFinset_iff]

theorem mem_graphDefectFinset_iff :
    w ∈ graphDefectFinset E v ↔
      graphReach E v w ∧ w ≠ v ∧ ¬ graphAdj E v w := by
  classical
  simp [graphDefectFinset, mem_graphComponentFinset_iff]

theorem graphNeighborFinset_subset_componentFinset
    (hw : w ∈ graphNeighborFinset E v) :
    w ∈ graphComponentFinset E v := by
  have hadj := (mem_graphNeighborFinset_iff (E := E) (v := v) (w := w)).1 hw
  exact (mem_graphComponentFinset_iff (E := E) (v := v) (w := w)).2
    (graphReach_single hadj)

theorem graphNeighborFinset_card_le_componentFinset_card (E : V → V → Prop) (v : V) :
    (graphNeighborFinset E v).card ≤ (graphComponentFinset E v).card := by
  classical
  exact Finset.card_le_card fun w hw =>
    graphNeighborFinset_subset_componentFinset (E := E) (v := v) (w := w) hw

theorem graphNeighborFinset_card_real_le_componentFinset_card (E : V → V → Prop) (v : V) :
    (((graphNeighborFinset E v).card : ℝ) ≤
      ((graphComponentFinset E v).card : ℝ)) := by
  exact_mod_cast graphNeighborFinset_card_le_componentFinset_card (V := V) E v

theorem graphComponentFinset_eq_of_reachable
    (hreach : graphReach E v w) :
    graphComponentFinset E v = graphComponentFinset E w := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hvx := (mem_graphComponentFinset_iff (E := E) (v := v) (w := x)).1 hx
    exact (mem_graphComponentFinset_iff (E := E) (v := w) (w := x)).2
      (graphReach_trans (graphReach_symm hreach) hvx)
  · intro hx
    have hwx := (mem_graphComponentFinset_iff (E := E) (v := w) (w := x)).1 hx
    exact (mem_graphComponentFinset_iff (E := E) (v := v) (w := x)).2
      (graphReach_trans hreach hwx)

end Basic

section PathCrossing

variable {R : V → V → Prop}

/--
A path from inside a finite cut to outside it has a first edge crossing the
cut.  This is the finite path-crossing lemma used in the Operation 2
termination argument.
-/
theorem reflTransGen_crosses_finset
    (S : Finset V) {u v : V} (huS : u ∈ S) (hvS : v ∉ S)
    (hpath : Relation.ReflTransGen R u v) :
    ∃ a : V, a ∈ S ∧ ∃ b : V, b ∉ S ∧ R a b := by
  classical
  induction hpath with
  | refl =>
      exact False.elim (hvS huS)
  | tail hpath hab ih =>
      rename_i b c
      by_cases hbS : b ∈ S
      · exact ⟨b, hbS, c, hvS, hab⟩
      · exact ih hbS

end PathCrossing

section OneStepSeparation

/--
If a vertex is isolated in the current graph, every reachable vertex is itself.
This is the Operation 1 separation fact in the Raz–Safra deletion process:
after all incident edges of `v` are deleted, `v` forms a singleton component.
-/
theorem graphReach_eq_of_isolated
    {E : V → V → Prop} {u v : V}
    (hisolated : ∀ w : V, ¬ graphAdj E v w)
    (hreach : graphReach E v u) :
    u = v := by
  induction hreach with
  | refl =>
      rfl
  | tail hpath hab ih =>
      rename_i b c
      have hbv : b = v := ih
      subst b
      exact False.elim ((hisolated c) hab)

/--
Contrapositive form of `graphReach_eq_of_isolated`: an isolated vertex cannot
reach a distinct vertex.
-/
theorem graph_noReach_ne_of_isolated
    {E : V → V → Prop} {u v : V}
    (hisolated : ∀ w : V, ¬ graphAdj E v w) (hne : u ≠ v) :
    ¬ graphReach E v u := by
  intro hreach
  exact hne (graphReach_eq_of_isolated hisolated hreach)

variable [Fintype V]

/--
One-step Operation 2 separation.  Let `E` be the graph before an Operation 2
cut at pivot `v`, and let `E'` be any later subgraph.  If `E'` has no edge from
the original neighbor side of `v` into the original defect side `D(v)`, then
no defect vertex remains reachable from `v` in `E'`.

This is the formal version of the MR invariant: once Operation 2 deletes all
edges between `N(v)` and `D(v)`, those two sides are separated forever because
later steps only delete more edges.
-/
theorem graph_noReach_defect_after_cut
    {E E' : V → V → Prop} {u v : V}
    (hsub : ∀ a b : V, graphAdj E' a b → graphAdj E a b)
    (hcut :
      ∀ w z : V, w ∈ graphNeighborFinset E v → z ∈ graphDefectFinset E v →
        ¬ graphAdj E' w z)
    (huDef : u ∈ graphDefectFinset E v) :
    ¬ graphReach E' v u := by
  classical
  intro hreach'
  let S : Finset V := graphNearSideFinset E v
  have hvS : v ∈ S := by
    exact (mem_graphNearSideFinset_iff (E := E) (v := v) (w := v)).2
      ⟨graphReach_refl E v, Or.inl rfl⟩
  have huDefInfo :=
    (mem_graphDefectFinset_iff (E := E) (v := v) (w := u)).1 huDef
  have huNotS : u ∉ S := by
    intro huS
    have huNear :=
      (mem_graphNearSideFinset_iff (E := E) (v := v) (w := u)).1 huS
    rcases huNear.2 with huv | huv
    · exact huDefInfo.2.1 huv
    · exact huDefInfo.2.2 huv
  rcases reflTransGen_crosses_finset
      (R := graphAdj E') S hvS huNotS hreach' with
    ⟨a, haS, b, hbNotS, hab'⟩
  have haNear :=
    (mem_graphNearSideFinset_iff (E := E) (v := v) (w := a)).1 haS
  have hab : graphAdj E a b := hsub a b hab'
  have hbReach : graphReach E v b := graphReach_tail haNear.1 hab
  have haNeighbor : a ∈ graphNeighborFinset E v := by
    rcases haNear.2 with hav | hva
    · subst a
      have hbS : b ∈ S := by
        exact (mem_graphNearSideFinset_iff (E := E) (v := v) (w := b)).2
          ⟨graphReach_single hab, Or.inr hab⟩
      exact False.elim (hbNotS hbS)
    · exact (mem_graphNeighborFinset_iff (E := E) (v := v) (w := a)).2 hva
  have hbNotNear :
      ¬ (graphReach E v b ∧ (b = v ∨ graphAdj E v b)) := by
    intro hb
    exact hbNotS
      ((mem_graphNearSideFinset_iff (E := E) (v := v) (w := b)).2 hb)
  have hb_ne : b ≠ v := by
    intro hbv
    exact hbNotNear ⟨hbReach, Or.inl hbv⟩
  have hb_nonadj : ¬ graphAdj E v b := by
    intro hvb
    exact hbNotNear ⟨hbReach, Or.inr hvb⟩
  have hbDef : b ∈ graphDefectFinset E v := by
    exact (mem_graphDefectFinset_iff (E := E) (v := v) (w := b)).2
      ⟨hbReach, hb_ne, hb_nonadj⟩
  exact (hcut a b haNeighbor hbDef) hab'

end OneStepSeparation

section StableEndpoint

variable [Fintype V] {E : V → V → Prop} {u v : V}

/--
If Operation 2 is unavailable, a vertex has no defect vertices in its current
component.  Equivalently, every vertex in its component is either itself or an
undirected neighbor.
-/
theorem graph_component_clique_or_eq_of_noOperationTwo
    (hno2 : GraphNoOperationTwo E) (hreach : graphReach E v u) :
    u = v ∨ graphAdj E v u := by
  classical
  by_cases hdone : u = v ∨ graphAdj E v u
  · exact hdone
  · have hne : u ≠ v := by
      intro huv
      exact hdone (Or.inl huv)
    have hnonadj : ¬ graphAdj E v u := by
      intro huv
      exact hdone (Or.inr huv)
    have huDef : u ∈ graphDefectFinset E v := by
      exact (mem_graphDefectFinset_iff (E := E) (v := v) (w := u)).2
        ⟨hreach, hne, hnonadj⟩
    have hdefNonempty : (graphDefectFinset E v).Nonempty := ⟨u, huDef⟩
    let S : Finset V := graphNearSideFinset E v
    have hvS : v ∈ S := by
      exact (mem_graphNearSideFinset_iff (E := E) (v := v) (w := v)).2
        ⟨graphReach_refl E v, Or.inl rfl⟩
    have huNotS : u ∉ S := by
      intro huS
      have huNear :=
        (mem_graphNearSideFinset_iff (E := E) (v := v) (w := u)).1 huS
      exact hdone huNear.2
    rcases reflTransGen_crosses_finset
        (R := graphAdj E) S hvS huNotS hreach with
      ⟨a, haS, b, hbNotS, hab⟩
    have haNear :=
      (mem_graphNearSideFinset_iff (E := E) (v := v) (w := a)).1 haS
    have hbReach : graphReach E v b := graphReach_tail haNear.1 hab
    have haNeighbor : a ∈ graphNeighborFinset E v := by
      rcases haNear.2 with hav | hva
      · subst a
        have hbS : b ∈ S := by
          exact (mem_graphNearSideFinset_iff (E := E) (v := v) (w := b)).2
            ⟨graphReach_single hab, Or.inr hab⟩
        exact False.elim (hbNotS hbS)
      · exact (mem_graphNeighborFinset_iff (E := E) (v := v) (w := a)).2 hva
    have hbNotNear :
        ¬ (graphReach E v b ∧ (b = v ∨ graphAdj E v b)) := by
      intro hb
      exact hbNotS
        ((mem_graphNearSideFinset_iff (E := E) (v := v) (w := b)).2 hb)
    have hb_ne : b ≠ v := by
      intro hbv
      exact hbNotNear ⟨hbReach, Or.inl hbv⟩
    have hb_nonadj : ¬ graphAdj E v b := by
      intro hvb
      exact hbNotNear ⟨hbReach, Or.inr hvb⟩
    have hbDef : b ∈ graphDefectFinset E v := by
      exact (mem_graphDefectFinset_iff (E := E) (v := v) (w := b)).2
        ⟨hbReach, hb_ne, hb_nonadj⟩
    exact False.elim ((hno2 v hdefNonempty a b haNeighbor hbDef) hab)

/--
Clique form of the previous theorem: in a stable final graph, any two distinct
vertices in one component are adjacent.
-/
theorem graph_component_clique_of_noOperationTwo
    (hno2 : GraphNoOperationTwo E) (hreach : graphReach E v u) (hne : u ≠ v) :
    graphAdj E v u := by
  rcases graph_component_clique_or_eq_of_noOperationTwo
      (E := E) (v := v) (u := u) hno2 hreach with huv | huv
  · exact False.elim (hne huv)
  · exact huv

/--
If Operation 1 is unavailable, every nontrivial connected component is larger
than `2α |V|`.
-/
theorem graph_nontrivial_component_card_gt_of_noOperationOne
    {α : ℝ} (hno1 : GraphNoOperationOne E α)
    (hreach : graphReach E v u) (hne : u ≠ v) :
    2 * α * (Fintype.card V : ℝ) <
      ((graphComponentFinset E v).card : ℝ) := by
  have hneighbor :
      2 * α * (Fintype.card V : ℝ) <
        ((graphNeighborFinset E v).card : ℝ) :=
    hno1 v ⟨u, hne, hreach⟩
  have hle := graphNeighborFinset_card_real_le_componentFinset_card (V := V) E v
  exact hneighbor.trans_le hle

/--
In a stable graph (neither Operation 1 nor Operation 2 available), any two distinct vertices of
one component are adjacent, and every nontrivial component has more than `2α |V|` vertices.
-/
theorem stableGraph_component_clique_and_large
    {α : ℝ} (hno1 : GraphNoOperationOne E α) (hno2 : GraphNoOperationTwo E) :
    (∀ v u : V, graphReach E v u → u ≠ v → graphAdj E v u) ∧
      (∀ v u : V, graphReach E v u → u ≠ v →
        2 * α * (Fintype.card V : ℝ) <
          ((graphComponentFinset E v).card : ℝ)) := by
  constructor
  · intro v u hreach hne
    exact graph_component_clique_of_noOperationTwo
      (E := E) (v := v) (u := u) hno2 hreach hne
  · intro v u hreach hne
    exact graph_nontrivial_component_card_gt_of_noOperationOne
      (E := E) (v := v) (u := u) hno1 hreach hne

end StableEndpoint

end

end PCP.Graph
