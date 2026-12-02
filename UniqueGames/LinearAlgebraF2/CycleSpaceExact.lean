import UniqueGames.Walk.Mixed
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank of the edge-vector span of a graph over `F2`

For a finite simple graph `G` on `V`, this file computes the dimension of the span of the edge
vectors `e_u + e_v` in `V → F2`: it equals `|V|` minus the number of connected components, and
also the number of non-isolated vertices minus the number of components containing an edge. (By
rank–nullity this determines the dimension of the cycle space.) The proof picks a root in each
component and shows that the vectors `e_root + e_v`, for `v` not a root, form a basis.

## Main results
* `finrank_edgeVecSpan_eq_card_sub_card_components`
* `finrank_edgeVecSpan_eq_card_activeVertices_sub_card_activeComponents`
-/

namespace UniqueGames
section
open Boolean

noncomputable section

open SimpleGraph
open scoped BigOperators

/-- Coordinate vector at `v`. -/
def graphCoordVec {V : Type*} [DecidableEq V] (v : V) : V → F2 :=
  fun w => if w = v then 1 else 0

/-- Unoriented edge vector attached to an unordered pair. -/
def graphEdgeVec {V : Type*} [DecidableEq V] (e : Sym2 V) : V → F2 :=
  fun w => if w ∈ e then 1 else 0

@[simp] theorem graphCoordVec_apply {V : Type*} [DecidableEq V] (v w : V) :
    graphCoordVec v w = if w = v then 1 else 0 := rfl

@[simp] theorem graphEdgeVec_apply {V : Type*} [DecidableEq V] (e : Sym2 V) (w : V) :
    graphEdgeVec e w = if w ∈ e then 1 else 0 := rfl

theorem graphCoordVec_add_self {V : Type*} [DecidableEq V] (v : V) :
    graphCoordVec v + graphCoordVec v = 0 := by
  ext w
  by_cases hw : w = v
  · subst hw
    have h : (1 : F2) + 1 = 0 := by decide
    simpa [graphCoordVec] using h
  · simp [graphCoordVec, hw]

theorem graphEdgeVec_mk_eq_coord_add_coord
    {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v) :
    graphEdgeVec s(u, v) = graphCoordVec u + graphCoordVec v := by
  ext w
  by_cases hwu : w = u
  · subst hwu
    simp [graphEdgeVec, graphCoordVec, huv]
  · by_cases hwv : w = v
    · subst hwv
      simp [graphEdgeVec, graphCoordVec, hwu]
    · simp [graphEdgeVec, graphCoordVec, hwu, hwv]

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Span of the graph edge-vectors over `F2`. -/
def edgeVecSpan (G : SimpleGraph V) [DecidableRel G.Adj] : Submodule F2 (V → F2) :=
  Submodule.span F2 (Set.range fun e : G.edgeSet => graphEdgeVec (e : Sym2 V))

/-- A chosen root in each connected component. -/
def componentRoot (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent) : V :=
  Classical.choose (Quot.exists_rep c)

omit [Fintype V] [DecidableEq V] in
theorem connectedComponentMk_componentRoot
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent) :
    G.connectedComponentMk (componentRoot G c) = c :=
  Classical.choose_spec (Quot.exists_rep c)

/-- Root-difference vector attached to a vertex. -/
def rootDiffVec (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : V → F2 :=
  graphCoordVec (componentRoot G (G.connectedComponentMk v)) + graphCoordVec v

/-- Non-root vertices for the chosen component roots. -/
def nonRootVertex (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {v : V // v ≠ componentRoot G (G.connectedComponentMk v)}

/-- Vertices incident to at least one edge. -/
def activeVertex (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {v : V // ∃ w, G.Adj v w}

/-- Connected components containing at least one edge. -/
def activeComponent (G : SimpleGraph V) [DecidableRel G.Adj] :=
  {c : G.ConnectedComponent // ∃ w, G.Adj (componentRoot G c) w}

instance instFintypeActiveVertex (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (activeVertex G) := by
  classical
  unfold activeVertex
  infer_instance

instance instFintypeActiveComponent (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (activeComponent G) := by
  classical
  unfold activeComponent
  infer_instance

instance instFintypeNonRootVertex (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype (nonRootVertex G) := by
  classical
  unfold nonRootVertex
  infer_instance

omit [Fintype V] in
theorem rootDiffVec_eq_zero_of_is_root
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hv : v = componentRoot G (G.connectedComponentMk v)) :
    rootDiffVec G v = 0 := by
  ext x
  rw [rootDiffVec, Pi.zero_apply, hv, connectedComponentMk_componentRoot]
  exact congrFun (graphCoordVec_add_self (componentRoot G (G.connectedComponentMk v))) x

omit [Fintype V] [DecidableEq V] in
theorem eq_of_reachable_of_not_active
    (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V}
    (hvw : G.Reachable v w)
    (hv : ¬ ∃ z, G.Adj v z) :
    w = v := by
  rcases hvw with ⟨p⟩
  induction p with
  | nil =>
      rfl
  | @cons u v w h p ih =>
      exact (hv ⟨v, h⟩).elim

omit [Fintype V] [DecidableEq V] in
theorem componentRoot_eq_self_of_not_active
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (hv : ¬ ∃ w, G.Adj v w) :
    componentRoot G (G.connectedComponentMk v) = v := by
  have hreach :
      G.Reachable v (componentRoot G (G.connectedComponentMk v)) := by
    exact
      ((SimpleGraph.ConnectedComponent.eq
        (G := G)
        (v := componentRoot G (G.connectedComponentMk v))
        (w := v)).mp
        (connectedComponentMk_componentRoot G (G.connectedComponentMk v))).symm
  exact eq_of_reachable_of_not_active G hreach hv

omit [Fintype V] in
theorem walk_sum_graphEdgeVec_eq_coord_add_coord
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) :
    (p.edges.map graphEdgeVec).sum = graphCoordVec u + graphCoordVec v := by
  induction p with
  | nil =>
      simp [graphCoordVec_add_self]
  | @cons u v w h p ih =>
      rw [Walk.edges_cons, List.map_cons, List.sum_cons, ih]
      rw [graphEdgeVec_mk_eq_coord_add_coord h.ne]
      calc
        graphCoordVec u + graphCoordVec v + (graphCoordVec v + graphCoordVec w)
            = graphCoordVec u + (graphCoordVec v + graphCoordVec v) + graphCoordVec w := by
                abel
        _ = graphCoordVec u + 0 + graphCoordVec w := by
              rw [graphCoordVec_add_self]
        _ = graphCoordVec u + graphCoordVec w := by
              simp

omit [Fintype V] in
theorem list_sum_graphEdgeVec_mem_edgeVecSpan
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List (Sym2 V))
    (hL : ∀ e ∈ L, e ∈ G.edgeSet) :
    (L.map graphEdgeVec).sum ∈ edgeVecSpan G := by
  revert hL
  induction L with
  | nil =>
      simp [edgeVecSpan]
  | cons e L ih =>
      intro hL
      rw [List.map_cons, List.sum_cons]
      refine Submodule.add_mem _ ?_ (ih ?_)
      · exact Submodule.subset_span ⟨⟨e, hL e (by simp)⟩, rfl⟩
      · intro e' he'
        exact hL e' (by simp [he'])

omit [Fintype V] in
theorem coord_add_coord_mem_edgeVecSpan_of_reachable
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Reachable u v) :
    graphCoordVec u + graphCoordVec v ∈ edgeVecSpan G := by
  rcases h with ⟨p⟩
  rw [← walk_sum_graphEdgeVec_eq_coord_add_coord p]
  exact list_sum_graphEdgeVec_mem_edgeVecSpan G p.edges (fun e he => p.edges_subset_edgeSet he)

omit [Fintype V] in
theorem rootDiffVec_mem_edgeVecSpan
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    rootDiffVec G v ∈ edgeVecSpan G := by
  dsimp [rootDiffVec]
  have hreach :
      G.Reachable (componentRoot G (G.connectedComponentMk v)) v := by
    exact
      (SimpleGraph.ConnectedComponent.eq
        (G := G)
        (v := componentRoot G (G.connectedComponentMk v))
        (w := v)).mp
        (connectedComponentMk_componentRoot G (G.connectedComponentMk v))
  exact coord_add_coord_mem_edgeVecSpan_of_reachable G hreach

omit [Fintype V] in
theorem edgeVec_eq_rootDiff_add_rootDiff
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    graphEdgeVec s(u, v) = rootDiffVec G u + rootDiffVec G v := by
  have huv : u ≠ v := h.ne
  have hcc : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.sound h.reachable
  rw [graphEdgeVec_mk_eq_coord_add_coord huv, rootDiffVec, rootDiffVec, hcc]
  let r := componentRoot G (G.connectedComponentMk v)
  calc
    graphCoordVec u + graphCoordVec v
        = (graphCoordVec r + graphCoordVec r) + (graphCoordVec u + graphCoordVec v) := by
            rw [graphCoordVec_add_self]
            simp
    _ = (graphCoordVec r + graphCoordVec u) + (graphCoordVec r + graphCoordVec v) := by
          abel

omit [Fintype V] in
theorem edgeVecSpan_le_span_rootDiff
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgeVecSpan G ≤ Submodule.span F2 (Set.range (rootDiffVec G)) := by
  refine Submodule.span_le.2 ?_
  intro z hz
  rcases hz with ⟨e, rfl⟩
  rcases e with ⟨e, he⟩
  rcases Quot.exists_rep e with ⟨uv, rfl⟩
  rcases uv with ⟨u, v⟩
  have hadj : G.Adj u v := G.mem_edgeSet.mp he
  change graphEdgeVec s(u, v) ∈ Submodule.span F2 (Set.range (rootDiffVec G))
  rw [edgeVec_eq_rootDiff_add_rootDiff G hadj]
  exact Submodule.add_mem _ (Submodule.subset_span ⟨u, rfl⟩) (Submodule.subset_span ⟨v, rfl⟩)

omit [Fintype V] in
theorem span_rootDiff_le_edgeVecSpan
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Submodule.span F2 (Set.range (rootDiffVec G)) ≤ edgeVecSpan G := by
  refine Submodule.span_le.2 ?_
  intro z hz
  rcases hz with ⟨v, rfl⟩
  exact rootDiffVec_mem_edgeVecSpan G v

omit [Fintype V] in
theorem span_rootDiff_eq_edgeVecSpan
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Submodule.span F2 (Set.range (rootDiffVec G)) = edgeVecSpan G := by
  exact le_antisymm (span_rootDiff_le_edgeVecSpan G) (edgeVecSpan_le_span_rootDiff G)

omit [Fintype V] in
theorem rootDiff_apply_self_nonRoot
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (j : nonRootVertex G) :
    rootDiffVec G j.1 j.1 = 1 := by
  have hj : j.1 ≠ componentRoot G (G.connectedComponentMk j.1) := j.2
  simp [rootDiffVec, graphCoordVec, hj]

omit [Fintype V] in
theorem rootDiff_apply_other_nonRoot
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {i j : nonRootVertex G} (hij : i ≠ j) :
    rootDiffVec G i.1 j.1 = 0 := by
  have hijv : i.1 ≠ j.1 := by
    intro h
    exact hij (Subtype.ext h)
  have hroot : componentRoot G (G.connectedComponentMk i.1) ≠ j.1 := by
    intro hEq
    have hcc : G.connectedComponentMk i.1 = G.connectedComponentMk j.1 := by
      rw [← connectedComponentMk_componentRoot G (G.connectedComponentMk i.1), hEq]
    exact j.2 ((by simpa [hcc] using hEq.symm) : j.1 = componentRoot G (G.connectedComponentMk j.1))
  have hroot' : j.1 ≠ componentRoot G (G.connectedComponentMk i.1) := by
    exact hroot.symm
  simp [rootDiffVec, graphCoordVec, hroot', hijv.symm]

/-- The root-difference vectors `e_root + e_v` of the non-root vertices are linearly independent
over `F2`. -/
theorem linearIndependent_rootDiff_nonRoot
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    LinearIndependent F2 (fun j : nonRootVertex G => rootDiffVec G j.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hEval := congrFun hg j.1
  simp [Pi.smul_apply] at hEval
  rw [Finset.sum_eq_single j] at hEval
  · simpa [rootDiff_apply_self_nonRoot] using hEval
  · intro i hi hij
    rw [rootDiff_apply_other_nonRoot G hij]
    simp
  · intro hj
    simp at hj

/-- The chosen roots are in bijection with the connected components. -/
def rootVertexEquivComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    {v : V // v = componentRoot G (G.connectedComponentMk v)} ≃ G.ConnectedComponent where
  toFun v := G.connectedComponentMk v.1
  invFun c := ⟨componentRoot G c, by simp [connectedComponentMk_componentRoot]⟩
  left_inv v := by
    apply Subtype.ext
    exact v.2.symm
  right_inv c := by
    simp [connectedComponentMk_componentRoot]

/-- Isolated vertices are in bijection with the connected components whose root is isolated
(these components are singletons). -/
def inactiveVertexEquivInactiveComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    {v : V // ¬ ∃ w, G.Adj v w} ≃ {c : G.ConnectedComponent // ¬ ∃ w, G.Adj (componentRoot G c) w} where
  toFun v := by
    refine ⟨G.connectedComponentMk v.1, ?_⟩
    intro hw
    rcases hw with ⟨w, hw⟩
    have hroot : componentRoot G (G.connectedComponentMk v.1) = v.1 :=
      componentRoot_eq_self_of_not_active G v.2
    exact v.2 ⟨w, by simpa [hroot] using hw⟩
  invFun c := ⟨componentRoot G c.1, c.2⟩
  left_inv v := by
    apply Subtype.ext
    exact componentRoot_eq_self_of_not_active G v.2
  right_inv c := by
    apply Subtype.ext
    exact connectedComponentMk_componentRoot G c.1

theorem card_nonRootVertex_eq_card_sub_card_components
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (nonRootVertex G) = Fintype.card V - Fintype.card G.ConnectedComponent := by
  classical
  let p : V → Prop := fun v => v = componentRoot G (G.connectedComponentMk v)
  have hroot :
      Fintype.card {v : V // p v} = Fintype.card G.ConnectedComponent := by
    exact Fintype.card_congr (rootVertexEquivComponent G)
  calc
    Fintype.card (nonRootVertex G) = Fintype.card {v : V // ¬ p v} := by
      rfl
    _ = Fintype.card V - Fintype.card {v : V // p v} := by
      simp
    _ = Fintype.card V - Fintype.card G.ConnectedComponent := by
      rw [hroot]

omit [Fintype V] in
theorem span_nonRootDiff_eq_edgeVecSpan
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Submodule.span F2 (Set.range fun j : nonRootVertex G => rootDiffVec G j.1) = edgeVecSpan G := by
  have h1 :
      Submodule.span F2 (Set.range (rootDiffVec G)) ≤
        Submodule.span F2 (Set.range fun j : nonRootVertex G => rootDiffVec G j.1) := by
    refine Submodule.span_le.2 ?_
    intro z hz
    rcases hz with ⟨v, rfl⟩
    by_cases hv : v = componentRoot G (G.connectedComponentMk v)
    · simp [rootDiffVec_eq_zero_of_is_root G hv]
    · exact Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩
  have h2 :
      Submodule.span F2 (Set.range fun j : nonRootVertex G => rootDiffVec G j.1) ≤
        Submodule.span F2 (Set.range (rootDiffVec G)) := by
    refine Submodule.span_le.2 ?_
    intro z hz
    rcases hz with ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.1, rfl⟩
  calc
    Submodule.span F2 (Set.range fun j : nonRootVertex G => rootDiffVec G j.1)
        = Submodule.span F2 (Set.range (rootDiffVec G)) := by
          exact le_antisymm h2 h1
    _ = edgeVecSpan G := span_rootDiff_eq_edgeVecSpan G

/-- The span of the edge vectors of `G` over `F2` has dimension `|V| - c(G)`, where `c(G)` is the
number of connected components. -/
theorem finrank_edgeVecSpan_eq_card_sub_card_components
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.finrank F2 ↥(edgeVecSpan G) =
      Fintype.card V - Fintype.card G.ConnectedComponent := by
  rw [← span_nonRootDiff_eq_edgeVecSpan G]
  rw [finrank_span_eq_card (linearIndependent_rootDiff_nonRoot G)]
  exact card_nonRootVertex_eq_card_sub_card_components G

/-- The span of the edge vectors of `G` over `F2` has dimension equal to the number of
non-isolated vertices minus the number of connected components that contain an edge. -/
theorem finrank_edgeVecSpan_eq_card_activeVertices_sub_card_activeComponents
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.finrank F2 ↥(edgeVecSpan G) =
      Fintype.card (activeVertex G) - Fintype.card (activeComponent G) := by
  classical
  let pV : V → Prop := fun v => ∃ w, G.Adj v w
  let pC : G.ConnectedComponent → Prop := fun c => ∃ w, G.Adj (componentRoot G c) w
  have hInactive :
      Fintype.card {v : V // ¬ pV v} =
        Fintype.card {c : G.ConnectedComponent // ¬ pC c} := by
    exact Fintype.card_congr (inactiveVertexEquivInactiveComponent G)
  have hV :
      Fintype.card {v : V // ¬ pV v} =
        Fintype.card V - Fintype.card {v : V // pV v} := by
    simp
  have hC :
      Fintype.card {c : G.ConnectedComponent // ¬ pC c} =
        Fintype.card G.ConnectedComponent - Fintype.card {c : G.ConnectedComponent // pC c} := by
    simp
  have hLeV : Fintype.card {v : V // pV v} ≤ Fintype.card V := Fintype.card_subtype_le pV
  have hLeC :
      Fintype.card {c : G.ConnectedComponent // pC c} ≤ Fintype.card G.ConnectedComponent :=
    Fintype.card_subtype_le pC
  rw [finrank_edgeVecSpan_eq_card_sub_card_components G]
  change
    Fintype.card V - Fintype.card G.ConnectedComponent =
      Fintype.card {v : V // pV v} - Fintype.card {c : G.ConnectedComponent // pC c}
  omega

end SimpleGraph

end

end
end UniqueGames
