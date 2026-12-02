import UniqueGames.Walk.Mixed
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# An upper bound on the rank of the edge-vector span over `F2`

For a finite simple graph `G` on `V`, the edge vectors `e_u + e_v` span a subspace of `V → F2` of
dimension at most `|V|` minus the number of connected components (`finrank_edgeVecSpan_le`): the
span lies in the kernel of the surjective map `componentSumMap` summing coordinates over each
component.  The equality is `finrank_edgeVecSpan_eq_card_sub_card_components` in
`UniqueGames.LinearAlgebraF2.CycleSpaceExact`.
-/

namespace UniqueGames
section
open Boolean

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

open SimpleGraph
open scoped BigOperators

/-- The coordinate basis vector at `v`. -/
def coordVec {V : Type*} [DecidableEq V] (v : V) : V → F2 :=
  fun w => if w = v then 1 else 0

/-- The unoriented edge incidence vector of an unordered pair. -/
def edgeVec {V : Type*} [DecidableEq V] (e : Sym2 V) : V → F2 :=
  fun w => if w ∈ e then 1 else 0

@[simp] theorem coordVec_apply {V : Type*} [DecidableEq V] (v w : V) :
    coordVec v w = if w = v then 1 else 0 := rfl

@[simp] theorem edgeVec_apply {V : Type*} [DecidableEq V] (e : Sym2 V) (w : V) :
    edgeVec e w = if w ∈ e then 1 else 0 := rfl

theorem coordVec_add_self {V : Type*} [DecidableEq V] (v : V) :
    coordVec v + coordVec v = 0 := by
  ext w
  by_cases hw : w = v
  · subst hw
    have h : (1 : F2) + 1 = 0 := by decide
    simpa [coordVec] using h
  · simp [coordVec, hw]

theorem edgeVec_mk_eq_coordVec_add_coordVec
    {V : Type*} [DecidableEq V] {u v : V} (huv : u ≠ v) :
    edgeVec s(u, v) = coordVec u + coordVec v := by
  ext w
  by_cases hwu : w = u
  · subst hwu
    simp [edgeVec, coordVec, huv]
  · by_cases hwv : w = v
    · subst hwv
      simp [edgeVec, coordVec, hwu]
    · simp [edgeVec, coordVec, hwu, hwv]

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The span of the edge incidence vectors `e_u + e_v` of a graph, a subspace of `V → F2`. -/
def legacyEdgeVecSpan (G : SimpleGraph V) [DecidableRel G.Adj] : Submodule F2 (V → F2) :=
  Submodule.span F2 (Set.range fun e : G.edgeSet => edgeVec (e : Sym2 V))

/-- The linear map `(V → F2) → (G.ConnectedComponent → F2)` sending `z` to its coordinate sums
`∑_{v ∈ c} z v` over the connected components `c`. -/
def componentSumMap (G : SimpleGraph V) [DecidableRel G.Adj] :
    (V → F2) →ₗ[F2] (G.ConnectedComponent → F2) where
  toFun z c := ∑ v : c.supp, z v
  map_add' z w := by
    ext c
    simp [Finset.sum_add_distrib]
  map_smul' a z := by
    ext c
    simp [Finset.mul_sum]

/-- A chosen vertex in each connected component. -/
def legacyComponentRoot (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent) : V :=
  Classical.choose (Quot.exists_rep c)

omit [Fintype V] [DecidableEq V] in
theorem connectedComponentMk_legacyComponentRoot
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : G.ConnectedComponent) :
    G.connectedComponentMk (legacyComponentRoot G c) = c :=
  Classical.choose_spec (Quot.exists_rep c)

theorem componentSumMap_apply_coordVec
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent] (v : V) :
    componentSumMap G (coordVec v) = coordVec (G.connectedComponentMk v) := by
  ext c
  classical
  by_cases hcv : c = G.connectedComponentMk v
  · subst hcv
    let vv : (G.connectedComponentMk v).supp := ⟨v, by
      exact (ConnectedComponent.mem_supp_iff _ _).2 rfl⟩
    change (∑ x : (G.connectedComponentMk v).supp, coordVec v x) =
      coordVec (G.connectedComponentMk v) (G.connectedComponentMk v)
    rw [show coordVec (G.connectedComponentMk v) (G.connectedComponentMk v) = 1 by simp [coordVec]]
    rw [Finset.sum_eq_single vv]
    · simp [vv]
    · intro x hx hneq
      have hxv : (x : V) ≠ v := by
        intro h
        apply hneq
        exact Subtype.ext h
      simp [hxv]
    · intro hnot
      exact False.elim (hnot (by simp [vv]))
  · have hvnot : v ∉ c.supp := by
      intro hv
      exact hcv ((ConnectedComponent.mem_supp_iff _ _).1 hv).symm
    change (∑ x : c.supp, coordVec v x) = coordVec (G.connectedComponentMk v) c
    rw [show coordVec (G.connectedComponentMk v) c = 0 by simp [coordVec, hcv]]
    refine Finset.sum_eq_zero ?_
    intro x hx
    have hxv : (x : V) ≠ v := by
      intro h
      exact hvnot (h ▸ x.2)
    simp [coordVec, hxv]

theorem componentSumMap_surjective
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Surjective (componentSumMap G) := by
  intro f
  classical
  let : DecidableEq G.ConnectedComponent := Classical.decEq _
  refine ⟨∑ c, f c • coordVec (legacyComponentRoot G c), ?_⟩
  ext c
  simp [componentSumMap_apply_coordVec, connectedComponentMk_legacyComponentRoot, coordVec]

omit [Fintype V] in
/-- Along a walk from `u` to `v` the edge vectors sum to `e_u + e_v`. -/
theorem walk_sum_edgeVec_eq_coordVec_add_coordVec
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) :
    (p.edges.map edgeVec).sum = coordVec u + coordVec v := by
  induction p with
  | nil =>
      simp [coordVec_add_self]
  | @cons u v w h p ih =>
      rw [Walk.edges_cons, List.map_cons, List.sum_cons, ih]
      rw [edgeVec_mk_eq_coordVec_add_coordVec h.ne]
      calc
        coordVec u + coordVec v + (coordVec v + coordVec w)
            = coordVec u + (coordVec v + coordVec v) + coordVec w := by
                abel
        _ = coordVec u + 0 + coordVec w := by
              rw [coordVec_add_self]
        _ = coordVec u + coordVec w := by
              simp

omit [Fintype V] in
theorem list_sum_edgeVec_mem_edgeVecSpan
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : List (Sym2 V))
    (hL : ∀ e ∈ L, e ∈ G.edgeSet) :
    (L.map edgeVec).sum ∈ legacyEdgeVecSpan G := by
  revert hL
  induction L with
  | nil =>
      intro hL
      simp [legacyEdgeVecSpan]
  | cons e L ih =>
      intro hL
      rw [List.map_cons, List.sum_cons]
      refine Submodule.add_mem _ ?_ (ih ?_)
      · exact Submodule.subset_span ⟨⟨e, hL e (by simp)⟩, rfl⟩
      · intro e' he'
        exact hL e' (by simp [he'])

omit [Fintype V] in
theorem coordVec_add_coordVec_mem_edgeVecSpan_of_reachable
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Reachable u v) :
    coordVec u + coordVec v ∈ legacyEdgeVecSpan G := by
  rcases h with ⟨p⟩
  rw [← walk_sum_edgeVec_eq_coordVec_add_coordVec p]
  exact list_sum_edgeVec_mem_edgeVecSpan G p.edges (fun e he => p.edges_subset_edgeSet he)

/-- Every edge vector has coordinate sum zero on each connected component. -/
theorem edgeVecSpan_le_ker_componentSumMap
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    legacyEdgeVecSpan G ≤ LinearMap.ker (componentSumMap G) := by
  classical
  refine Submodule.span_le.2 ?_
  intro z hz
  rcases hz with ⟨e, rfl⟩
  refine LinearMap.mem_ker.2 ?_
  rcases e with ⟨e, he⟩
  rcases Quot.exists_rep e with ⟨uv, rfl⟩
  rcases uv with ⟨u, v⟩
  have huv : u ≠ v := by
    exact fun h => (SimpleGraph.not_isDiag_of_mem_edgeSet _ he) (by simp [Sym2.mk_isDiag_iff, h])
  have hadj : G.Adj u v := G.mem_edgeSet.mp he
  change componentSumMap G (edgeVec s(u, v)) = 0
  rw [edgeVec_mk_eq_coordVec_add_coordVec huv]
  rw [LinearMap.map_add, componentSumMap_apply_coordVec, componentSumMap_apply_coordVec]
  rw [ConnectedComponent.sound hadj.reachable]
  exact coordVec_add_self (G.connectedComponentMk v)

/-- **The rank bound.**  The span of the edge vectors of `G` has dimension at most `|V|` minus the
number of connected components of `G`. -/
theorem finrank_edgeVecSpan_le
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.finrank F2 ↥(legacyEdgeVecSpan G) ≤
      Fintype.card V - Fintype.card G.ConnectedComponent := by
  have hle := edgeVecSpan_le_ker_componentSumMap G
  have hsurj : Function.Surjective (componentSumMap G) := componentSumMap_surjective G
  have htop : LinearMap.range (componentSumMap G) = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact hsurj
  have hsum := LinearMap.finrank_range_add_finrank_ker (K := F2) (componentSumMap G)
  rw [htop, finrank_top, Module.finrank_pi, Module.finrank_pi] at hsum
  have hker :
      Module.finrank F2 ↥(LinearMap.ker (componentSumMap G)) =
        Fintype.card V - Fintype.card G.ConnectedComponent := by
    omega
  exact (Submodule.finrank_mono hle).trans_eq hker

end SimpleGraph

end

end
end UniqueGames
