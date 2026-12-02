import Slice.YoungBasis.QuadraticGraph.SimpleGraph
open Finset

namespace Slice

open BigOperators

/-!
# Connected-component finsets

The connected component of a vertex in a simple graph on `Fin n`, as a finset: the vertices
reachable from it. Filtering `Finset.univ` by reachability avoids quotient types.
-/

section Components

variable {n : ℕ} [DecidableEq (Fin n)]

-- `G.Reachable` carries no `Decidable` instance for a bare `SimpleGraph`, so the filter below
-- needs classical decidability.  Keep the `open scoped Classical` confined to this declaration.
open scoped Classical in
/-- The connected component of `v` in `G`, as the finset of vertices reachable from `v`. -/
noncomputable def componentFinset (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter fun x => G.Reachable v x)

lemma mem_componentFinset_iff {G : SimpleGraph (Fin n)} {v x : Fin n} :
    x ∈ componentFinset (n := n) G v ↔ G.Reachable v x := by
  classical
  simp [componentFinset]

lemma mem_componentFinset_self {G : SimpleGraph (Fin n)} {v : Fin n} :
    v ∈ componentFinset (n := n) G v := by
  classical
  simp [mem_componentFinset_iff]

lemma componentFinset_eq_of_reachable {G : SimpleGraph (Fin n)} {v w : Fin n}
    (hvw : G.Reachable v w) :
    componentFinset (n := n) G v = componentFinset (n := n) G w := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hvx : G.Reachable v x := (mem_componentFinset_iff (n := n) (G := G) (v := v) (x := x)).1 hx
    have hwx : G.Reachable w x := hvw.symm.trans hvx
    exact (mem_componentFinset_iff (n := n) (G := G) (v := w) (x := x)).2 hwx
  · intro hx
    have hwx : G.Reachable w x := (mem_componentFinset_iff (n := n) (G := G) (v := w) (x := x)).1 hx
    have hvx : G.Reachable v x := hvw.trans hwx
    exact (mem_componentFinset_iff (n := n) (G := G) (v := v) (x := x)).2 hvx

end Components

end Slice
