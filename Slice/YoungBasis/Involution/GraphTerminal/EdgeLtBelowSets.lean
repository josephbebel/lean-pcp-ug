import Slice.YoungBasis.Involution.GraphTerminal.BoundaryGt
import Slice.YoungBasis.QuadraticGraph.Labels
import Slice.YoungBasis.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Edge orientation for `belowSets` edge sets

If `A ∈ belowSets B`, every labelled edge of the matching `A → B` points from a smaller to a
larger vertex (`EdgeLt`), since `A < B` componentwise in sorted order.

Combined with `BoundaryGt` for the terminal interval, this shows that no vertex of the terminal
interval is the head of an edge not contained in the interval: such an edge joins a vertex of the
interval to a larger vertex outside it, so it can only point outwards.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- If `A ∈ belowSets B`, every edge of the labelled matching `labeledEdgeSet A B _ lab` points
from a smaller to a larger vertex. -/
lemma edgeLt_labeledEdgeSet_of_mem_belowSets
    {A B : Finset (Fin n)} (hA : A ∈ YoungBasis.belowSets (n := n) B)
    (lab : EdgeLabel) :
    EdgeLt (n := n) (labeledEdgeSet (n := n) A B (YoungBasis.mem_belowSets_card_eq (n := n) (A := A) (B := B) hA) lab) := by
  classical
  intro e he
  -- The edge is the `i`-th matched pair `(a_i, b_i)` (in increasing order).
  rcases (mem_labeledEdgeSet_iff (n := n) (A := A) (B := B)
      (hcard := YoungBasis.mem_belowSets_card_eq (n := n) (A := A) (B := B) hA) lab).1 he with
    ⟨i, rfl⟩
  -- Membership in `belowSets` is `ComponentwiseLT A B`, the inequality on sorted elements.
  have hComp : ComponentwiseLT A B :=
    (YoungBasis.mem_belowSets_iff (n := n) A B).1 hA
  have hcard' : A.card = B.card :=
    YoungBasis.mem_belowSets_card_eq (n := n) (A := A) (B := B) hA
  have hsorted' :
      sortedEltLT A B hcard' i = true :=
    YoungBasis.componentwiseLT_sortedEltLT (n := n) (A := A) (B := B) hComp i
  have hlt :
      A.orderEmbOfFin rfl i < B.orderEmbOfFin hcard'.symm i := by
    simpa [sortedEltLT, Finset.orderEmbOfFin_apply, Fin.getElem_fin] using hsorted'
  simpa using hlt

end

end GraphTerminal

end Slice

