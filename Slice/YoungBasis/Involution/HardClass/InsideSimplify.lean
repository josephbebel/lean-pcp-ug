import Slice.YoungBasis.Involution.HardClass.InVerticesFormula
import Slice.YoungBasis.Involution.HardClass.InsideNoOutside
open Finset

namespace Slice

open BigOperators

/-!
# Vertex sets at interior vertices

The label-wise form of `Slice.YoungBasis.Involution.HardClass.InsideNoOutside`: if `π` preserves
`I`, `x ∈ I`, and every neighbour of `π⁻¹ x` lies in `I`, then `x` is a head of a `lab`-edge of
`transformEdgeSet I π E` iff `π⁻¹ x` is a tail of a `lab`-edge of `insideEdges I E`, and
symmetrically for tails. At such vertices the outside edges make no contribution.
-/

namespace GraphTerminal

section

variable {n : ℕ}

open scoped Classical

/-! ### Neighbor monotonicity for `quadGraph` -/

lemma neighborsFinset_quadGraph_subset_of_subset {E E' : Finset (LabeledEdge n)} {x : Fin n}
    (hE : E' ⊆ E) :
    neighborsFinset (n := n) (quadGraph (n := n) E') x ⊆
      neighborsFinset (n := n) (quadGraph (n := n) E) x := by
  classical
  intro y hy
  have hyAdj : (quadGraph (n := n) E').Adj x y :=
    (mem_neighborsFinset_iff (n := n) (G := quadGraph (n := n) E') (x := x) (y := y)).1 hy
  have hyAdj' : (quadGraph (n := n) E).Adj x y := by
    refine ⟨hyAdj.1, ?_⟩
    rcases hyAdj.2 with ⟨e, heE', hxy⟩
    exact ⟨e, hE heE', hxy⟩
  exact (mem_neighborsFinset_iff (n := n) (G := quadGraph (n := n) E) (x := x) (y := y)).2 hyAdj'

/-! ### `inVertices/outVertices` under `transformEdgeSet` at interior vertices -/

/-- If `π` preserves `I`, `x ∈ I`, and all neighbours of `π⁻¹ x` lie in `I`, then `x` is the head
of a `lab`-edge of `transformEdgeSet I π E` iff `π⁻¹ x` is the tail of an inside `lab`-edge of
`E`. -/
lemma mem_inVertices_transformEdgeSet_of_neighbors_subset
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) {x : Fin n}
    (hxI : x ∈ I)
    (hneigh : neighborsFinset (n := n) (quadGraph (n := n) E) (π⁻¹ x) ⊆ I) :
    x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) lab ↔
      outIncidentLabel (n := n) (π⁻¹ x)
        (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
  classical
  -- Reduce to `inIncidentLabel` on the label-filtered edge set.
  have hfilter :
      (transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab) =
        transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab) :=
    transformEdgeSet_filter_label (n := n) (I := I) (π := π) (E := E) (lab := lab)
  have hneigh' :
      neighborsFinset (n := n)
          (quadGraph (n := n) (E.filter fun e => e.2 = lab)) (π⁻¹ x) ⊆ I := by
    -- Filtering edges can only remove neighbors.
    have hsub : (E.filter fun e => e.2 = lab) ⊆ E := by
      intro e he
      exact (Finset.mem_filter.mp he).1
    exact subset_trans
      (neighborsFinset_quadGraph_subset_of_subset (n := n) (E := E) (E' := E.filter fun e => e.2 = lab)
        (x := π⁻¹ x) hsub)
      hneigh
  -- The incidence simplification `inIncidentLabel_transformEdgeSet_of_neighbors_subset`.
  have hinc :
      inIncidentLabel (n := n) x
          (transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab)) ↔
        outIncidentLabel (n := n) (π⁻¹ x)
          (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) :=
    inIncidentLabel_transformEdgeSet_of_neighbors_subset (n := n) (I := I) (π := π) (hπI := hπI)
      (E := (E.filter fun e => e.2 = lab)) (x := x) hxI hneigh'
  simp [GraphTerminal.inVertices,  hfilter, hinc]

/-- If `π` preserves `I`, `x ∈ I`, and all neighbours of `π⁻¹ x` lie in `I`, then `x` is the tail
of a `lab`-edge of `transformEdgeSet I π E` iff `π⁻¹ x` is the head of an inside `lab`-edge of
`E`. -/
lemma mem_outVertices_transformEdgeSet_of_neighbors_subset
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) {x : Fin n}
    (hxI : x ∈ I)
    (hneigh : neighborsFinset (n := n) (quadGraph (n := n) E) (π⁻¹ x) ⊆ I) :
    x ∈ outVertices (n := n) (transformEdgeSet (n := n) I π E) lab ↔
      inIncidentLabel (n := n) (π⁻¹ x)
        (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
  classical
  have hfilter :
      (transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab) =
        transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab) :=
    transformEdgeSet_filter_label (n := n) (I := I) (π := π) (E := E) (lab := lab)
  have hneigh' :
      neighborsFinset (n := n)
          (quadGraph (n := n) (E.filter fun e => e.2 = lab)) (π⁻¹ x) ⊆ I := by
    have hsub : (E.filter fun e => e.2 = lab) ⊆ E := by
      intro e he
      exact (Finset.mem_filter.mp he).1
    exact subset_trans
      (neighborsFinset_quadGraph_subset_of_subset (n := n) (E := E) (E' := E.filter fun e => e.2 = lab)
        (x := π⁻¹ x) hsub)
      hneigh
  have hout :
      outIncidentLabel (n := n) x
          (transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab)) ↔
        inIncidentLabel (n := n) (π⁻¹ x)
          (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) :=
    outIncidentLabel_transformEdgeSet_of_neighbors_subset (n := n) (I := I) (π := π) (hπI := hπI)
      (E := (E.filter fun e => e.2 = lab)) (x := x) hxI hneigh'
  simp [GraphTerminal.outVertices,  hfilter, hout]

end

end GraphTerminal

end Slice
