import Slice.YoungBasis.Involution.GraphTerminal.Invariance
import Slice.YoungBasis.Involution.Transform.Incidence
import Slice.YoungBasis.Involution.Transform.Label
open Finset

namespace Slice

open BigOperators

/-!
# In-degree-one transport outside the flipped interval

The edge transform `transformEdgeSet I π` permutes the vertices by `π` and then reverses the
edges lying inside `I`. It preserves edge labels, so it commutes with `firstEdges` and
`secondEdges`. For a vertex `x ∉ I` no reversed edge has `x` as an endpoint, so the transform acts
at `x` as the relabelling by `π`: `x` is an in-degree-one vertex of the transformed edge set iff
`π⁻¹ x` is one of `E` (`inDegOneVertex_transformEdgeSet_of_not_mem`). In particular, an
in-degree-one vertex outside `I` survives the transform when `π` preserves `I`.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

lemma firstEdges_transformEdgeSet
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (E : Finset (LabeledEdge n)) :
    firstEdges (n := n) (transformEdgeSet (n := n) I π E) =
      transformEdgeSet (n := n) I π (firstEdges (n := n) E) := by
  classical
  -- `firstEdges` is `filter (label = first)`, and `transformEdgeSet` preserves labels.
  simpa [firstEdges] using
    (transformEdgeSet_filter_label (n := n) (I := I) (π := π) (E := E) (lab := EdgeLabel.first))

lemma secondEdges_transformEdgeSet
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n)) (E : Finset (LabeledEdge n)) :
    secondEdges (n := n) (transformEdgeSet (n := n) I π E) =
      transformEdgeSet (n := n) I π (secondEdges (n := n) E) := by
  classical
  simpa [secondEdges] using
    (transformEdgeSet_filter_label (n := n) (I := I) (π := π) (E := E) (lab := EdgeLabel.second))

/-- For `x ∉ I`, `x` is an in-degree-one vertex of `transformEdgeSet I π E` iff `π⁻¹ x` is an
in-degree-one vertex of `E`. -/
lemma inDegOneVertex_transformEdgeSet_of_not_mem
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) (x : Fin n) (hx : x ∉ I) :
    inDegOneVertex (n := n) (transformEdgeSet (n := n) I π E) x ↔
      inDegOneVertex (n := n) E (π⁻¹ x) := by
  classical
  -- Outside `I`, rewrite `inIncidentLabel` for each label using
  -- `inIncidentLabel_transformEdgeSet_of_not_mem`.
  have h1 :
      inIncidentLabel (n := n) x (firstEdges (n := n) (transformEdgeSet (n := n) I π E)) ↔
        inIncidentLabel (n := n) (π⁻¹ x) (firstEdges (n := n) E) := by
    simp [firstEdges_transformEdgeSet (n := n) (I := I) (π := π) (E := E),
      inIncidentLabel_transformEdgeSet_of_not_mem (n := n) (I := I) (π := π) (E := firstEdges (n := n) E) (x := x) hx]
  have h2 :
      inIncidentLabel (n := n) x (secondEdges (n := n) (transformEdgeSet (n := n) I π E)) ↔
        inIncidentLabel (n := n) (π⁻¹ x) (secondEdges (n := n) E) := by
    simp [secondEdges_transformEdgeSet (n := n) (I := I) (π := π) (E := E),
      inIncidentLabel_transformEdgeSet_of_not_mem (n := n) (I := I) (π := π) (E := secondEdges (n := n) E) (x := x) hx]
  dsimp [inDegOneVertex, inDegOne]
  simp [h1, h2]

/-- If `π` preserves `I` and `E` has an in-degree-one vertex outside `I`, then
`transformEdgeSet I π E` has an in-degree-one vertex. -/
lemma inDegOneVertices_nonempty_transformEdgeSet_of_exists_not_mem
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n))
    (hπI : ∀ y, y ∈ I ↔ π y ∈ I)
    (x : Fin n)
    (hx : x ∈ inDegOneVertices (n := n) E)
    (hxI : x ∉ I) :
    (inDegOneVertices (n := n) (transformEdgeSet (n := n) I π E)).Nonempty := by
  classical
  refine ⟨π x, ?_⟩
  have hxI' : (π x) ∉ I := by
    intro hxπ
    apply hxI
    exact (hπI x).2 hxπ
  -- Use the pointwise transport lemma outside `I`.
  have :
      inDegOneVertex (n := n) (transformEdgeSet (n := n) I π E) (π x) ↔
        inDegOneVertex (n := n) E (π⁻¹ (π x)) :=
    inDegOneVertex_transformEdgeSet_of_not_mem (n := n) (I := I) (π := π) (E := E) (x := π x) hxI'
  have hx' : inDegOneVertex (n := n) E (π⁻¹ (π x)) := by
    simpa [mem_inDegOneVertices_iff (n := n) (E := E)] using hx
  have : inDegOneVertex (n := n) (transformEdgeSet (n := n) I π E) (π x) := by
    simpa using (this.2 (by simpa using hx'))
  simpa [mem_inDegOneVertices_iff (n := n) (E := transformEdgeSet (n := n) I π E)] using this

end

end GraphTerminal

end Slice
