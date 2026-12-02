import Slice.YoungBasis.Involution.GraphTerminal.InvarianceInDegOne
import Slice.YoungBasis.Involution.Transform.Incidence
import Slice.YoungBasis.Involution.Transform.Label
open Finset

namespace Slice

open BigOperators

/-!
# Incoming-vertex sets of hard quadratic product graphs

The "hard" class of quadratic-product graphs for the interval-reversal involution on labelled
edge sets.

The extra invariant needed for the involution is that the interval-reversal transform keeps us
inside the class of quadratic-product graphs *with the same fixed right sides* (`B₁,B₂`). For a
labelled edge set this amounts to controlling, for each label, the set of vertices that are heads
of edges with that label.

This file defines this incoming-vertex set `inVertices E lab` and proves that it is transported by
`π⁻¹` at vertices outside the flipped interval `I`.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### Incoming-vertex sets per label -/

/-- The vertices that are the head of some edge of `E` labelled `lab`. -/
noncomputable def inVertices (E : Finset (LabeledEdge n)) (lab : EdgeLabel) : Finset (Fin n) :=
  (Finset.univ.filter fun x =>
    inIncidentLabel (n := n) x (E.filter fun e => e.2 = lab))

omit [DecidableEq (Fin n)] in
lemma mem_inVertices_iff {E : Finset (LabeledEdge n)} {lab : EdgeLabel} {x : Fin n} :
    x ∈ inVertices (n := n) E lab ↔ inIncidentLabel (n := n) x (E.filter fun e => e.2 = lab) := by
  classical
  simp [inVertices]

omit [DecidableEq (Fin n)] in
lemma inVertices_firstEdges (E : Finset (LabeledEdge n)) :
    inVertices (n := n) E EdgeLabel.first =
      (Finset.univ.filter fun x => inIncidentLabel (n := n) x (firstEdges (n := n) E)) := by
  classical
  apply Finset.ext
  intro x
  -- `simp` does not discharge `x ∈ Finset.univ.filter p ↔ p x` here;
  -- go through `mem_inVertices_iff`/`Finset.mem_filter` explicitly.
  rw [mem_inVertices_iff, Finset.mem_filter]
  simp [firstEdges]

omit [DecidableEq (Fin n)] in
lemma inVertices_secondEdges (E : Finset (LabeledEdge n)) :
    inVertices (n := n) E EdgeLabel.second =
      (Finset.univ.filter fun x => inIncidentLabel (n := n) x (secondEdges (n := n) E)) := by
  classical
  apply Finset.ext
  intro x
  -- `simp` does not discharge `x ∈ Finset.univ.filter p ↔ p x` here;
  -- go through `mem_inVertices_iff`/`Finset.mem_filter` explicitly.
  rw [mem_inVertices_iff, Finset.mem_filter]
  simp [secondEdges]

/-! ### Transport under `transformEdgeSet` away from the flipped interval -/

lemma inIncidentLabel_filter_transformEdgeSet_of_not_mem
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) {x : Fin n} (hx : x ∉ I) :
    inIncidentLabel (n := n) x
        ((transformEdgeSet (n := n) I π E).filter fun e => e.2 = lab) ↔
      inIncidentLabel (n := n) (π⁻¹ x) (E.filter fun e => e.2 = lab) := by
  classical
  -- Push the filter through the transform, then use the “outside `I`” incidence lemma.
  have hfilter :
      (transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab) =
        transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab) :=
    transformEdgeSet_filter_label (n := n) (I := I) (π := π) (E := E) (lab := lab)
  -- Now apply the lemma to the filtered edge set.
  simpa [hfilter] using
    (inIncidentLabel_transformEdgeSet_of_not_mem (n := n) (I := I) (π := π)
      (E := (E.filter fun e => e.2 = lab)) (x := x) hx)

/-- Outside the flipped interval `I`, `x` is an incoming vertex of label `lab` after the transform
exactly when `π⁻¹ x` is one before it. -/
lemma mem_inVertices_transformEdgeSet_of_not_mem
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) {x : Fin n} (hx : x ∉ I) :
    x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) lab ↔
      (π⁻¹ x) ∈ inVertices (n := n) E lab := by
  classical
  -- Unfold `inVertices` and apply the previous incidence-transport lemma.
  simp [inVertices, inIncidentLabel_filter_transformEdgeSet_of_not_mem (n := n)
    (I := I) (π := π) (E := E) (lab := lab) hx]

end

end GraphTerminal

end Slice
