import Slice.YoungBasis.Involution.HardClass.InVerticesFormula
import Slice.YoungBasis.Involution.HardClass.InsideEdgesFlip
open Finset

namespace Slice

open BigOperators

/-!
# Dropping the outside-edges contribution

The general formula (`inVertices_transformEdgeSet_eq_image_union`)

`inVertices (transformEdgeSet I π E) lab = ((inVertices (outsideEdges I E) lab) ∪
  (outVertices (insideEdges I E) lab)).image π`

simplifies when no vertex of `I` is the head of an edge of `outsideEdges I E`: inside `I`, the
heads of the transformed `lab`-edges are then the image under `π` of the tails of the inside
`lab`-edges. The hypothesis is the "endpoint attachment points to a larger vertex" condition in
the proof of Theorem 3.1 of Filmus, *Orthogonal basis for functions over a slice of the Boolean
hypercube*: crossing edges always leave the interval, so they contribute no heads inside it.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- If `π` preserves `I` and `π⁻¹ x` is not the head of an outside `lab`-edge, then `x` is the
head of a `lab`-edge of `transformEdgeSet I π E` iff `π⁻¹ x` is the tail of an inside
`lab`-edge. -/
lemma mem_inVertices_transformEdgeSet_of_not_inIncidentLabel_outsideEdges
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) (x : Fin n)
    (hno : ¬ inIncidentLabel (n := n) (π⁻¹ x)
        (outsideEdges (n := n) I (E.filter fun e => e.2 = lab))) :
    x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) lab ↔
      outIncidentLabel (n := n) (π⁻¹ x)
        (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
  classical
  have hmem :
      x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) lab ↔
        inIncidentLabel (n := n) (π⁻¹ x)
            (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) ∨
          outIncidentLabel (n := n) (π⁻¹ x)
            (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
    simpa [GraphTerminal.inVertices] using
      (mem_inVertices_transformEdgeSet_iff (n := n) (I := I) (π := π) (hπI := hπI)
        (E := E) (lab := lab) (x := x))
  -- Drop the `outsideEdges` disjunct using `hno`.
  constructor
  · intro hx
    have hx' := (hmem.mp hx)
    exact hx'.resolve_left hno
  · intro hx
    exact hmem.mpr (Or.inr hx)

/-- If `π` preserves `I` and no vertex of `I` is the head of an outside `lab`-edge, then the heads
of the `lab`-edges of `transformEdgeSet I π E` that lie in `I` are exactly the elements of `I` in
the image under `π` of the tails of the inside `lab`-edges. -/
lemma inVertices_transformEdgeSet_eq_image_outVertices_insideEdges_of_noIncomingOutside
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel)
    (hno : ∀ x : Fin n,
      x ∈ I →
        ¬ inIncidentLabel (n := n) x (outsideEdges (n := n) I (E.filter fun e => e.2 = lab))) :
    (inVertices (n := n) (transformEdgeSet (n := n) I π E) lab).filter (fun x => x ∈ I) =
      ((outVertices (n := n) (insideEdges (n := n) I E) lab).image π).filter (fun x => x ∈ I) := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hxI : x ∈ I := (Finset.mem_filter.mp hx).2
    have hx' : x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) lab :=
      (Finset.mem_filter.mp hx).1
    have hno' :
        ¬ inIncidentLabel (n := n) (π⁻¹ x)
            (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
      have hxI' : (π⁻¹ x) ∈ I := by
        have : π (π⁻¹ x) ∈ I := by simpa using hxI
        exact (hπI _).2 this
      exact hno (π⁻¹ x) hxI'
    have hxOut :
        outIncidentLabel (n := n) (π⁻¹ x)
            (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
      exact (mem_inVertices_transformEdgeSet_of_not_inIncidentLabel_outsideEdges (n := n)
        (I := I) (π := π) (hπI := hπI) (E := E) (lab := lab) (x := x) hno').1 hx'
    have hxOut' :
        (π⁻¹ x) ∈ outVertices (n := n) (insideEdges (n := n) I E) lab := by
      -- `insideEdges` commutes with the label filter.
      have : outIncidentLabel (n := n) (π⁻¹ x)
          ((insideEdges (n := n) I E).filter fun e => e.2 = lab) := by
        simpa [insideEdges_filter_label] using hxOut
      simpa [GraphTerminal.outVertices] using this
    refine Finset.mem_filter.mpr ?_
    refine ⟨?_, hxI⟩
    refine Finset.mem_image.mpr ?_
    exact ⟨π⁻¹ x, hxOut', by simp⟩
  · intro hx
    have hxI : x ∈ I := (Finset.mem_filter.mp hx).2
    rcases (Finset.mem_filter.mp hx).1 with hxImg
    rcases Finset.mem_image.mp hxImg with ⟨y, hyOut, rfl⟩
    -- `π y ∈ I`, hence `y ∈ I`.
    have hyI : y ∈ I := (hπI y).2 hxI
    have hyOutInc :
        outIncidentLabel (n := n) y ((insideEdges (n := n) I E).filter fun e => e.2 = lab) := by
      simpa [GraphTerminal.outVertices] using hyOut
    have hyOutInc' :
        outIncidentLabel (n := n) y (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
      simpa [insideEdges_filter_label] using hyOutInc
    have hno' :
        ¬ inIncidentLabel (n := n) y (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) :=
      hno y hyI
    have hmem :
        (π y) ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) lab := by
      exact (mem_inVertices_transformEdgeSet_of_not_inIncidentLabel_outsideEdges (n := n)
        (I := I) (π := π) (hπI := hπI) (E := E) (lab := lab) (x := (π y))
        (by simpa using hno')).2 (by simpa using hyOutInc')
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    simpa using hxI

end

end GraphTerminal

end Slice
