import Slice.YoungBasis.Involution.HardClass.Boundary
open Finset

namespace Slice

open BigOperators

/-!
# Vertex-set decompositions under `transformEdgeSet`

Incoming/outgoing vertex-set decompositions for `transformEdgeSet`.

These lemmas turn the pointwise incidence decompositions of
`Slice.YoungBasis.Involution.HardClass.Boundary` into finset identities for the
sets of vertices which have an incoming/outgoing edge of a given label.

For the invariance step in the proof of Theorem 3.1 of Filmus, *Orthogonal basis for functions over
a slice of the Boolean hypercube*: to show the `B`-sides are preserved by interval reversal, it
suffices to show that the two contributions (`outsideEdges` incoming and `insideEdges` outgoing) are
stable under the specific terminal interval transform.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### Outgoing-vertex sets per label -/

/-- The vertices that are the tail of some edge of `E` labelled `lab`. -/
noncomputable def outVertices (E : Finset (LabeledEdge n)) (lab : EdgeLabel) : Finset (Fin n) :=
  (Finset.univ.filter fun x =>
    outIncidentLabel (n := n) x (E.filter fun e => e.2 = lab))

omit [DecidableEq (Fin n)] in
lemma mem_outVertices_iff {E : Finset (LabeledEdge n)} {lab : EdgeLabel} {x : Fin n} :
    x ∈ outVertices (n := n) E lab ↔ outIncidentLabel (n := n) x (E.filter fun e => e.2 = lab) := by
  classical
  simp [outVertices]

/-! ### Decomposition for `inVertices` -/

lemma mem_inVertices_transformEdgeSet_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) (x : Fin n) :
    x ∈ inVertices (n := n) (transformEdgeSet (n := n) I π E) lab ↔
      inIncidentLabel (n := n) (π⁻¹ x)
          (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) ∨
        outIncidentLabel (n := n) (π⁻¹ x)
          (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
  classical
  -- Push the label filter through the transform.
  have hfilter :
      (transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab) =
        transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab) :=
    transformEdgeSet_filter_label (n := n) (I := I) (π := π) (E := E) (lab := lab)
  -- Now apply the pointwise incidence decomposition to the filtered edge set.
  simp [ inVertices, hfilter,
    inIncidentLabel_transformEdgeSet_iff_inOutside_or_outInside (n := n)
      (I := I) (π := π) (hπI := hπI) (E := (E.filter fun e => e.2 = lab)) (x := x)]

/-- If `π` preserves `I`, the incoming vertices of label `lab` after the transform are the image
under `π` of the vertices that are heads of `lab`-edges not inside `I` or tails of `lab`-edges
inside `I`. -/
lemma inVertices_transformEdgeSet_eq_image
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    inVertices (n := n) (transformEdgeSet (n := n) I π E) lab =
      ((Finset.univ.filter fun x =>
          inIncidentLabel (n := n) x (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) ∨
            outIncidentLabel (n := n) x (insideEdges (n := n) I (E.filter fun e => e.2 = lab)))
        ).image π := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hx' :
        inIncidentLabel (n := n) (π⁻¹ x)
            (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) ∨
          outIncidentLabel (n := n) (π⁻¹ x)
            (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) :=
      (mem_inVertices_transformEdgeSet_iff (n := n) (I := I) (π := π) (hπI := hπI)
        (E := E) (lab := lab) (x := x)).1 hx
    refine Finset.mem_image.2 ?_
    refine ⟨π⁻¹ x, ?_, by simp⟩
    simpa using hx'
  · intro hx
    rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
    have hy' :
        inIncidentLabel (n := n) (π⁻¹ (π y))
            (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) ∨
          outIncidentLabel (n := n) (π⁻¹ (π y))
            (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
      simpa using hy
    exact (mem_inVertices_transformEdgeSet_iff (n := n) (I := I) (π := π) (hπI := hπI)
      (E := E) (lab := lab) (x := (π y))).2 (by simpa using hy')

/-! ### Decomposition for `outVertices` -/

lemma mem_outVertices_transformEdgeSet_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) (x : Fin n) :
    x ∈ outVertices (n := n) (transformEdgeSet (n := n) I π E) lab ↔
      outIncidentLabel (n := n) (π⁻¹ x)
          (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) ∨
        inIncidentLabel (n := n) (π⁻¹ x)
          (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
  classical
  have hfilter :
      (transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab) =
        transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab) :=
    transformEdgeSet_filter_label (n := n) (I := I) (π := π) (E := E) (lab := lab)
  simp [ outVertices, hfilter,
    outIncidentLabel_transformEdgeSet_iff_outOutside_or_inInside (n := n)
      (I := I) (π := π) (hπI := hπI) (E := (E.filter fun e => e.2 = lab)) (x := x)]

/-- If `π` preserves `I`, the outgoing vertices of label `lab` after the transform are the image
under `π` of the vertices that are tails of `lab`-edges not inside `I` or heads of `lab`-edges
inside `I`. -/
lemma outVertices_transformEdgeSet_eq_image
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    outVertices (n := n) (transformEdgeSet (n := n) I π E) lab =
      ((Finset.univ.filter fun x =>
          outIncidentLabel (n := n) x (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) ∨
            inIncidentLabel (n := n) x (insideEdges (n := n) I (E.filter fun e => e.2 = lab)))
        ).image π := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hx' :
        outIncidentLabel (n := n) (π⁻¹ x)
            (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) ∨
          inIncidentLabel (n := n) (π⁻¹ x)
            (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) :=
      (mem_outVertices_transformEdgeSet_iff (n := n) (I := I) (π := π) (hπI := hπI)
        (E := E) (lab := lab) (x := x)).1 hx
    refine Finset.mem_image.2 ?_
    refine ⟨π⁻¹ x, ?_, by simp⟩
    simpa using hx'
  · intro hx
    rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
    have hy' :
        outIncidentLabel (n := n) (π⁻¹ (π y))
            (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) ∨
          inIncidentLabel (n := n) (π⁻¹ (π y))
            (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
      simpa using hy
    exact (mem_outVertices_transformEdgeSet_iff (n := n) (I := I) (π := π) (hπI := hπI)
      (E := E) (lab := lab) (x := (π y))).2 (by simpa using hy')

end

end GraphTerminal

end Slice
