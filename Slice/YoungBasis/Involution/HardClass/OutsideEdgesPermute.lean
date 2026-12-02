import Slice.YoungBasis.Involution.HardClass.InsideOutsideTransport
import Slice.YoungBasis.Involution.IncidentPermute
import Slice.YoungBasis.Involution.HardClass.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Outside edges are permuted by `transformEdgeSet`

If `π` preserves `I`, then for an edge not contained in `I` the transform `transformEdge I π`
just permutes the endpoints by `π`, without reversing the edge. So `transformEdgeSet I π` acts on
`outsideEdges I E` as the permutation `permuteLabeledEdgeSet π`, and the incidence lemmas for
permuted edge sets in `Slice.YoungBasis.Involution.IncidentPermute` apply. In particular the heads
of the outside `lab`-edges of the transformed set are the image under `π` of those of `E`
(`inVertices_outsideEdges_transformEdgeSet_eq_image`).
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- If `π` preserves `I` and `e` is not contained in `I`, then `transformEdge I π e` is `e` with
its endpoints permuted by `π`. -/
lemma transformEdge_eq_permuteLabeledEdge_of_not_edgeInside
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I) (e : LabeledEdge n)
    (he : ¬ edgeInside (n := n) I e) :
    transformEdge (n := n) I π e = permuteLabeledEdge (n := n) π e := by
  classical
  -- Since `π` preserves `I`, `π e` is not inside `I` either, so no reversal occurs.
  have hπ : ¬ (π e.1.1 ∈ I ∧ π e.1.2 ∈ I) := by
    intro h
    apply he
    exact ⟨(hπI _).2 h.1, (hπI _).2 h.2⟩
  simp [ transformEdge, flipInside, hπ, permuteLabeledEdge]

/-- If `π` preserves `I`, `transformEdgeSet I π` acts on the outside edges as the permutation
`permuteLabeledEdgeSet π`. -/
lemma transformEdgeSet_outsideEdges_eq_permuteLabeledEdgeSet
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) :
    transformEdgeSet (n := n) I π (outsideEdges (n := n) I E) =
      permuteLabeledEdgeSet (n := n) π (outsideEdges (n := n) I E) := by
  classical
  apply Finset.ext
  intro e
  constructor
  · intro he
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π)
      (E := outsideEdges (n := n) I E) (e := e)).1 he with ⟨e', he', rfl⟩
    have heOut : ¬ edgeInside (n := n) I e' :=
      (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e')).1 he' |>.2
    -- Replace `transformEdge` by the plain permutation.
    have hte :
        transformEdge (n := n) I π e' = permuteLabeledEdge (n := n) π e' :=
      transformEdge_eq_permuteLabeledEdge_of_not_edgeInside (n := n) (I := I) (π := π) (hπI := hπI)
        (e := e') heOut
    refine (Finset.mem_image).2 ?_
    refine ⟨e', he', ?_⟩
    simp [hte]
  · intro he
    rcases (Finset.mem_image).1 he with ⟨e', he', rfl⟩
    have heOut : ¬ edgeInside (n := n) I e' :=
      (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e')).1 he' |>.2
    have hte :
        transformEdge (n := n) I π e' = permuteLabeledEdge (n := n) π e' :=
      transformEdge_eq_permuteLabeledEdge_of_not_edgeInside (n := n) (I := I) (π := π) (hπI := hπI)
        (e := e') heOut
    refine (mem_transformEdgeSet_iff (n := n) (I := I) (π := π)
      (E := outsideEdges (n := n) I E) (e := permuteLabeledEdge (n := n) π e')).2 ?_
    refine ⟨e', he', ?_⟩
    simp [hte]

lemma inIncidentLabel_transformEdgeSet_outsideEdges_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    inIncidentLabel (n := n) x (transformEdgeSet (n := n) I π (outsideEdges (n := n) I E)) ↔
      inIncidentLabel (n := n) (π⁻¹ x) (outsideEdges (n := n) I E) := by
  classical
  simp [transformEdgeSet_outsideEdges_eq_permuteLabeledEdgeSet (n := n) (I := I) (π := π) (hπI := hπI)
    (E := E),
    inIncidentLabel_permuteLabeledEdgeSet_iff]

lemma outIncidentLabel_transformEdgeSet_outsideEdges_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    outIncidentLabel (n := n) x (transformEdgeSet (n := n) I π (outsideEdges (n := n) I E)) ↔
      outIncidentLabel (n := n) (π⁻¹ x) (outsideEdges (n := n) I E) := by
  classical
  simp [transformEdgeSet_outsideEdges_eq_permuteLabeledEdgeSet (n := n) (I := I) (π := π) (hπI := hπI)
    (E := E),
    outIncidentLabel_permuteLabeledEdgeSet_iff]

/-! ### Incidence on `outsideEdges` of a transformed edge set -/

lemma inIncidentLabel_outsideEdges_transformEdgeSet_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    inIncidentLabel (n := n) x (outsideEdges (n := n) I (transformEdgeSet (n := n) I π E)) ↔
      inIncidentLabel (n := n) (π⁻¹ x) (outsideEdges (n := n) I E) := by
  classical
  -- Commute `outsideEdges` with the transform, then use the pure-permutation incidence lemma.
  have hout :
      outsideEdges (n := n) I (transformEdgeSet (n := n) I π E) =
        transformEdgeSet (n := n) I π (outsideEdges (n := n) I E) :=
    outsideEdges_transformEdgeSet (n := n) (I := I) (π := π) (hπI := hπI) (E := E)
  simpa [hout] using
    (inIncidentLabel_transformEdgeSet_outsideEdges_iff (n := n) (I := I) (π := π) (hπI := hπI)
      (E := E) (x := x))

lemma outIncidentLabel_outsideEdges_transformEdgeSet_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    outIncidentLabel (n := n) x (outsideEdges (n := n) I (transformEdgeSet (n := n) I π E)) ↔
      outIncidentLabel (n := n) (π⁻¹ x) (outsideEdges (n := n) I E) := by
  classical
  have hout :
      outsideEdges (n := n) I (transformEdgeSet (n := n) I π E) =
        transformEdgeSet (n := n) I π (outsideEdges (n := n) I E) :=
    outsideEdges_transformEdgeSet (n := n) (I := I) (π := π) (hπI := hπI) (E := E)
  simpa [hout] using
    (outIncidentLabel_transformEdgeSet_outsideEdges_iff (n := n) (I := I) (π := π) (hπI := hπI)
      (E := E) (x := x))

/-! ### Vertex-set transport for `outsideEdges` -/

/-- If `π` preserves `I`, the heads of the outside `lab`-edges of `transformEdgeSet I π E` are the
image under `π` of the heads of the outside `lab`-edges of `E`. -/
lemma inVertices_outsideEdges_transformEdgeSet_eq_image
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    inVertices (n := n) (outsideEdges (n := n) I (transformEdgeSet (n := n) I π E)) lab =
      (inVertices (n := n) (outsideEdges (n := n) I E) lab).image π := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    refine Finset.mem_image.mpr ?_
    refine ⟨π⁻¹ x, ?_, by simp⟩
    have hx' :
        inIncidentLabel (n := n) x
            ((outsideEdges (n := n) I (transformEdgeSet (n := n) I π E)).filter fun e => e.2 = lab) := by
      simpa [GraphTerminal.inVertices] using hx
    have hx'' :
        inIncidentLabel (n := n) (π⁻¹ x)
            ((outsideEdges (n := n) I E).filter fun e => e.2 = lab) := by
      -- Commute the label filter and apply the `outsideEdges` incidence lemma.
      have hcomm :
          (outsideEdges (n := n) I (transformEdgeSet (n := n) I π E)).filter (fun e => e.2 = lab) =
            outsideEdges (n := n) I ((transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab)) := by
        simp [GraphTerminal.outsideEdges, Finset.filter_filter,   and_comm]
      have hcomm' :
          (outsideEdges (n := n) I E).filter (fun e => e.2 = lab) =
            outsideEdges (n := n) I (E.filter (fun e => e.2 = lab)) := by
        simp [GraphTerminal.outsideEdges, Finset.filter_filter,   and_comm]
      have hxF :
          inIncidentLabel (n := n) x
              (outsideEdges (n := n) I (transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab))) := by
        have hfilter :
            (transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab) =
              transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab) :=
          transformEdgeSet_filter_label (n := n) (I := I) (π := π) (E := E) (lab := lab)
        simpa [hcomm, hfilter] using hx'
      simpa [hcomm'] using
        (inIncidentLabel_outsideEdges_transformEdgeSet_iff (n := n) (I := I) (π := π) (hπI := hπI)
          (E := E.filter fun e => e.2 = lab) (x := x)).1 hxF
    simpa [GraphTerminal.inVertices] using hx''
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    -- Convert `y ∈ inVertices (outsideEdges I E) lab` to incidence, then push forward.
    have hy' :
        inIncidentLabel (n := n) y ((outsideEdges (n := n) I E).filter fun e => e.2 = lab) := by
      simpa [GraphTerminal.inVertices] using hy
    have hy'' :
        inIncidentLabel (n := n) (π y)
            ((outsideEdges (n := n) I (transformEdgeSet (n := n) I π E)).filter fun e => e.2 = lab) := by
      -- As above, commute filters and use the incidence lemma in the other direction.
      have hcomm :
          (outsideEdges (n := n) I (transformEdgeSet (n := n) I π E)).filter (fun e => e.2 = lab) =
            outsideEdges (n := n) I ((transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab)) := by
        simp [GraphTerminal.outsideEdges, Finset.filter_filter,   and_comm]
      have hcomm' :
          (outsideEdges (n := n) I E).filter (fun e => e.2 = lab) =
            outsideEdges (n := n) I (E.filter (fun e => e.2 = lab)) := by
        simp [GraphTerminal.outsideEdges, Finset.filter_filter,   and_comm]
      have hyF :
          inIncidentLabel (n := n) (π y)
              (outsideEdges (n := n) I (transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab))) := by
        have : inIncidentLabel (n := n) (π⁻¹ (π y))
              (outsideEdges (n := n) I (E.filter fun e => e.2 = lab)) := by
          simpa using (by simpa [hcomm'] using hy')
        have hpush :=
          (inIncidentLabel_outsideEdges_transformEdgeSet_iff (n := n) (I := I) (π := π) (hπI := hπI)
            (E := E.filter fun e => e.2 = lab) (x := (π y))).2
        simpa using hpush this
      have hfilter :
          (transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab) =
            transformEdgeSet (n := n) I π (E.filter fun e => e.2 = lab) :=
        transformEdgeSet_filter_label (n := n) (I := I) (π := π) (E := E) (lab := lab)
      simpa [hcomm, hfilter] using hyF
    simpa [GraphTerminal.inVertices] using hy''


end

end GraphTerminal

end Slice
