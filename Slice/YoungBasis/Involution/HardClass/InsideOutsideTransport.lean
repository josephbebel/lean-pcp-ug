import Slice.YoungBasis.Involution.HardClass.Boundary
import Slice.YoungBasis.Involution.Transform.Graph
open Finset

namespace Slice

open BigOperators

/-!
# Inside and outside edges under `transformEdgeSet`

If `π` preserves `I`, the edge transform `transformEdge I π` does not change whether an edge has
both endpoints in `I` (`edgeInside_transformEdge_iff`). Hence `insideEdges I` and
`outsideEdges I` commute with `transformEdgeSet I π`; they also commute with filtering by label.
These facts let the incoming and outgoing vertex sets of a transformed edge set be computed
separately from its inside and outside edges.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- If `π` preserves `I`, an edge `e` has both endpoints in `I` iff `transformEdge I π e` does. -/
lemma edgeInside_transformEdge_iff
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I) (e : LabeledEdge n) :
    edgeInside (n := n) I (transformEdge (n := n) I π e) ↔ edgeInside (n := n) I e := by
  classical
  -- `transformEdge` applies `π` to endpoints and then flips an edge iff both permuted endpoints are in `I`.
  by_cases h : π e.1.1 ∈ I ∧ π e.1.2 ∈ I
  · have h' : e.1.1 ∈ I ∧ e.1.2 ∈ I := ⟨(hπI _).2 h.1, (hπI _).2 h.2⟩
    simp [edgeInside, transformEdge, flipInside, permuteLabeledEdge, flipLabeledEdge, h, h']
  · have h' : ¬ (e.1.1 ∈ I ∧ e.1.2 ∈ I) := by
      intro hIn
      apply h
      exact ⟨(hπI _).1 hIn.1, (hπI _).1 hIn.2⟩
    simp [edgeInside, transformEdge, flipInside, permuteLabeledEdge,  h, h']

/-- If `π` preserves `I`, the inside edges of `transformEdgeSet I π E` are the transforms of the
inside edges of `E`. -/
lemma insideEdges_transformEdgeSet
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) :
    insideEdges (n := n) I (transformEdgeSet (n := n) I π E) =
      transformEdgeSet (n := n) I π (insideEdges (n := n) I E) := by
  classical
  apply Finset.ext
  intro e
  constructor
  · intro he
    rcases (mem_insideEdges_iff (n := n) (I := I)
      (E := transformEdgeSet (n := n) I π E) (e := e)).1 he with ⟨heT, heIn⟩
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E) (e := e)).1 heT with
      ⟨e', he'E, hte⟩
    -- Show `e'` is inside in the original.
    have he'In : edgeInside (n := n) I e' := by
      have heIn' :
          edgeInside (n := n) I (transformEdge (n := n) I π e') := by
        simpa [hte] using heIn
      exact (edgeInside_transformEdge_iff (n := n) (I := I) (π := π) (hπI := hπI) (e := e')).1 heIn'
    refine (mem_transformEdgeSet_iff (n := n) (I := I) (π := π)
      (E := insideEdges (n := n) I E) (e := e)).2 ?_
    refine ⟨e', ?_, hte⟩
    exact (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e')).2 ⟨he'E, he'In⟩
  · intro he
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π)
      (E := insideEdges (n := n) I E) (e := e)).1 he with ⟨e', heIn, hte⟩
    have he'E : e' ∈ E := (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e')).1 heIn |>.1
    have he'In : edgeInside (n := n) I e' :=
      (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e')).1 heIn |>.2
    -- Show `e` is inside in the transformed set.
    have heInT : edgeInside (n := n) I e := by
      have heIn' :
          edgeInside (n := n) I (transformEdge (n := n) I π e') :=
        (edgeInside_transformEdge_iff (n := n) (I := I) (π := π) (hπI := hπI) (e := e')).2 he'In
      simpa [hte] using heIn'
    refine (mem_insideEdges_iff (n := n) (I := I)
      (E := transformEdgeSet (n := n) I π E) (e := e)).2 ?_
    refine ⟨?_, heInT⟩
    exact (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E) (e := e)).2
      ⟨e', he'E, hte⟩

/-- If `π` preserves `I`, the outside edges of `transformEdgeSet I π E` are the transforms of the
outside edges of `E`. -/
lemma outsideEdges_transformEdgeSet
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) :
    outsideEdges (n := n) I (transformEdgeSet (n := n) I π E) =
      transformEdgeSet (n := n) I π (outsideEdges (n := n) I E) := by
  classical
  apply Finset.ext
  intro e
  constructor
  · intro he
    rcases (mem_outsideEdges_iff (n := n) (I := I)
      (E := transformEdgeSet (n := n) I π E) (e := e)).1 he with ⟨heT, heOut⟩
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E) (e := e)).1 heT with
      ⟨e', he'E, hte⟩
    have he'Out : ¬ edgeInside (n := n) I e' := by
      intro he'In
      have heIn' :
          edgeInside (n := n) I (transformEdge (n := n) I π e') :=
        (edgeInside_transformEdge_iff (n := n) (I := I) (π := π) (hπI := hπI) (e := e')).2 he'In
      exact heOut (by simpa [hte] using heIn')
    refine (mem_transformEdgeSet_iff (n := n) (I := I) (π := π)
      (E := outsideEdges (n := n) I E) (e := e)).2 ?_
    refine ⟨e', ?_, hte⟩
    exact (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e')).2 ⟨he'E, he'Out⟩
  · intro he
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π)
      (E := outsideEdges (n := n) I E) (e := e)).1 he with ⟨e', heOut, hte⟩
    have he'E : e' ∈ E := (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e')).1 heOut |>.1
    have he'Out : ¬ edgeInside (n := n) I e' :=
      (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e')).1 heOut |>.2
    have heOutT : ¬ edgeInside (n := n) I e := by
      intro heIn
      have : edgeInside (n := n) I (transformEdge (n := n) I π e') := by
        simpa [hte] using heIn
      have he'In :
          edgeInside (n := n) I e' :=
        (edgeInside_transformEdge_iff (n := n) (I := I) (π := π) (hπI := hπI) (e := e')).1 this
      exact he'Out he'In
    refine (mem_outsideEdges_iff (n := n) (I := I)
      (E := transformEdgeSet (n := n) I π E) (e := e)).2 ?_
    refine ⟨?_, heOutT⟩
    exact (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E) (e := e)).2
      ⟨e', he'E, hte⟩

/-! ### Interaction with label filtering -/

omit [DecidableEq (Fin n)] in
lemma insideEdges_filter_label
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    insideEdges (n := n) I (E.filter fun e => e.2 = lab) =
      (insideEdges (n := n) I E).filter (fun e => e.2 = lab) := by
  classical
  apply Finset.ext
  intro e
  -- Unfolding `edgeInside` leaves a `Finset.filter` whose `DecidablePred`
  -- instance does not match `Finset.mem_filter`; keep it folded and finish by `tauto`.
  simp only [insideEdges, Finset.mem_filter]
  tauto

lemma outsideEdges_filter_label
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    outsideEdges (n := n) I (E.filter fun e => e.2 = lab) =
      (outsideEdges (n := n) I E).filter (fun e => e.2 = lab) := by
  classical
  apply Finset.ext
  intro e
  simp [outsideEdges, edgeInside,  and_assoc, and_comm]

end

end GraphTerminal

end Slice
