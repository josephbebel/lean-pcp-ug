import Slice.YoungBasis.Involution.HardClass.Boundary
import Slice.YoungBasis.Involution.HardClass.InsideOutsideTransport
import Slice.YoungBasis.Involution.GraphTerminal.Recursion
open Finset

namespace Slice

open BigOperators

/-!
# No outside incidence at interior vertices

If a vertex `x ∈ I` has no neighbour outside `I` in `quadGraph E`, then it is neither the head
nor the tail of an edge of `outsideEdges I E`. At such vertices the decomposition of incidence
under `transformEdgeSet I π` (`inIncidentLabel_transformEdgeSet_iff_inOutside_or_outInside`)
reduces to its `insideEdges` part: `x` is a head of the transformed edge set iff `π⁻¹ x` is a
tail of an inside edge, and vice versa. This is one of the local facts used to show that the
interval-reversal transform keeps the right sides `B₁, B₂` of a quadratic product fixed.
-/

namespace GraphTerminal

section

variable {n : ℕ}

open scoped Classical

/-! ### From outside incidence to an outside neighbor -/

lemma exists_adjacent_not_mem_of_inIncidentLabel_outsideEdges
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) {x : Fin n}
    (hxI : x ∈ I)
    (hx : inIncidentLabel (n := n) x (outsideEdges (n := n) I E)) :
    ∃ y : Fin n, adjacentIn (n := n) x y E ∧ y ∉ I := by
  classical
  rcases hx with ⟨e, heOut, heTgt⟩
  rcases (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heOut with ⟨heE, hnotIn⟩
  -- The edge targets `x`; let `y` be its source.
  let y : Fin n := e.1.1
  have hyAdj : adjacentIn (n := n) x y E := by
    refine ⟨e, heE, ?_⟩
    right
    exact ⟨rfl, by simpa [y] using heTgt⟩
  have hyNot : y ∉ I := by
    intro hyI
    -- If `y ∈ I` and `x ∈ I`, then `e` is inside, contradicting `heOut`.
    have : edgeInside (n := n) I e := by
      refine ⟨?_, ?_⟩
      · simpa [y] using hyI
      · simpa [edgeInside, heTgt] using hxI
    exact hnotIn this
  exact ⟨y, hyAdj, hyNot⟩

lemma exists_adjacent_not_mem_of_outIncidentLabel_outsideEdges
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) {x : Fin n}
    (hxI : x ∈ I)
    (hx : outIncidentLabel (n := n) x (outsideEdges (n := n) I E)) :
    ∃ y : Fin n, adjacentIn (n := n) x y E ∧ y ∉ I := by
  classical
  rcases hx with ⟨e, heOut, heSrc⟩
  rcases (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heOut with ⟨heE, hnotIn⟩
  -- The edge sources `x`; let `y` be its target.
  let y : Fin n := e.1.2
  have hyAdj : adjacentIn (n := n) x y E := by
    refine ⟨e, heE, ?_⟩
    left
    exact ⟨by simpa [y] using heSrc, rfl⟩
  have hyNot : y ∉ I := by
    intro hyI
    have : edgeInside (n := n) I e := by
      refine ⟨?_, ?_⟩
      · simpa [edgeInside, heSrc] using hxI
      · simpa [y] using hyI
    exact hnotIn this
  exact ⟨y, hyAdj, hyNot⟩

/-! ### No outside incidence when all neighbors lie in `I` -/

/-- A vertex `x ∈ I` all of whose neighbours lie in `I` is not the head of an edge of
`outsideEdges I E`. -/
lemma not_inIncidentLabel_outsideEdges_of_neighbors_subset
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) {x : Fin n}
    (hxI : x ∈ I)
    (hneigh : neighborsFinset (n := n) (quadGraph (n := n) E) x ⊆ I) :
    ¬ inIncidentLabel (n := n) x (outsideEdges (n := n) I E) := by
  classical
  intro hx
  rcases exists_adjacent_not_mem_of_inIncidentLabel_outsideEdges (n := n) (I := I) (E := E) hxI hx with
    ⟨y, hyAdj, hyNot⟩
  have hyN : y ∈ neighborsFinset (n := n) (quadGraph (n := n) E) x := by
    have hxAdj : (quadGraph (n := n) E).Adj x y := by
      refine ⟨?_, hyAdj⟩
      intro hxy
      subst hxy
      exact hyNot hxI
    exact (mem_neighborsFinset_iff (n := n) (G := quadGraph (n := n) E) (x := x) (y := y)).2 hxAdj
  exact hyNot (hneigh hyN)

/-- A vertex `x ∈ I` all of whose neighbours lie in `I` is not the tail of an edge of
`outsideEdges I E`. -/
lemma not_outIncidentLabel_outsideEdges_of_neighbors_subset
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) {x : Fin n}
    (hxI : x ∈ I)
    (hneigh : neighborsFinset (n := n) (quadGraph (n := n) E) x ⊆ I) :
    ¬ outIncidentLabel (n := n) x (outsideEdges (n := n) I E) := by
  classical
  intro hx
  rcases exists_adjacent_not_mem_of_outIncidentLabel_outsideEdges (n := n) (I := I) (E := E) hxI hx with
    ⟨y, hyAdj, hyNot⟩
  have hyN : y ∈ neighborsFinset (n := n) (quadGraph (n := n) E) x := by
    have hxAdj : (quadGraph (n := n) E).Adj x y := by
      refine ⟨?_, hyAdj⟩
      intro hxy
      subst hxy
      exact hyNot hxI
    exact (mem_neighborsFinset_iff (n := n) (G := quadGraph (n := n) E) (x := x) (y := y)).2 hxAdj
  exact hyNot (hneigh hyN)

/-! ### Simplified incidence formula under `transformEdgeSet` at such vertices -/

/-- If `π` preserves `I`, `x ∈ I`, and all neighbours of `π⁻¹ x` lie in `I`, then `x` is the
head of an edge of `transformEdgeSet I π E` iff `π⁻¹ x` is the tail of an edge of
`insideEdges I E`. -/
lemma inIncidentLabel_transformEdgeSet_of_neighbors_subset
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) {x : Fin n}
    (hxI : x ∈ I)
    (hneigh : neighborsFinset (n := n) (quadGraph (n := n) E) (π⁻¹ x) ⊆ I) :
    inIncidentLabel (n := n) x (transformEdgeSet (n := n) I π E) ↔
      outIncidentLabel (n := n) (π⁻¹ x) (insideEdges (n := n) I E) := by
  classical
  have hno :
      ¬ inIncidentLabel (n := n) (π⁻¹ x) (outsideEdges (n := n) I E) := by
    have hxI' : (π⁻¹ x) ∈ I := by
      have : π (π⁻¹ x) ∈ I := by simpa using hxI
      exact (hπI _).2 this
    exact not_inIncidentLabel_outsideEdges_of_neighbors_subset (n := n) (I := I) (E := E) hxI' hneigh
  have h :=
    inIncidentLabel_transformEdgeSet_iff_inOutside_or_outInside (n := n)
      (I := I) (π := π) (hπI := hπI) (E := E) (x := x)
  -- Drop the `outsideEdges` disjunct.
  tauto

/-- If `π` preserves `I`, `x ∈ I`, and all neighbours of `π⁻¹ x` lie in `I`, then `x` is the
tail of an edge of `transformEdgeSet I π E` iff `π⁻¹ x` is the head of an edge of
`insideEdges I E`. -/
lemma outIncidentLabel_transformEdgeSet_of_neighbors_subset
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) {x : Fin n}
    (hxI : x ∈ I)
    (hneigh : neighborsFinset (n := n) (quadGraph (n := n) E) (π⁻¹ x) ⊆ I) :
    outIncidentLabel (n := n) x (transformEdgeSet (n := n) I π E) ↔
      inIncidentLabel (n := n) (π⁻¹ x) (insideEdges (n := n) I E) := by
  classical
  have hno :
      ¬ outIncidentLabel (n := n) (π⁻¹ x) (outsideEdges (n := n) I E) := by
    have hxI' : (π⁻¹ x) ∈ I := by
      have : π (π⁻¹ x) ∈ I := by simpa using hxI
      exact (hπI _).2 this
    exact not_outIncidentLabel_outsideEdges_of_neighbors_subset (n := n) (I := I) (E := E) hxI' hneigh
  have h :=
    outIncidentLabel_transformEdgeSet_iff_outOutside_or_inInside (n := n)
      (I := I) (π := π) (hπI := hπI) (E := E) (x := x)
  tauto

end

end GraphTerminal

end Slice
