import Slice.YoungBasis.Involution.HardClass.Basic
import Slice.YoungBasis.Involution.Transform.IncidenceFull
open Finset

namespace Slice

open BigOperators

/-!
# Boundary decomposition of incidence

How incidence changes under `transformEdgeSet`.

For the invariance step in the proof of Theorem 3.1 of Filmus, *Orthogonal basis for functions over
a slice of the Boolean hypercube*, we need to understand how incoming/outgoing incidence changes
when we apply the reversal transform:

* edges fully inside the flipped interval `I` have their orientation reversed,
* edges not fully inside `I` are only permuted (orientation preserved).

The main lemma states: incoming incidence after the transform is the
disjunction of (incoming incidence from edges not fully inside `I`) and (outgoing incidence
from edges fully inside `I`), both pulled back along `π⁻¹`; outgoing incidence is symmetric.

Combined with the endpoint-attachment properties of the terminal interval, this shows that
the incoming-vertex sets (hence the fixed `B`-sides) are preserved by the reversal transform.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### Split edges into "inside I" and "not inside I" -/

/-- Both endpoints of the edge `e` lie in `I`. -/
def edgeInside (I : Finset (Fin n)) (e : LabeledEdge n) : Prop :=
  e.1.1 ∈ I ∧ e.1.2 ∈ I

/-- The edges of `E` with both endpoints in `I`. -/
noncomputable def insideEdges (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) : Finset (LabeledEdge n) :=
  E.filter (fun e => edgeInside (n := n) I e)

/-- The edges of `E` with at least one endpoint outside `I`. -/
noncomputable def outsideEdges (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) : Finset (LabeledEdge n) :=
  E.filter (fun e => ¬ edgeInside (n := n) I e)

omit [DecidableEq (Fin n)] in
lemma mem_insideEdges_iff {I : Finset (Fin n)} {E : Finset (LabeledEdge n)} {e : LabeledEdge n} :
    e ∈ insideEdges (n := n) I E ↔ e ∈ E ∧ edgeInside (n := n) I e := by
  classical
  simp [insideEdges]

omit [DecidableEq (Fin n)] in
lemma mem_outsideEdges_iff {I : Finset (Fin n)} {E : Finset (LabeledEdge n)} {e : LabeledEdge n} :
    e ∈ outsideEdges (n := n) I E ↔ e ∈ E ∧ ¬ edgeInside (n := n) I e := by
  classical
  simp [outsideEdges]

/-! ### Incoming/outgoing incidence under `transformEdgeSet` -/

/-- If `π` preserves `I`, then `x` is the head of an edge of `transformEdgeSet I π E` exactly when
`π⁻¹ x` is the head of an edge of `E` not inside `I` or the tail of an edge of `E` inside `I`. -/
lemma inIncidentLabel_transformEdgeSet_iff_inOutside_or_outInside
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    inIncidentLabel (n := n) x (transformEdgeSet (n := n) I π E) ↔
      inIncidentLabel (n := n) (π⁻¹ x) (outsideEdges (n := n) I E) ∨
        outIncidentLabel (n := n) (π⁻¹ x) (insideEdges (n := n) I E) := by
  classical
  -- Start from the full incidence formula and repackage the two cases as filtered incidence.
  have hfull :=
    inIncidentLabel_transformEdgeSet_iff (n := n) (I := I) (π := π) (hπI := hπI) (E := E) (x := x)
  constructor
  · intro hx
    rcases (hfull.mp hx) with ⟨e, heE, hcase⟩
    rcases hcase with ⟨hnotIn, htgt⟩ | ⟨hIn1, hIn2, hsrc⟩
    · -- Not fully inside `I`: becomes incoming incidence in `outsideEdges`.
      left
      refine ⟨e, ?_, ?_⟩
      · exact (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).2 ⟨heE, hnotIn⟩
      · exact htgt
    · -- Fully inside `I`: the edge is flipped, so its source gives outgoing incidence in
      -- `insideEdges`.
      right
      refine ⟨e, ?_, ?_⟩
      · exact (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e)).2 ⟨heE, ⟨hIn1, hIn2⟩⟩
      · exact hsrc
  · intro hx
    rcases hx with hx | hx
    · rcases hx with ⟨e, heOut, htgt⟩
      have heE : e ∈ E := (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heOut |>.1
      have hnotIn : ¬ edgeInside (n := n) I e :=
        (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heOut |>.2
      exact hfull.mpr ⟨e, heE, Or.inl ⟨hnotIn, htgt⟩⟩
    · rcases hx with ⟨e, heIn, hsrc⟩
      have heE : e ∈ E := (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heIn |>.1
      have hIn : edgeInside (n := n) I e :=
        (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heIn |>.2
      exact hfull.mpr ⟨e, heE, Or.inr ⟨hIn.1, hIn.2, hsrc⟩⟩

/-- If `π` preserves `I`, then `x` is the tail of an edge of `transformEdgeSet I π E` exactly when
`π⁻¹ x` is the tail of an edge of `E` not inside `I` or the head of an edge of `E` inside `I`. -/
lemma outIncidentLabel_transformEdgeSet_iff_outOutside_or_inInside
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (hπI : ∀ x, x ∈ I ↔ π x ∈ I)
    (E : Finset (LabeledEdge n)) (x : Fin n) :
    outIncidentLabel (n := n) x (transformEdgeSet (n := n) I π E) ↔
      outIncidentLabel (n := n) (π⁻¹ x) (outsideEdges (n := n) I E) ∨
        inIncidentLabel (n := n) (π⁻¹ x) (insideEdges (n := n) I E) := by
  classical
  have hfull :=
    outIncidentLabel_transformEdgeSet_iff (n := n) (I := I) (π := π) (hπI := hπI) (E := E) (x := x)
  constructor
  · intro hx
    rcases (hfull.mp hx) with ⟨e, heE, hcase⟩
    rcases hcase with ⟨hnotIn, hsrc⟩ | ⟨hIn1, hIn2, htgt⟩
    · left
      refine ⟨e, ?_, ?_⟩
      · exact (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).2 ⟨heE, hnotIn⟩
      · exact hsrc
    · right
      refine ⟨e, ?_, ?_⟩
      · exact (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e)).2 ⟨heE, ⟨hIn1, hIn2⟩⟩
      · exact htgt
  · intro hx
    rcases hx with hx | hx
    · rcases hx with ⟨e, heOut, hsrc⟩
      have heE : e ∈ E := (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heOut |>.1
      have hnotIn : ¬ edgeInside (n := n) I e :=
        (mem_outsideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heOut |>.2
      exact hfull.mpr ⟨e, heE, Or.inl ⟨hnotIn, hsrc⟩⟩
    · rcases hx with ⟨e, heIn, htgt⟩
      have heE : e ∈ E := (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heIn |>.1
      have hIn : edgeInside (n := n) I e :=
        (mem_insideEdges_iff (n := n) (I := I) (E := E) (e := e)).1 heIn |>.2
      exact hfull.mpr ⟨e, heE, Or.inr ⟨hIn.1, hIn.2, htgt⟩⟩

end

end GraphTerminal

end Slice
