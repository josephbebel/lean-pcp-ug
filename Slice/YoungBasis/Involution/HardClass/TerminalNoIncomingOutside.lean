import Slice.YoungBasis.Involution.GraphTerminal.BoundaryGt
import Slice.YoungBasis.Involution.GraphTerminal.EdgeLtBelowSets
open Finset

namespace Slice

open BigOperators

/-!
# No incoming outside-edges in the terminal interval

If every directed edge of `E` satisfies `src < tgt` (`EdgeLt E`), then no vertex of the terminal
interval is the head of an edge of `outsideEdges` (`BoundaryGt` for the terminal interval,
`boundaryGt_terminalInterval`, rules such edges out); the same holds label by label. Hence the
outside edges can be dropped from the `inVertices` decompositions inside the terminal interval.
The edge sets of quadratic products `χ_{A₁,B₁} χ_{A₂,B₂}` with `A₁ ∈ belowSets B₁` and
`A₂ ∈ belowSets B₂` satisfy `EdgeLt` (`edgeLt_quadraticEdgeSet_of_mem_belowSets`).
-/

namespace GraphTerminal

section

variable {n : ℕ}

open scoped Classical

/-- `BoundaryGt` passes to sub-edge-sets. -/
lemma boundaryGt_of_edgeSubset {E E' : Finset (LabeledEdge n)} {I : Finset (Fin n)}
    (hsub : E' ⊆ E) (hB : BoundaryGt (n := n) E I) :
    BoundaryGt (n := n) E' I := by
  intro x y hx hxy hy
  have hadj : (quadGraph (n := n) E).Adj x y := by
    refine ⟨hxy.1, ?_⟩
    rcases hxy.2 with ⟨e, heE', hcase⟩
    exact ⟨e, hsub heE', hcase⟩
  exact hB hx hadj hy

/-- If every edge of `E` points upwards, no vertex of the terminal interval is the head of an
edge of `outsideEdges` (an edge of `E` not contained in the interval). -/
lemma not_inIncidentLabel_outsideEdges_terminalInterval_of_edgeLt
    (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty)
    (hLt : EdgeLt (n := n) E)
    {x : Fin n} (hx : x ∈ terminalInterval (n := n) E hE) :
    ¬ inIncidentLabel (n := n) x (outsideEdges (n := n) (terminalInterval (n := n) E hE) E) := by
  classical
  have hB : BoundaryGt (n := n) E (terminalInterval (n := n) E hE) :=
    boundaryGt_terminalInterval (n := n) (E := E) hE
  exact not_inIncidentLabel_outsideEdges_of_boundaryGt_of_edgeLt (n := n)
    (I := terminalInterval (n := n) E hE) (E := E) hB hLt hx

/-- The label-wise form of `not_inIncidentLabel_outsideEdges_terminalInterval_of_edgeLt`: no
vertex of the terminal interval is the head of an outside `lab`-edge. -/
lemma not_inIncidentLabel_outsideEdges_terminalInterval_filter_label_of_edgeLt
    (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty)
    (hLt : EdgeLt (n := n) E)
    (lab : EdgeLabel) {x : Fin n} (hx : x ∈ terminalInterval (n := n) E hE) :
    ¬ inIncidentLabel (n := n) x
        (outsideEdges (n := n) (terminalInterval (n := n) E hE) (E.filter fun e => e.2 = lab)) := by
  classical
  -- Apply the general lemma to the label-filtered edge set.
  have hB0 : BoundaryGt (n := n) E (terminalInterval (n := n) E hE) :=
    boundaryGt_terminalInterval (n := n) (E := E) hE
  have hB :
      BoundaryGt (n := n) (E.filter fun e => e.2 = lab) (terminalInterval (n := n) E hE) :=
    boundaryGt_of_edgeSubset (n := n) (E := E) (E' := E.filter fun e => e.2 = lab)
      (I := terminalInterval (n := n) E hE) (by intro e he; exact (Finset.mem_filter.mp he).1) hB0
  have hLt' : EdgeLt (n := n) (E.filter fun e => e.2 = lab) :=
    edgeLt_filter (n := n) (E := E) (p := fun e => e.2 = lab) hLt
  exact not_inIncidentLabel_outsideEdges_of_boundaryGt_of_edgeLt (n := n)
    (I := terminalInterval (n := n) E hE) (E := (E.filter fun e => e.2 = lab)) hB hLt' hx

/-! ### Specialization: quadratic edge sets from `belowSets` -/

/-- The edge set of a quadratic product `χ_{A₁,B₁} χ_{A₂,B₂}` with `A₁ ∈ belowSets B₁` and
`A₂ ∈ belowSets B₂` has every edge pointing upwards. -/
lemma edgeLt_quadraticEdgeSet_of_mem_belowSets
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hA₁ : A₁ ∈ YoungBasis.belowSets (n := n) B₁)
    (hA₂ : A₂ ∈ YoungBasis.belowSets (n := n) B₂) :
    EdgeLt (n := n)
      (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂
        (YoungBasis.mem_belowSets_card_eq (n := n) (A := A₁) (B := B₁) hA₁)
        (YoungBasis.mem_belowSets_card_eq (n := n) (A := A₂) (B := B₂) hA₂)) := by
  classical
  intro e he
  rcases (mem_quadraticEdgeSet_iff (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      (hcard₁ := YoungBasis.mem_belowSets_card_eq (n := n) (A := A₁) (B := B₁) hA₁)
      (hcard₂ := YoungBasis.mem_belowSets_card_eq (n := n) (A := A₂) (B := B₂) hA₂)
      (e := e)).1 he with he | he
  · -- label `first`
    exact (edgeLt_labeledEdgeSet_of_mem_belowSets (n := n) (A := A₁) (B := B₁) hA₁ EdgeLabel.first) he
  · -- label `second`
    exact (edgeLt_labeledEdgeSet_of_mem_belowSets (n := n) (A := A₂) (B := B₂) hA₂ EdgeLabel.second) he

end

end GraphTerminal

end Slice
