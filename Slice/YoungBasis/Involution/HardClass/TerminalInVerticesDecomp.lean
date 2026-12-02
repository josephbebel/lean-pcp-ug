import Slice.YoungBasis.Involution.HardClass.NoIncomingOutside
import Slice.YoungBasis.Involution.HardClass.TerminalNoIncomingOutside
import Slice.YoungBasis.Involution.GraphTerminal.Transform
open Finset

namespace Slice

open BigOperators

/-!
# `inVertices` decomposition for the terminal interval

Let `Iterm` be the terminal interval of `E` and suppose every edge of `E` points upwards
(`EdgeLt E`). Then, inside `Iterm`, the heads of the `lab`-edges of
`transformEdgeSet Iterm (reverseOnSet Iterm) E` are the image under `reverseOnSet Iterm` of the
tails of the `lab`-edges of `insideEdges Iterm E`. This combines
`not_inIncidentLabel_outsideEdges_terminalInterval_filter_label_of_edgeLt` with
`inVertices_transformEdgeSet_eq_image_outVertices_insideEdges_of_noIncomingOutside`.
-/

namespace GraphTerminal

section

variable {n : ℕ}

open scoped Classical

/-- If every edge of `E` points upwards, then inside the terminal interval `Iterm` the heads of the
`lab`-edges of `transformEdgeSet Iterm (reverseOnSet Iterm) E` are the image under
`reverseOnSet Iterm` of the tails of the inside `lab`-edges of `E`. -/
lemma inVertices_transformEdgeSet_terminalInterval_filter_mem_eq_image_outVertices_insideEdges
    (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty)
    (hLt : EdgeLt (n := n) E)
    (lab : EdgeLabel) :
    (inVertices (n := n)
        (transformEdgeSet (n := n)
          (terminalInterval (n := n) E hE)
          (reverseOnSet (n := n) (terminalInterval (n := n) E hE))
          E)
        lab).filter (fun x => x ∈ terminalInterval (n := n) E hE) =
      ((outVertices (n := n) (insideEdges (n := n) (terminalInterval (n := n) E hE) E) lab).image
          (reverseOnSet (n := n) (terminalInterval (n := n) E hE))).filter
        (fun x => x ∈ terminalInterval (n := n) E hE) := by
  -- No vertex of the terminal interval is the head of an outside `lab`-edge.
  have hno :
      ∀ x : Fin n,
        x ∈ terminalInterval (n := n) E hE →
          ¬ inIncidentLabel (n := n) x
              (outsideEdges (n := n) (terminalInterval (n := n) E hE)
                (E.filter fun e => e.2 = lab)) := by
    intro x hxI
    exact not_inIncidentLabel_outsideEdges_terminalInterval_filter_label_of_edgeLt (n := n)
      (E := E) (hE := hE) hLt (lab := lab) hxI
  classical
  exact inVertices_transformEdgeSet_eq_image_outVertices_insideEdges_of_noIncomingOutside (n := n)
    (I := terminalInterval (n := n) E hE)
    (π := reverseOnSet (n := n) (terminalInterval (n := n) E hE))
    (hπI := fun x => (mem_iff_reverseOnSet_mem (n := n) (I := terminalInterval (n := n) E hE) (x := x)))
    (E := E) (lab := lab) hno

end

end GraphTerminal

end Slice
