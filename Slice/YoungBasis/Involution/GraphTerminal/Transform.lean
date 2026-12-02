import Slice.YoungBasis.Involution.GraphTerminal.Properties
import Slice.YoungBasis.Involution.Transform.Graph
import Slice.YoungBasis.Involution.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Terminal interval and reversal permutation for edge sets

The terminal interval `Iterm E hE` of a labelled edge set `E` (from
`GraphTerminal.terminalInterval`) and the permutation `πterm E hE` reversing it, with the
basic facts that `πterm` is an involution preserving `Iterm` and that the induced edge-set
transform `transformEdgeSet Iterm πterm` is an involution.

This is the edge-set analogue of `Slice.YoungBasis.Involution.Wimmer.Transform`.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- The terminal interval of `E`; an abbreviation for `terminalInterval E hE`. -/
noncomputable abbrev Iterm (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) : Finset (Fin n) :=
  terminalInterval (n := n) E hE

/-- The permutation reversing the order of the terminal interval `Iterm E hE` and fixing every
other vertex. -/
noncomputable abbrev πterm (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) : Equiv.Perm (Fin n) :=
  reverseOnSet (n := n) (Iterm (n := n) E hE)

lemma πterm_involutive (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    Function.Involutive (πterm (n := n) E hE) := by
  classical
  simpa [πterm, Iterm] using
    reverseOnSet_involutive (n := n) (I := terminalInterval (n := n) E hE)

lemma mem_Iterm_iff_mem_πterm_Iterm (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) (x : Fin n) :
    x ∈ Iterm (n := n) E hE ↔ πterm (n := n) E hE x ∈ Iterm (n := n) E hE := by
  classical
  -- `πterm` is `reverseOnSet` on `Iterm`, hence it preserves membership in `Iterm`.
  simpa [πterm, Iterm] using
    (mem_iff_reverseOnSet_mem (n := n) (I := terminalInterval (n := n) E hE) (x := x))

/-- For fixed terminal data `Iterm E hE`, `πterm E hE`, the edge-set transform
`transformEdgeSet` is an involution. -/
lemma transformEdgeSet_involutive_terminal
    (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    Function.Involutive
      (transformEdgeSet (n := n)
        (Iterm (n := n) E hE)
        (πterm (n := n) E hE)) := by
  classical
  -- This is the generic `transformEdgeSet_involutive` specialized to `πterm`.
  intro F
  simpa [πterm, Iterm] using
    (transformEdgeSet_involutive (n := n)
      (I := terminalInterval (n := n) E hE)
      (π := reverseOnSet (n := n) (terminalInterval (n := n) E hE))
      (hπ := reverseOnSet_involutive (n := n) (I := terminalInterval (n := n) E hE))
      (hπI := fun x => (mem_iff_reverseOnSet_mem (n := n) (I := terminalInterval (n := n) E hE) (x := x)))
      F)

end

end GraphTerminal

end Slice
