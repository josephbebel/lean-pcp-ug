import Slice.YoungBasis.Involution.GraphTerminal.Transform
import Slice.YoungBasis.Involution.Transform.Label
open Finset

namespace Slice

open BigOperators

/-!
# The interval-reversal transform of an edge set

The interval-reversal transform `E ↦ E^r` built from `GraphTerminal.terminalInterval`.

This is the combinatorial involution used in the cancellation argument of the proof of
Theorem 3.1 of Filmus, *Orthogonal basis for functions over a slice of the Boolean hypercube*:
given an edge set `E` and a witness `hE` that some vertex has in-degree one (with respect to the
two labels), `E^r` is obtained by reversing the terminal interval of `E`: its vertices are
permuted by the order reversal, and edges with both endpoints in the interval change direction.

This file proves involutivity of the transform for fixed terminal interval and permutation, and
that the transform respects the label split. That recomputing the terminal data of `E^r` gives
the same interval is a separate statement.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- The interval-reversal transform `E^r` of `E`: `transformEdgeSet` applied to `E` with the
terminal interval `Iterm E hE` and its reversal `πterm E hE`. -/
noncomputable def reversalTransform
    (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) : Finset (LabeledEdge n) :=
  transformEdgeSet (n := n)
    (Iterm (n := n) E hE)
    (πterm (n := n) E hE)
    E

/-- The transform with terminal data `Iterm E hE`, `πterm E hE` fixed from `E`, as a function on
all edge sets; involutivity and label bookkeeping are stated for this function. -/
noncomputable def reversalTransformFn
    (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    Finset (LabeledEdge n) → Finset (LabeledEdge n) :=
  transformEdgeSet (n := n)
    (Iterm (n := n) E hE)
    (πterm (n := n) E hE)

/-- Applying the transform with fixed terminal data of `E` twice returns `E`. -/
lemma reversalTransform_involutive
    (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) :
    reversalTransformFn (n := n) (E := E) hE
        (reversalTransformFn (n := n) (E := E) hE E) = E := by
  classical
  -- `transformEdgeSet Iterm πterm` is an involution for fixed terminal data.
  have hinv :=
    transformEdgeSet_involutive_terminal (n := n) (E := E) hE
  simpa [reversalTransformFn] using hinv E

lemma reversalTransform_label_split (E : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty) (lab : EdgeLabel) :
    (reversalTransformFn (n := n) (E := E) hE E).filter (fun e => e.2 = lab) =
      reversalTransformFn (n := n) (E := E) hE (E.filter (fun e => e.2 = lab)) := by
  classical
  simp [reversalTransformFn, transformEdgeSet_filter_label]

end

end GraphTerminal

end Slice
