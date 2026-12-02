import Slice.YoungBasis.Involution.HardClass.Basic
import Slice.YoungBasis.Involution.HardClass.InVerticesFormula
import Slice.YoungBasis.Involution.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Invariance outside the flipped interval

For `π = reverseOnSet I`, the vertices outside `I` are fixed by `π`. Consequently, for a vertex
`x ∉ I`, being a head or a tail of a `lab`-edge, and being an in-degree-one vertex, are the same
for `transformEdgeSet I (reverseOnSet I) E` as for `E`. Only the vertices inside the interval
remain to be treated.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- For `x ∉ I`, `x` is the head of a `lab`-edge of `transformEdgeSet I (reverseOnSet I) E` iff
it is the head of a `lab`-edge of `E`. -/
lemma mem_inVertices_transformEdgeSet_reverseOnSet_of_not_mem
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) (lab : EdgeLabel) {x : Fin n} (hx : x ∉ I) :
    x ∈ inVertices (n := n) (transformEdgeSet (n := n) I (reverseOnSet (n := n) I) E) lab ↔
      x ∈ inVertices (n := n) E lab := by
  classical
  -- `reverseOnSet I` fixes `x`, so its inverse does too.
  have hx' : (reverseOnSet (n := n) I)⁻¹ x = x := by
    have : reverseOnSet (n := n) I x = x :=
      reverseOnSet_eq_of_not_mem (n := n) (I := I) (x := x) hx
    have := congrArg (fun y => (reverseOnSet (n := n) I)⁻¹ y) this
    simpa using this.symm
  simpa [hx'] using
    (mem_inVertices_transformEdgeSet_of_not_mem (n := n) (I := I) (π := reverseOnSet (n := n) I)
      (E := E) (lab := lab) (x := x) hx)

/-- For `x ∉ I`, `x` is the tail of a `lab`-edge of `transformEdgeSet I (reverseOnSet I) E` iff
it is the tail of a `lab`-edge of `E`. -/
lemma mem_outVertices_transformEdgeSet_reverseOnSet_of_not_mem
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) (lab : EdgeLabel) {x : Fin n} (hx : x ∉ I) :
    x ∈ outVertices (n := n) (transformEdgeSet (n := n) I (reverseOnSet (n := n) I) E) lab ↔
      x ∈ outVertices (n := n) E lab := by
  classical
  have hfilter :
      (transformEdgeSet (n := n) I (reverseOnSet (n := n) I) E).filter (fun e => e.2 = lab) =
        transformEdgeSet (n := n) I (reverseOnSet (n := n) I) (E.filter fun e => e.2 = lab) :=
    transformEdgeSet_filter_label (n := n) (I := I) (π := reverseOnSet (n := n) I) (E := E) (lab := lab)
  have hx' : (reverseOnSet (n := n) I)⁻¹ x = x := by
    have : reverseOnSet (n := n) I x = x :=
      reverseOnSet_eq_of_not_mem (n := n) (I := I) (x := x) hx
    have := congrArg (fun y => (reverseOnSet (n := n) I)⁻¹ y) this
    simpa using this.symm
  simp [outVertices, hfilter, hx',
    outIncidentLabel_transformEdgeSet_of_not_mem (n := n) (I := I) (π := reverseOnSet (n := n) I)
      (E := (E.filter fun e => e.2 = lab)) (x := x) hx]

/-! ### Finset equalities outside `I` -/

lemma inVertices_transformEdgeSet_reverseOnSet_filter_not_mem_eq
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    (inVertices (n := n) (transformEdgeSet (n := n) I (reverseOnSet (n := n) I) E) lab).filter (fun x => x ∉ I) =
      (inVertices (n := n) E lab).filter (fun x => x ∉ I) := by
  classical
  apply Finset.ext
  intro x
  by_cases hx : x ∉ I
  · simp [hx, mem_inVertices_transformEdgeSet_reverseOnSet_of_not_mem (n := n)
      (I := I) (E := E) (lab := lab) (x := x) hx]
  · have hx' : ¬ x ∉ I := hx
    simp [hx']

lemma outVertices_transformEdgeSet_reverseOnSet_filter_not_mem_eq
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    (outVertices (n := n) (transformEdgeSet (n := n) I (reverseOnSet (n := n) I) E) lab).filter (fun x => x ∉ I) =
      (outVertices (n := n) E lab).filter (fun x => x ∉ I) := by
  classical
  apply Finset.ext
  intro x
  by_cases hx : x ∉ I
  · simp [hx, mem_outVertices_transformEdgeSet_reverseOnSet_of_not_mem (n := n)
      (I := I) (E := E) (lab := lab) (x := x) hx]
  · have hx' : ¬ x ∉ I := hx
    simp [hx']

/-- Outside `I`, the in-degree-one vertices of `transformEdgeSet I (reverseOnSet I) E` are those
of `E`. -/
lemma inDegOneVertices_transformEdgeSet_reverseOnSet_filter_not_mem_eq
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) :
    (inDegOneVertices (n := n) (transformEdgeSet (n := n) I (reverseOnSet (n := n) I) E)).filter (fun x => x ∉ I) =
      (inDegOneVertices (n := n) E).filter (fun x => x ∉ I) := by
  classical
  apply Finset.ext
  intro x
  by_cases hx : x ∉ I
  · -- Outside `I` both label-wise head predicates are unchanged, hence so is their XOR.
    have hfirst :
        (x ∈ inVertices (n := n) (transformEdgeSet (n := n) I (reverseOnSet (n := n) I) E) EdgeLabel.first) ↔
          x ∈ inVertices (n := n) E EdgeLabel.first :=
      mem_inVertices_transformEdgeSet_reverseOnSet_of_not_mem (n := n) (I := I) (E := E)
        (lab := EdgeLabel.first) (x := x) hx
    have hsecond :
        (x ∈ inVertices (n := n) (transformEdgeSet (n := n) I (reverseOnSet (n := n) I) E) EdgeLabel.second) ↔
          x ∈ inVertices (n := n) E EdgeLabel.second :=
      mem_inVertices_transformEdgeSet_reverseOnSet_of_not_mem (n := n) (I := I) (E := E)
        (lab := EdgeLabel.second) (x := x) hx
    simp [hx, mem_inDegOneVertices_iff_xor_mem_inVertices (n := n),
      hfirst, hsecond]
  · have hx' : ¬ x ∉ I := hx
    simp [hx']

end

end GraphTerminal

end Slice
