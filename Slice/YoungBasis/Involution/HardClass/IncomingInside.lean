import Slice.YoungBasis.Involution.HardClass.Basic
import Slice.YoungBasis.Involution.HardClass.Boundary
import Slice.YoungBasis.Involution.HardClass.InsideOutsideTransport
import Slice.YoungBasis.Involution.GraphTerminal.BoundaryGt
open Finset

namespace Slice

open BigOperators

/-!
# Incoming vertices inside an interval

If every outside neighbour of `I` is larger (`BoundaryGt E I`) and every directed edge satisfies
`src < tgt` (`EdgeLt E`), then no edge into a vertex `x ∈ I` comes from outside `I`. Hence, inside
`I`, the heads of the `lab`-edges of `E` are the heads of the `lab`-edges of `insideEdges I E`
(`inVertices_filter_mem_eq_inVertices_insideEdges_filter_mem`).

This is used to show that the interval-reversal transform keeps the right sides `B₁, B₂` of a
quadratic product fixed (see `Slice.YoungBasis.Involution.HardClass.Basic`).
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- Under `BoundaryGt E I` and `EdgeLt E`, a vertex `x ∈ I` that is the head of a `lab`-edge of
`E` is the head of a `lab`-edge of `insideEdges I E`. -/
lemma mem_inVertices_of_mem_I_imp_mem_inVertices_insideEdges
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) (lab : EdgeLabel)
    (hB : BoundaryGt (n := n) E I) (hLt : EdgeLt (n := n) E)
    {x : Fin n} (hxI : x ∈ I) (hx : x ∈ inVertices (n := n) E lab) :
    x ∈ inVertices (n := n) (insideEdges (n := n) I E) lab := by
  classical
  have hxInc : inIncidentLabel (n := n) x (E.filter fun e => e.2 = lab) := by
    simpa [inVertices] using hx
  rcases hxInc with ⟨e, heF, htgt⟩
  have heE : e ∈ E := (Finset.mem_filter.mp heF).1
  have helab : e.2 = lab := (Finset.mem_filter.mp heF).2
  have hsrcLt : e.1.1 < e.1.2 := hLt (e := e) heE
  have hxTgt : e.1.2 ∈ I := by simpa [htgt] using hxI
  have hsrcIn : e.1.1 ∈ I := by
    by_contra hsrcNot
    -- A source outside `I` would be a larger neighbour by `BoundaryGt`, contradicting `src < tgt`.
    have hadj : (quadGraph (n := n) E).Adj e.1.2 e.1.1 := by
      refine ⟨(ne_of_lt hsrcLt).symm, ?_⟩
      refine ⟨e, heE, Or.inr ⟨rfl, rfl⟩⟩
    have hgt : e.1.2 < e.1.1 := hB hxTgt hadj hsrcNot
    exact (lt_asymm hsrcLt hgt).elim
  -- The incoming edge is fully inside `I`, hence belongs to `insideEdges I`.
  have heIn : e ∈ insideEdges (n := n) I (E.filter fun e => e.2 = lab) := by
    refine (mem_insideEdges_iff (n := n) (I := I) (E := (E.filter fun e => e.2 = lab)) (e := e)).2 ?_
    refine ⟨heF, ?_⟩
    exact ⟨hsrcIn, hxTgt⟩
  have hxIncIn : inIncidentLabel (n := n) x (insideEdges (n := n) I (E.filter fun e => e.2 = lab)) :=
    ⟨e, heIn, htgt⟩
  have hxIncIn' :
      inIncidentLabel (n := n) x ((insideEdges (n := n) I E).filter fun e => e.2 = lab) := by
    simpa [insideEdges_filter_label] using hxIncIn
  simpa [inVertices] using hxIncIn'

/-- Under `BoundaryGt E I` and `EdgeLt E`, the heads of `lab`-edges lying in `I` are the same for
`E` and for `insideEdges I E`. -/
lemma inVertices_filter_mem_eq_inVertices_insideEdges_filter_mem
    (I : Finset (Fin n)) (E : Finset (LabeledEdge n)) (lab : EdgeLabel)
    (hB : BoundaryGt (n := n) E I) (hLt : EdgeLt (n := n) E) :
    (inVertices (n := n) E lab).filter (fun x => x ∈ I) =
      (inVertices (n := n) (insideEdges (n := n) I E) lab).filter (fun x => x ∈ I) := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    have hxI : x ∈ I := (Finset.mem_filter.mp hx).2
    have hxIn : x ∈ inVertices (n := n) E lab := (Finset.mem_filter.mp hx).1
    have : x ∈ inVertices (n := n) (insideEdges (n := n) I E) lab :=
      mem_inVertices_of_mem_I_imp_mem_inVertices_insideEdges (n := n)
        (I := I) (E := E) (lab := lab) hB hLt hxI hxIn
    exact Finset.mem_filter.mpr ⟨this, hxI⟩
  · intro hx
    have hxI : x ∈ I := (Finset.mem_filter.mp hx).2
    have hxIn : x ∈ inVertices (n := n) (insideEdges (n := n) I E) lab := (Finset.mem_filter.mp hx).1
    -- `insideEdges I E ⊆ E`, so heads of inside edges are heads of edges of `E`.
    have hxIn' : x ∈ inVertices (n := n) E lab := by
      have hxInc : inIncidentLabel (n := n) x ((insideEdges (n := n) I E).filter fun e => e.2 = lab) := by
        simpa [inVertices] using hxIn
      rcases hxInc with ⟨e, heIn, htgt⟩
      have heE : e ∈ (E.filter fun e => e.2 = lab) := by
        have : e ∈ insideEdges (n := n) I E := (Finset.mem_filter.mp heIn).1
        have he0 : e ∈ E := (Finset.mem_filter.mp this).1
        have helab : e.2 = lab := (Finset.mem_filter.mp heIn).2
        exact Finset.mem_filter.mpr ⟨he0, helab⟩
      have : inIncidentLabel (n := n) x (E.filter fun e => e.2 = lab) := ⟨e, heE, htgt⟩
      simpa [inVertices] using this
    exact Finset.mem_filter.mpr ⟨hxIn', hxI⟩

end

end GraphTerminal

end Slice
