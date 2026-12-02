import Slice.YoungBasis.Involution.Transform.Graph
open Finset

namespace Slice

open BigOperators

/-!
# Labels under `transformEdgeSet`

`transformEdgeSet I π` commutes with unions (`transformEdgeSet_union`) and, since `transformEdge`
never changes the label of an edge, with filtering by label (`transformEdgeSet_filter_label`).
This splits a transformed quadratic edge set into its two labelled parts.
-/

section TransformLabel

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-- `transformEdgeSet I π` commutes with unions. -/
lemma transformEdgeSet_union
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E₁ E₂ : Finset (LabeledEdge n)) :
    transformEdgeSet (n := n) I π (E₁ ∪ E₂) =
      transformEdgeSet (n := n) I π E₁ ∪ transformEdgeSet (n := n) I π E₂ := by
  classical
  simp [transformEdgeSet, Finset.image_union]

/-- `transformEdgeSet I π` commutes with filtering by a label. -/
lemma transformEdgeSet_filter_label
    (I : Finset (Fin n)) (π : Equiv.Perm (Fin n))
    (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    (transformEdgeSet (n := n) I π E).filter (fun e => e.2 = lab) =
      transformEdgeSet (n := n) I π (E.filter (fun e => e.2 = lab)) := by
  classical
  apply Finset.ext
  intro e
  constructor
  · intro he
    have helab : e.2 = lab := (Finset.mem_filter.mp he).2
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E) (e := e)).1
        (Finset.mem_filter.mp he).1 with ⟨e', he', rfl⟩
    have helab' : e'.2 = lab := by
      -- labels are preserved by `transformEdge`
      simpa [transformEdge_label (n := n) (I := I) (π := π) (e := e')] using helab
    refine (mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E.filter (fun e => e.2 = lab))
      (e := transformEdge (n := n) I π e')).2 ?_
    refine ⟨e', ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨he', helab'⟩
  · intro he
    rcases (mem_transformEdgeSet_iff (n := n) (I := I) (π := π)
        (E := E.filter (fun e => e.2 = lab)) (e := e)).1 he with ⟨e', he', rfl⟩
    have he0 : e' ∈ E := (Finset.mem_filter.mp he').1
    have helab' : e'.2 = lab := (Finset.mem_filter.mp he').2
    refine Finset.mem_filter.mpr ?_
    refine ⟨(mem_transformEdgeSet_iff (n := n) (I := I) (π := π) (E := E)
        (e := transformEdge (n := n) I π e')).2 ⟨e', he0, rfl⟩, ?_⟩
    simpa [transformEdge_label (n := n) (I := I) (π := π) (e := e')] using helab'

end TransformLabel

end Slice

