import Slice.YoungBasis.QuadraticGraph.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Labelled edge sets

Labelled edge sets for quadratic products.

We encode a quadratic product `chi_{A1,B1} * chi_{A2,B2}` as a labelled
edge set, where labels record which factor the edge comes from.
-/

section LabelledEdges

variable {n : ℕ} [DecidableEq (Fin n)]

/-- Edge labels for quadratic products: `first` for edges of the factor `χ_{A₁,B₁}`, `second` for
edges of `χ_{A₂,B₂}`. -/
inductive EdgeLabel : Type
  | first
  | second
  deriving DecidableEq, Repr

/-- A labelled edge is an ordered pair together with a label. -/
abbrev LabeledEdge (n : ℕ) : Type := (Fin n × Fin n) × EdgeLabel

/-- The edges of `edgeSet A B` (the `i`-th smallest element of `A` joined to the `i`-th smallest
element of `B`), each tagged with the label `lab`. -/
noncomputable def labeledEdgeSet (A B : Finset (Fin n)) (hcard : A.card = B.card)
    (lab : EdgeLabel) : Finset (LabeledEdge n) :=
  (edgeSet (n := n) A B hcard).image (fun e => (e, lab))

lemma mem_labeledEdgeSet_iff {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (lab : EdgeLabel) {e : LabeledEdge n} :
    e ∈ labeledEdgeSet (n := n) A B hcard lab ↔
      ∃ i : Fin A.card, e = ((A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i), lab) := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨e', he', rfl⟩
    rcases (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).1 he' with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨(A.orderEmbOfFin rfl i, B.orderEmbOfFin hcard.symm i), ?_, rfl⟩
    exact (mem_edgeSet_iff (n := n) (A := A) (B := B) hcard).2 ⟨i, rfl⟩

/-! ### Union of the two labelled edge sets -/

/-- The labelled edge set of the quadratic product `χ_{A₁,B₁} · χ_{A₂,B₂}`: the edges of the first
factor labelled `first` together with those of the second labelled `second`. -/
noncomputable def quadraticEdgeSet
    (A₁ B₁ A₂ B₂ : Finset (Fin n))
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card) :
    Finset (LabeledEdge n) :=
  labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first ∪
    labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second

lemma mem_quadraticEdgeSet_iff {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    {e : LabeledEdge n} :
    e ∈ quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂ ↔
      e ∈ labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first ∨
        e ∈ labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second := by
  classical
  simp [quadraticEdgeSet, Finset.mem_union]

/-! ### Incidence (vertex-degree) in the labelled graph -/

/-- The vertex `x` is an endpoint of some edge of the labelled edge set `E`. -/
def incidentLabel (x : Fin n) (E : Finset (LabeledEdge n)) : Prop :=
  ∃ e ∈ E, e.1.1 = x ∨ e.1.2 = x

lemma incidentLabel_of_incident
    {A B : Finset (Fin n)} (hcard : A.card = B.card)
    (lab : EdgeLabel) {x : Fin n}
    (hx : incident (n := n) x (edgeSet (n := n) A B hcard)) :
    incidentLabel (n := n) x (labeledEdgeSet (n := n) A B hcard lab) := by
  classical
  rcases hx with ⟨e, he, hx⟩
  refine ⟨(e, lab), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨e, he, rfl⟩
  · exact hx

lemma incidentLabel_quadratic_iff
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    {x : Fin n} :
    incidentLabel (n := n) x (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) ↔
      incident (n := n) x (edgeSet (n := n) A₁ B₁ hcard₁) ∨
        incident (n := n) x (edgeSet (n := n) A₂ B₂ hcard₂) := by
  classical
  constructor
  · intro hx
    rcases hx with ⟨e, he, hx'⟩
    rcases (Finset.mem_union.mp he) with he | he
    · left
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact ⟨e', he', hx'⟩
    · right
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact ⟨e', he', hx'⟩
  · intro hx
    rcases hx with hx | hx
    · -- inject into the union
      rcases incidentLabel_of_incident (n := n) (A := A₁) (B := B₁) hcard₁ EdgeLabel.first hx with
        ⟨e, he, hx'⟩
      refine ⟨e, ?_, hx'⟩
      exact Finset.mem_union.mpr (Or.inl he)
    · -- inject into the union
      rcases incidentLabel_of_incident (n := n) (A := A₂) (B := B₂) hcard₂ EdgeLabel.second hx with
        ⟨e, he, hx'⟩
      refine ⟨e, ?_, hx'⟩
      exact Finset.mem_union.mpr (Or.inr he)

end LabelledEdges

end Slice
