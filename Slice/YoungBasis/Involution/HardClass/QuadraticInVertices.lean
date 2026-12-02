import Slice.YoungBasis.Involution.HardClass.InVerticesFormula
import Slice.YoungBasis.QuadraticGraph.InOut
import Slice.YoungBasis.QuadraticGraph.Alternation
import Slice.YoungBasis.Involution.GraphTerminal.Recursion
open Finset

namespace Slice

open BigOperators

/-!
# Vertex sets of quadratic-product graphs

The incoming and outgoing vertex sets of the labelled edge sets `labeledEdgeSet` and
`quadraticEdgeSet` attached to `χ_{A,B}` and to quadratic products `χ_{A₁,B₁} χ_{A₂,B₂}`:
- the heads of a single labelled matching `A → B` are exactly the right side `B`;
- its tails are exactly the left side `A`;
- for a quadratic product, the label-wise heads and tails recover `(A₁, B₁), (A₂, B₂)`, so its
  in-degree-one vertices are the elements of exactly one of `B₁`, `B₂`
  (`mem_inDegOneVertices_quadraticEdgeSet_iff_xor_mem_right`).
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### Filtering a labeled edge set by a label -/

lemma filter_labeledEdgeSet_eq_if
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (lab lab' : EdgeLabel) :
    (labeledEdgeSet (n := n) A B hcard lab).filter (fun e => e.2 = lab') =
      if lab = lab' then labeledEdgeSet (n := n) A B hcard lab else ∅ := by
  classical
  by_cases hll : lab = lab'
  · subst hll
    -- Filtering by the *correct* label is the identity on `labeledEdgeSet`.
    have hfilter :
        (labeledEdgeSet (n := n) A B hcard lab).filter (fun e => e.2 = lab) =
          labeledEdgeSet (n := n) A B hcard lab := by
      apply Finset.ext
      intro e
      constructor
      · intro he
        exact (Finset.mem_filter.mp he).1
      · intro he
        refine Finset.mem_filter.mpr ?_
        refine ⟨he, ?_⟩
        exact label_of_mem_labeledEdgeSet (n := n) (A := A) (B := B) hcard lab he
    simpa using hfilter
  · -- Filtering by a *different* label gives the empty set.
    have hfilter :
        (labeledEdgeSet (n := n) A B hcard lab).filter (fun e => e.2 = lab') = ∅ := by
      apply Finset.ext
      intro e
      constructor
      · intro he
        rcases Finset.mem_filter.mp he with ⟨heE, helab'⟩
        have helab : e.2 = lab :=
          label_of_mem_labeledEdgeSet (n := n) (A := A) (B := B) hcard lab heE
        exact (hll (by simpa [helab] using helab')).elim
      · intro he
        simp at he
    simpa [hll] using hfilter

/-! ### `inVertices/outVertices` for a single labeled edge set -/

/-- The heads of the labelled matching `labeledEdgeSet A B _ lab` are exactly `B`. -/
lemma inVertices_labeledEdgeSet_eq_right
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (lab : EdgeLabel) :
    inVertices (n := n) (labeledEdgeSet (n := n) A B hcard lab) lab = B := by
  classical
  have hfilter :
      (labeledEdgeSet (n := n) A B hcard lab).filter (fun e => e.2 = lab) =
        labeledEdgeSet (n := n) A B hcard lab := by
    simpa using
      (filter_labeledEdgeSet_eq_if (n := n) (A := A) (B := B) (hcard := hcard)
        (lab := lab) (lab' := lab))
  apply Finset.ext
  intro x
  simp [inVertices, hfilter,
    inIncidentLabel_labeledEdgeSet_iff_mem_right (n := n) (A := A) (B := B) hcard lab]

/-- The tails of the labelled matching `labeledEdgeSet A B _ lab` are exactly `A`. -/
lemma outVertices_labeledEdgeSet_eq_left
    (A B : Finset (Fin n)) (hcard : A.card = B.card) (lab : EdgeLabel) :
    outVertices (n := n) (labeledEdgeSet (n := n) A B hcard lab) lab = A := by
  classical
  have hfilter :
      (labeledEdgeSet (n := n) A B hcard lab).filter (fun e => e.2 = lab) =
        labeledEdgeSet (n := n) A B hcard lab := by
    simpa using
      (filter_labeledEdgeSet_eq_if (n := n) (A := A) (B := B) (hcard := hcard)
        (lab := lab) (lab' := lab))
  apply Finset.ext
  intro x
  simp [outVertices, hfilter,
    outIncidentLabel_labeledEdgeSet_iff_mem_left (n := n) (A := A) (B := B) hcard lab]

/-! ### Labelwise `inVertices/outVertices` for quadratic products -/

lemma inVertices_quadraticEdgeSet_first
    {A₁ B₁ A₂ B₂ : Finset (Fin n)} (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card) :
    inVertices (n := n) (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) EdgeLabel.first = B₁ := by
  classical
  -- Filter by label `first` kills the `second` part.
  have :
      (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂).filter (fun e => e.2 = EdgeLabel.first) =
        labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first := by
    simp [quadraticEdgeSet, Finset.filter_union,
      filter_labeledEdgeSet_eq_if (n := n) (A := A₁) (B := B₁) (hcard := hcard₁)
        (lab := EdgeLabel.first) (lab' := EdgeLabel.first),
      filter_labeledEdgeSet_eq_if (n := n) (A := A₂) (B := B₂) (hcard := hcard₂)
        (lab := EdgeLabel.second) (lab' := EdgeLabel.first)]
  apply Finset.ext
  intro x
  simp [inVertices, this,
    inIncidentLabel_labeledEdgeSet_iff_mem_right (n := n) (A := A₁) (B := B₁) hcard₁ EdgeLabel.first]

lemma inVertices_quadraticEdgeSet_second
    {A₁ B₁ A₂ B₂ : Finset (Fin n)} (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card) :
    inVertices (n := n) (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) EdgeLabel.second = B₂ := by
  classical
  have :
      (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂).filter (fun e => e.2 = EdgeLabel.second) =
        labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second := by
    simp [quadraticEdgeSet, Finset.filter_union,
      filter_labeledEdgeSet_eq_if (n := n) (A := A₁) (B := B₁) (hcard := hcard₁)
        (lab := EdgeLabel.first) (lab' := EdgeLabel.second),
      filter_labeledEdgeSet_eq_if (n := n) (A := A₂) (B := B₂) (hcard := hcard₂)
        (lab := EdgeLabel.second) (lab' := EdgeLabel.second)]
  apply Finset.ext
  intro x
  simp [inVertices, this,
    inIncidentLabel_labeledEdgeSet_iff_mem_right (n := n) (A := A₂) (B := B₂) hcard₂ EdgeLabel.second]

lemma outVertices_quadraticEdgeSet_first
    {A₁ B₁ A₂ B₂ : Finset (Fin n)} (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card) :
    outVertices (n := n) (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) EdgeLabel.first = A₁ := by
  classical
  have :
      (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂).filter (fun e => e.2 = EdgeLabel.first) =
        labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first := by
    simp [quadraticEdgeSet, Finset.filter_union,
      filter_labeledEdgeSet_eq_if (n := n) (A := A₁) (B := B₁) (hcard := hcard₁)
        (lab := EdgeLabel.first) (lab' := EdgeLabel.first),
      filter_labeledEdgeSet_eq_if (n := n) (A := A₂) (B := B₂) (hcard := hcard₂)
        (lab := EdgeLabel.second) (lab' := EdgeLabel.first)]
  apply Finset.ext
  intro x
  simp [outVertices, this,
    outIncidentLabel_labeledEdgeSet_iff_mem_left (n := n) (A := A₁) (B := B₁) hcard₁ EdgeLabel.first]

lemma outVertices_quadraticEdgeSet_second
    {A₁ B₁ A₂ B₂ : Finset (Fin n)} (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card) :
    outVertices (n := n) (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) EdgeLabel.second = A₂ := by
  classical
  have :
      (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂).filter (fun e => e.2 = EdgeLabel.second) =
        labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second := by
    simp [quadraticEdgeSet, Finset.filter_union,
      filter_labeledEdgeSet_eq_if (n := n) (A := A₁) (B := B₁) (hcard := hcard₁)
        (lab := EdgeLabel.first) (lab' := EdgeLabel.second),
      filter_labeledEdgeSet_eq_if (n := n) (A := A₂) (B := B₂) (hcard := hcard₂)
        (lab := EdgeLabel.second) (lab' := EdgeLabel.second)]
  apply Finset.ext
  intro x
  simp [outVertices, this,
    outIncidentLabel_labeledEdgeSet_iff_mem_left (n := n) (A := A₂) (B := B₂) hcard₂ EdgeLabel.second]

/-! ### `inDegOneVertices` for quadratic products depends only on `B₁,B₂` -/

/-- A vertex is an in-degree-one vertex of the quadratic product graph of `χ_{A₁,B₁} χ_{A₂,B₂}`
iff it lies in exactly one of `B₁` and `B₂`. -/
lemma mem_inDegOneVertices_quadraticEdgeSet_iff_xor_mem_right
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (x : Fin n) :
    x ∈ inDegOneVertices (n := n) (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) ↔
      Xor (x ∈ B₁) (x ∈ B₂) := by
  classical
  have hx :=
    mem_inDegOneVertices_iff_xor_mem_inVertices (n := n)
      (E := quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) (x := x)
  have h1 :
      (x ∈ inVertices (n := n) (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) EdgeLabel.first) ↔
        x ∈ B₁ := by
    simp [inVertices_quadraticEdgeSet_first (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂]
  have h2 :
      (x ∈ inVertices (n := n) (quadraticEdgeSet (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂) EdgeLabel.second) ↔
        x ∈ B₂ := by
    simp [inVertices_quadraticEdgeSet_second (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂]
  simpa [h1, h2] using hx

end

end GraphTerminal

end Slice
