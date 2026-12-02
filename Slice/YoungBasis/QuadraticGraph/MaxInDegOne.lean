import Slice.YoungBasis.QuadraticGraph.InDegreeOne
import Slice.YoungBasis.QuadraticGraph.Components
open Finset

namespace Slice

open BigOperators

/-!
# A maximal in-degree-one vertex

When `B₁ ≠ B₂`, some vertex is the head of an edge in exactly one of the two labelled edge sets of
the quadratic product; this file chooses the largest such vertex and records its two properties.
-/

section MaxVertex

variable {n : ℕ} [DecidableEq (Fin n)]

/-- The largest in-degree-one vertex of the quadratic product (a vertex that is the head of an edge
in exactly one of the two labelled edge sets), which exists when `B₁ ≠ B₂`. -/
noncomputable def maxInDegOneVertex
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hBne : B₁ ≠ B₂) : Fin n :=
  Classical.choose (exists_max_inDegOne_of_ne (n := n)
    (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hBne)

lemma maxInDegOneVertex_mem
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hBne : B₁ ≠ B₂) :
    maxInDegOneVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hBne ∈
      inDegOneSet (n := n)
        (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)
        (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second) := by
  classical
  have h :=
    Classical.choose_spec (exists_max_inDegOne_of_ne (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hBne)
  exact h.1

lemma le_maxInDegOneVertex
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hBne : B₁ ≠ B₂)
    {y : Fin n}
    (hy :
      y ∈ inDegOneSet (n := n)
        (labeledEdgeSet (n := n) A₁ B₁ hcard₁ EdgeLabel.first)
        (labeledEdgeSet (n := n) A₂ B₂ hcard₂ EdgeLabel.second)) :
    y ≤ maxInDegOneVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hBne := by
  classical
  have h :=
    Classical.choose_spec (exists_max_inDegOne_of_ne (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hBne)
  exact h.2 _ hy

end MaxVertex

end Slice
