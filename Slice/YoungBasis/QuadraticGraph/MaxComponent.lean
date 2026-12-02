import Slice.YoungBasis.QuadraticGraph.MaxInDegOne
open Finset

namespace Slice

open BigOperators

/-!
# The component of the maximal in-degree-one vertex

The connected component of the quadratic graph that contains `maxInDegOneVertex`, the largest
in-degree-one vertex.
-/

section MaxComponent

variable {n : ℕ} [DecidableEq (Fin n)]

/-- The connected component of `quadraticGraph A₁ B₁ A₂ B₂` containing `maxInDegOneVertex`. -/
noncomputable def maxInDegOneComponent
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
    (hBne : B₁ ≠ B₂) : Finset (Fin n) :=
  componentFinset (n := n)
    (quadraticGraph (n := n) A₁ B₁ A₂ B₂ hcard₁ hcard₂ hdisj₁ hdisj₂)
    (maxInDegOneVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hBne)

lemma maxInDegOneVertex_mem_component
    {A₁ B₁ A₂ B₂ : Finset (Fin n)}
    (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
    (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
    (hBne : B₁ ≠ B₂) :
    maxInDegOneVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ hBne ∈
      maxInDegOneComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  simp [maxInDegOneComponent, mem_componentFinset_iff]

end MaxComponent

end Slice
