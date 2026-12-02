import Slice.YoungBasis.QuadraticGraph.ChosenComponent
import Slice.YoungBasis.QuadraticGraph.DegreeSimple
open Finset

namespace Slice

open BigOperators

/-!
# Degree at the chosen maximal vertex

The vertex `chosenMaxVertex` of the quadratic graph has at most two neighbours
(`card_neighbors_chosenMaxVertex_le_two`), an instance of the degree bound
`card_neighborsFinset_quadratic_le_two` for the union of two matchings.
-/

section ChosenComponentDegree

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

lemma card_neighbors_chosenMaxVertex_le_two (hBne : B₁ ≠ B₂) :
    (neighborsFinset (n := n)
        (quadGraph (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂)
        (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).card ≤ 2 := by
  classical
  simpa [quadGraph] using
    card_neighborsFinset_quadratic_le_two (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂
      (chosenMaxVertex (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)

end ChosenComponentDegree

end Slice
