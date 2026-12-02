import Slice.YoungBasis.Involution.Wimmer.Transform
import Slice.YoungBasis.Involution.Transform.Label
import Slice.YoungBasis.QuadraticGraph.Labels
open Finset

namespace Slice

open BigOperators

/-!
# The interval-reversal transform

The interval-reversal transform on labelled edge sets of quadratic products.

This is the combinatorial part of the Filmus/Wimmer matching involution: given the
Wimmer–Friedgut terminal interval `WimmerTerminal.ItermWF` and its reversal permutation
`WimmerTerminal.πtermWF`, we define `E ↦ E^r` as `transformEdgeSet ItermWF πtermWF E` and prove
that it is an involution and commutes with filtering by label and with unions. The parity, sign
and fixed-point properties are proved elsewhere.
-/

section ReversalTransform

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
variable (hBne : B₁ ≠ B₂)

open scoped Classical

/-- The interval-reversal transform `E ↦ E^r`: `transformEdgeSet` at the Wimmer–Friedgut
terminal interval and its reversal permutation. -/
noncomputable def reversalTransform (E : Finset (LabeledEdge n)) : Finset (LabeledEdge n) :=
  transformEdgeSet (n := n)
    (WimmerTerminal.ItermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (WimmerTerminal.πtermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    E

lemma reversalTransform_involutive :
    Function.Involutive
      (reversalTransform (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) := by
  classical
  -- This is just the involutivity of `transformEdgeSet` at the terminal data.
  intro E
  simpa [reversalTransform] using
    (WimmerTerminal.transformEdgeSet_involutive_terminalWF (n := n)
      (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne E)

lemma reversalTransform_filter_label (E : Finset (LabeledEdge n)) (lab : EdgeLabel) :
    (reversalTransform (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne E).filter (fun e => e.2 = lab) =
      reversalTransform (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne (E.filter (fun e => e.2 = lab)) := by
  classical
  simp [reversalTransform, transformEdgeSet_filter_label]

lemma reversalTransform_union (E₁ E₂ : Finset (LabeledEdge n)) :
    reversalTransform (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne (E₁ ∪ E₂) =
      reversalTransform (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne E₁ ∪
        reversalTransform (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne E₂ := by
  classical
  simp [reversalTransform, transformEdgeSet_union]

end ReversalTransform

end Slice
