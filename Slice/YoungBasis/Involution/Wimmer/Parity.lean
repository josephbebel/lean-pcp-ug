import Slice.YoungBasis.Involution.Wimmer.Properties
open Finset

namespace Slice

open BigOperators

/-!
# Wimmer–Friedgut terminal interval: parity

Two properties of the Wimmer–Friedgut interval recursion of
`Slice.YoungBasis.Involution.Wimmer.Recursion`, restated from
`Slice.YoungBasis.Involution.Wimmer.Properties`: the start interval is nonempty
(`startIntervalWF_nonempty'`) and the terminal interval has an even number of vertices
(`terminalIntervalWF_card_even'`).
-/

namespace WimmerTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-- The start interval of the Wimmer–Friedgut recursion is nonempty. -/
lemma startIntervalWF_nonempty' (hBne : B₁ ≠ B₂) :
    (startIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).Nonempty :=
  startIntervalWF_nonempty (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

/-- The Wimmer–Friedgut terminal interval has an even number of vertices. -/
lemma terminalIntervalWF_card_even' (hBne : B₁ ≠ B₂) :
    Even
      (terminalIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).card :=
  terminalIntervalWF_card_even (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

end

end WimmerTerminal

end Slice

