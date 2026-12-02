import Slice.YoungBasis.Involution.Wimmer.Recursion
open Finset

namespace Slice

open BigOperators

/-!
# Wimmer–Friedgut terminal interval: definitions

Short names for the terminal interval `terminalIntervalWF` and the reversal permutation
`terminalPermWF` of the Wimmer–Friedgut recursion (defined in
`Slice.YoungBasis.Involution.Wimmer.Recursion`): `ItermWF` and `πtermWF`.
-/

namespace WimmerTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-- The Wimmer–Friedgut terminal interval, `terminalIntervalWF`. -/
noncomputable abbrev ItermWF (hBne : B₁ ≠ B₂) : Finset (Fin n) :=
  terminalIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

/-- The reversal permutation of the Wimmer–Friedgut terminal interval, `terminalPermWF`. -/
noncomputable abbrev πtermWF (hBne : B₁ ≠ B₂) : Equiv.Perm (Fin n) :=
  terminalPermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

end

end WimmerTerminal

end Slice
