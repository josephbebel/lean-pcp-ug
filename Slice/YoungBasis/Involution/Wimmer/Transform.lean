import Slice.YoungBasis.Involution.Wimmer.Defs
import Slice.YoungBasis.Involution.Transform.Graph
open Finset

namespace Slice

open BigOperators

/-!
# The transform at the Wimmer–Friedgut terminal interval

The reversal permutation `terminalPermWF` of the Wimmer–Friedgut terminal interval
`terminalIntervalWF` is an involution (`terminalPermWF_involutive`) that preserves the interval
(`mem_ItermWF_iff_mem_πtermWF_ItermWF`), so `E ↦ transformEdgeSet ItermWF πtermWF E` is an
involution on labelled edge sets (`transformEdgeSet_involutive_terminalWF`). This is the
involution used for the sign-reversing pairing of quadratic products. The same facts for the
terminal interval of `IntervalState` are in `Slice.YoungBasis.Involution.Terminal.Transform`.
-/

namespace WimmerTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)
variable (hBne : B₁ ≠ B₂)

open scoped Classical

/-- The reversal permutation of the Wimmer–Friedgut terminal interval is an involution. -/
lemma terminalPermWF_involutive :
    Function.Involutive
      (terminalPermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) := by
  classical
  -- `terminalPermWF` is `reverseOnSet` on the terminal interval.
  simpa [terminalPermWF] using
    (reverseOnSet_involutive (n := n)
      (I := terminalIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne))

/-- The reversal permutation `πtermWF` preserves the terminal interval `ItermWF`. -/
lemma mem_ItermWF_iff_mem_πtermWF_ItermWF (x : Fin n) :
    x ∈ ItermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ↔
      πtermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne x ∈
        ItermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  -- `πtermWF = reverseOnSet ItermWF` preserves membership in `ItermWF`.
  simpa [ItermWF, πtermWF, terminalPermWF] using
    (mem_iff_reverseOnSet_mem (n := n)
      (I := terminalIntervalWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
      (x := x))

/-- `transformEdgeSet ItermWF πtermWF` is an involution on labelled edge sets. -/
lemma transformEdgeSet_involutive_terminalWF :
    Function.Involutive
      (transformEdgeSet (n := n)
        (ItermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
        (πtermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)) := by
  classical
  refine transformEdgeSet_involutive (n := n)
    (I := ItermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (π := πtermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (hπ := terminalPermWF_involutive (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) ?_
  intro x
  simpa using
    (mem_ItermWF_iff_mem_πtermWF_ItermWF (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne x)

end

end WimmerTerminal

end Slice

