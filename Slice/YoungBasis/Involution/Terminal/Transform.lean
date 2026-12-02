import Slice.YoungBasis.Involution.Interval
import Slice.YoungBasis.Involution.Transform.Graph
open Finset

namespace Slice

open BigOperators

/-!
# The transform at the terminal interval

The edge transform `transformEdgeSet` of `Slice.YoungBasis.Involution.Transform.Graph`,
specialized to the terminal interval `terminalInterval` and its reversal permutation
`terminalPerm` from `Slice.YoungBasis.Involution.Interval`. The main facts are that the reversal
preserves the interval and that the resulting edge and edge-set transforms are involutions; these
are used in the cancellation argument for same-degree orthogonality.
-/

section TerminalTransform

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-- The terminal interval of the interval-selection recursion (`terminalInterval`). -/
noncomputable def Iterm (hBne : B₁ ≠ B₂) : Finset (Fin n) :=
  terminalInterval (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

/-- The reversal permutation of the terminal interval (`terminalPerm`). -/
noncomputable def πterm (hBne : B₁ ≠ B₂) : Equiv.Perm (Fin n) :=
  terminalPerm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

lemma πterm_involutive (hBne : B₁ ≠ B₂) :
    Function.Involutive (πterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) := by
  classical
  simpa [πterm] using
    terminalPerm_involutive (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne

lemma mem_Iterm_iff_mem_πterm_Iterm (hBne : B₁ ≠ B₂) (x : Fin n) :
    x ∈ Iterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne ↔
      πterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne x ∈
        Iterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := by
  classical
  -- `πterm` is `reverseOnSet Iterm`, hence preserves membership in `Iterm`.
  simpa [Iterm, πterm, terminalPerm, terminalInterval] using
    (mem_iff_reverseOnSet_mem (n := n)
      (I := terminalInterval (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
      (x := x))

lemma transformEdge_involutive_terminal (hBne : B₁ ≠ B₂) :
    Function.Involutive
      (transformEdge (n := n)
        (Iterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
        (πterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)) := by
  classical
  refine transformEdge_involutive (n := n)
    (I := Iterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (π := πterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (hπ := πterm_involutive (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) ?_
  intro x
  -- Membership in `Iterm` is preserved by `πterm`.
  simpa [Iterm, πterm] using
    (mem_Iterm_iff_mem_πterm_Iterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne x)

/-- The edge-set transform at the terminal interval and its reversal is an involution. -/
lemma transformEdgeSet_involutive_terminal (hBne : B₁ ≠ B₂) :
    Function.Involutive
      (transformEdgeSet (n := n)
        (Iterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
        (πterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)) := by
  classical
  refine transformEdgeSet_involutive (n := n)
    (I := Iterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (π := πterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    (hπ := πterm_involutive (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) ?_
  intro x
  simpa [Iterm, πterm] using
    (mem_Iterm_iff_mem_πterm_Iterm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne x)

end TerminalTransform

end Slice
