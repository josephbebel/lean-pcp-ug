import Slice.YoungBasis.Involution.Terminal.State
import Slice.YoungBasis.Involution.Terminal.Props
import Slice.YoungBasis.Involution.Basic
open Finset

namespace Slice

open BigOperators

/-!
# Terminal interval of the matching involution

Given the quadratic graph of two matchings `(A₁,B₁)` and `(A₂,B₂)` with `B₁ ≠ B₂`, this file
starts the interval-selection recursion at the chosen component (`startState`), takes its terminal
state (`terminalState`) and interval (`terminalInterval`), and defines the reversal permutation
`terminalPerm = reverseOnSet (terminalInterval …)`, which is an involution
(`terminalPerm_involutive`). The transforms built from this permutation are in
`Slice.YoungBasis.Involution.Terminal.Transform`.
-/

section TerminalInterval

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-- The starting interval state: use the entire chosen component. -/
noncomputable def startState (hBne : B₁ ≠ B₂) :
    IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ :=
  by
    classical
    let y : Fin n :=
      Classical.choose
        (chosenComponent_has_inDegOneVertex (n := n)
          (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    have hy :
        y ∈ inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ ∧
          y ∈ chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne :=
      Classical.choose_spec
        (chosenComponent_has_inDegOneVertex (n := n)
          (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)
    have hyIn :
        y ∈ inDegOneVertices (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ := hy.1
    have hyC :
        y ∈ chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂ hBne := hy.2
    refine ⟨chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne, ?_⟩
    refine ⟨y, ?_⟩
    exact (mem_inDegOneVerticesIn_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂
      (I := chosenComponent (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)).2
      ⟨hyC, hyIn⟩

/-- The terminal state `IntervalState.terminal` of the recursion started at `startState`, at which
`IntervalState.step` returns `none`. -/
noncomputable def terminalState (hBne : B₁ ≠ B₂) :
    IntervalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂) hcard₁ hcard₂ :=
  IntervalState.terminal (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ (startState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)

/-- The finset of vertices of the terminal interval. -/
noncomputable def terminalInterval (hBne : B₁ ≠ B₂) : Finset (Fin n) :=
  (terminalState (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne).I

/-- The permutation `reverseOnSet` of the terminal interval, which reverses the order of its
elements and fixes every other vertex. -/
noncomputable def terminalPerm (hBne : B₁ ≠ B₂) : Equiv.Perm (Fin n) :=
  reverseOnSet (n := n) (terminalInterval (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
    hcard₁ hcard₂ hdisj₁ hdisj₂ hBne)

/-- The reversal permutation `terminalPerm` is an involution. -/
lemma terminalPerm_involutive (hBne : B₁ ≠ B₂) :
    Function.Involutive (terminalPerm (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ hBne) := by
  classical
  simpa [terminalPerm] using
    (reverseOnSet_involutive (n := n)
      (I := terminalInterval (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ hBne))

end TerminalInterval

end Slice
