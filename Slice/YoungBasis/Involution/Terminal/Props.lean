import Slice.YoungBasis.Involution.Terminal.State
open Finset

namespace Slice

open BigOperators

/-!
# Structural lemmas for `intervalStep`

When a step of the interval-selection recursion succeeds, the new interval is contained in the old
one with the chosen maximal vertex removed (`intervalStep_subset_erase_of_eq_some`), so its
cardinality is strictly smaller (`intervalStep_card_lt_of_eq_some`). These statements are about
the finset-valued step `intervalStep`; `Slice.YoungBasis.Involution.Terminal.FixedPoint` transfers
them to `IntervalState.step`.
-/

section TerminalProps

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-- If a step from `I` returns `J`, then `J ⊆ I.erase M`, where `M` is the chosen maximal vertex
of `I`. -/
lemma intervalStep_subset_erase_of_eq_some
    (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I)).Nonempty)
    {J : Finset (Fin n)}
    (hJ :
      intervalStep (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = some J) :
    J ⊆ I.erase
      (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI) := by
  classical
  rcases
      (intervalStep_eq_some_iff (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI (J := J)).1 hJ with ⟨hI', rfl⟩
  -- `chosenComponentIn` always stays within its ambient finset.
  simpa using
    IntervalState.chosenComponentIn_subset (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂
      (I := I.erase
        (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI))
      (hI := hI')

/-- If a step from `I` returns `J`, then `J.card < I.card`. -/
lemma intervalStep_card_lt_of_eq_some
    (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I)).Nonempty)
    {J : Finset (Fin n)}
    (hJ :
      intervalStep (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = some J) :
    J.card < I.card := by
  classical
  have hsub :=
    intervalStep_subset_erase_of_eq_some (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I hI (J := J) hJ
  have hMmem :
      chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI ∈ I :=
    IntervalState.chosenMaxVertexIn_mem (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I hI
  have hcard_erase :
      (I.erase
        (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
          hcard₁ hcard₂ hdisj₁ hdisj₂ I hI)).card < I.card :=
    Finset.card_erase_lt_of_mem hMmem
  exact lt_of_le_of_lt (Finset.card_le_card hsub) hcard_erase

end TerminalProps

end Slice
