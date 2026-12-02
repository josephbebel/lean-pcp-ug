import Slice.YoungBasis.QuadraticGraph.IntervalSelection
open Finset

namespace Slice

open BigOperators

/-!
# Interval-selection recursion

One step of an interval-selection procedure on the quadratic graph of two matchings, built from
the selection functions of `Slice.YoungBasis.QuadraticGraph.IntervalSelection`.

Given a vertex finset `I` that contains an `inDegOne` vertex, a step
- chooses a maximal eligible vertex `M` of `I` (one reachable from an `inDegOne` vertex),
- removes `M`, and
- if the remainder still contains an `inDegOne` vertex, returns the connected component of the
  remainder containing its maximal eligible vertex; otherwise it stops.

`intervalStep` is this step, returning `none` when the procedure stops, and
`intervalStep_eq_none_iff`, `intervalStep_eq_some_iff` characterize its two outcomes. The iteration
itself is `IntervalState.iterate` in `Slice.YoungBasis.Involution.Terminal.State`.
-/

section Recursion

variable {n : ℕ} [DecidableEq (Fin n)]
variable {A₁ B₁ A₂ B₂ : Finset (Fin n)}
variable (hcard₁ : A₁.card = B₁.card) (hcard₂ : A₂.card = B₂.card)
variable (hdisj₁ : Disjoint A₁ B₁) (hdisj₂ : Disjoint A₂ B₂)

open scoped Classical

/-- One step of the interval-selection recursion at `I`: remove the chosen maximal eligible vertex
`M` of `I`; if `I.erase M` still contains an `inDegOne` vertex, return the chosen component of
`I.erase M`, and otherwise return `none` (the recursion stops). -/
noncomputable def intervalStep (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I)).Nonempty) :
    Option (Finset (Fin n)) :=
  let M :=
    chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
      hcard₁ hcard₂ hdisj₁ hdisj₂ I hI
  let I' := I.erase M
  if hI' :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I')).Nonempty
  then
    some
      (chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I' hI')
  else
    none

lemma intervalStep_eq_none_iff (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I)).Nonempty) :
    intervalStep (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = none ↔
      ¬ (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂
            (I := I.erase
              (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ I hI))).Nonempty := by
  classical
  simp [intervalStep]

lemma intervalStep_eq_some_iff (I : Finset (Fin n))
    (hI :
      (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ (I := I)).Nonempty) {J : Finset (Fin n)} :
    intervalStep (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
        hcard₁ hcard₂ hdisj₁ hdisj₂ I hI = some J ↔
      ∃ hI' :
        (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂
              (I := I.erase
                (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂ I hI))).Nonempty,
        J =
          chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
            hcard₁ hcard₂ hdisj₁ hdisj₂
            (I.erase
              (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂ hdisj₁ hdisj₂ I hI))
            hI' := by
  classical
  constructor
  · intro h
    have :
        ∃ hI' :
          (inDegOneVerticesIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                hcard₁ hcard₂
                (I := I.erase
                  (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                    hcard₁ hcard₂ hdisj₁ hdisj₂ I hI))).Nonempty,
          chosenComponentIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
              hcard₁ hcard₂ hdisj₁ hdisj₂
              (I.erase
                (chosenMaxVertexIn (n := n) (A₁ := A₁) (B₁ := B₁) (A₂ := A₂) (B₂ := B₂)
                  hcard₁ hcard₂ hdisj₁ hdisj₂ I hI))
              hI' = J := by
      simpa [intervalStep] using h
    rcases this with ⟨hI', hJ⟩
    exact ⟨hI', hJ.symm⟩
  · rintro ⟨hI', rfl⟩
    simp [intervalStep, hI']

end Recursion

end Slice
