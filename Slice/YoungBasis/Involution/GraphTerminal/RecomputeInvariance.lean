import Slice.YoungBasis.Involution.GraphTerminal.Recursion
open Finset

namespace Slice

open BigOperators

/-!
# Congruence of the terminal-interval recursion

In the proof of Theorem 3.1 of Filmus, *Orthogonal basis for functions over a slice of the Boolean
hypercube*, one builds `G^r` by detaching the terminal interval and reversing it, and shows that
rerunning the interval-selection recursion on `G^r` produces the same interval sequence.

This file proves the formal part of that argument: if two edge sets have the same
`initialInterval` and the same `stepInterval` on every nonempty input, then the fuel-bounded
recursion `iterateInterval`, and hence `terminalInterval`, agrees as well. Applying this to the
reversal transform requires showing that the transform preserves `initialInterval` and
`stepInterval`.
-/

namespace GraphTerminal

section

variable {n : ℕ} [DecidableEq (Fin n)]

open scoped Classical

/-! ### `iterateInterval` congruence -/

/-- If `stepInterval E` and `stepInterval E'` agree on every nonempty interval, then so do
`iterateInterval E fuel` and `iterateInterval E' fuel`. -/
lemma iterateInterval_congr_of_stepInterval_congr
    (E E' : Finset (LabeledEdge n))
    (hstep : ∀ (I : Finset (Fin n)) (hI : I.Nonempty),
      stepInterval (n := n) E I hI = stepInterval (n := n) E' I hI) :
    ∀ (fuel : ℕ) (I : Finset (Fin n)),
      iterateInterval (n := n) E fuel I = iterateInterval (n := n) E' fuel I
  | 0, I => by
      simp [iterateInterval]
  | Nat.succ fuel, I => by
      by_cases hEven : Even I.card
      · simp [iterateInterval, hEven]
      · by_cases hI : I.Nonempty
        · have hstepI :
            stepInterval (n := n) E I hI = stepInterval (n := n) E' I hI :=
            hstep I hI
          have ih :
              iterateInterval (n := n) E fuel (stepInterval (n := n) E' I hI) =
                iterateInterval (n := n) E' fuel (stepInterval (n := n) E' I hI) :=
            iterateInterval_congr_of_stepInterval_congr (E := E) (E' := E') hstep fuel
              (stepInterval (n := n) E' I hI)
          simp [iterateInterval, hEven, hI, hstepI, ih]
        · simp [iterateInterval, hEven, hI]

/-! ### `terminalInterval` congruence -/

/-- Edge sets with the same `initialInterval` and the same `stepInterval` have the same
`terminalInterval`. -/
lemma terminalInterval_congr_of_initialInterval_congr_of_stepInterval_congr
    (E E' : Finset (LabeledEdge n))
    (hE : (inDegOneVertices (n := n) E).Nonempty)
    (hE' : (inDegOneVertices (n := n) E').Nonempty)
    (hinit : initialInterval (n := n) E hE = initialInterval (n := n) E' hE')
    (hstep : ∀ (I : Finset (Fin n)) (hI : I.Nonempty),
      stepInterval (n := n) E I hI = stepInterval (n := n) E' I hI) :
    terminalInterval (n := n) E hE = terminalInterval (n := n) E' hE' := by
  classical
  simp [terminalInterval, hinit,
    iterateInterval_congr_of_stepInterval_congr (n := n) (E := E) (E' := E') hstep]

end

end GraphTerminal

end Slice
