import PCP.BenSassonSudan.DeBruijn.Embedding
import Mathlib.Tactic

/-!
# The two successors of a wrapped de Bruijn vertex are distinct

The SAT-to-coloring step of Theorem 9 of Ben-Sasson–Sudan routes paths through the wrapped de
Bruijn graph. This file proves the local fact that the two successors of a vertex (cyclic shift,
and cyclic shift followed by toggling the first bit) are distinct
(`wrappedDeBruijnNeighbor_zero_ne_one`).
-/

namespace PCP.BenSassonSudan
section

noncomputable section

theorem cyclicShift_ne_toggleFirst_cyclicShift {k : ℕ} [NeZero k]
    (w : Fin k → Bool) :
    cyclicShift w ≠ toggleFirst (cyclicShift w) := by
  intro h
  have hfirst := congrFun h (firstBit : Fin k)
  rw [toggleFirst_eq_not] at hfirst
  cases hbit : cyclicShift w (firstBit : Fin k) <;> simp [hbit] at hfirst

/-- The two wrapped de Bruijn successors used by the local coloring predicate
are distinct at every vertex. -/
theorem wrappedDeBruijnNeighbor_zero_ne_one {k m : ℕ} [NeZero k] [NeZero m]
    (v : WrappedDeBruijnVertex k m) :
    wrappedDeBruijnNeighbor false v ≠ wrappedDeBruijnNeighbor true v := by
  intro h
  have hfirst := congrArg Prod.fst h
  simpa only [wrappedDeBruijnNeighbor_fst, Bool.false_eq_true, ↓reduceIte] using
    (cyclicShift_ne_toggleFirst_cyclicShift v.1 hfirst)

end
end
end PCP.BenSassonSudan
