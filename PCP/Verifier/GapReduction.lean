import Mathlib.Basic.Real.Basic

/-!
# Gap-preserving reductions

A gap-preserving reduction maps instances of one maximization problem to instances of another,
sending instances of value at least a completeness threshold to instances of value at least the
target's completeness threshold, and likewise for the soundness thresholds. The definition does
not depend on how instances are represented, so reductions between Unique Games, MAX-3LIN and
other problems compose with `GapReduction.comp`.
-/

namespace PCP

universe u v w

/-- A maximization problem: a type of instances with a real-valued optimum `value`. -/
structure GapProblem where
  Instance : Type u
  value : Instance → ℝ

/--
A gap-preserving reduction from problem `P` to problem `Q` with thresholds `(cP, sP)` and
`(cQ, sQ)`: a map `reduce` on instances such that `cP ≤ P.value I` implies
`cQ ≤ Q.value (reduce I)`, and `P.value I ≤ sP` implies `Q.value (reduce I) ≤ sQ`.
-/
structure GapReduction
    (P : GapProblem.{u}) (Q : GapProblem.{v})
    (cP sP cQ sQ : ℝ) where
  reduce : P.Instance → Q.Instance
  completeness :
    ∀ I, cP ≤ P.value I → cQ ≤ Q.value (reduce I)
  soundness :
    ∀ I, P.value I ≤ sP → Q.value (reduce I) ≤ sQ

namespace GapReduction

variable {P : GapProblem.{u}}
variable {Q' : GapProblem.{v}} {R' : GapProblem.{w}}
variable {cP sP cQ sQ cR sR : ℝ}

/-- Composition of gap-preserving reductions whose intermediate thresholds match. -/
def comp
    (R₁ : GapReduction P Q' cP sP cQ sQ)
    (R₂ : GapReduction Q' R' cQ sQ cR sR) :
    GapReduction P R' cP sP cR sR where
  reduce := fun I => R₂.reduce (R₁.reduce I)
  completeness := by
    intro I hI
    exact R₂.completeness (R₁.reduce I) (R₁.completeness I hI)
  soundness := by
    intro I hI
    exact R₂.soundness (R₁.reduce I) (R₁.soundness I hI)

end GapReduction

end PCP
