import PCP.BenSassonSudan.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Univariate Algebraic CSPs

This file formalizes Definition 3 of Ben-Sasson--Sudan, *Simple PCPs with Poly-log Rate and
Query Complexity*: univariate algebraic constraint satisfaction problems. The conference version
gives only a proof sketch for Theorem 9, the construction theorem for these instances, and
explicitly defers its full proof; the construction is formalized in
`PCP.BenSassonSudan.Theorem9`.

The constraint is represented by an `MvPolynomial` so that the individual
degree and total remaining-degree conditions in Definition 3 remain visible.
The sought assignment is a univariate `Polynomial`; no construction or
runtime witness is bundled into the instance.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

open scoped BigOperators

/-- An affine map used by Definition 3 of Ben-Sasson--Sudan. -/
structure AffineMap (F : Type*) where
  slope : F
  offset : F

namespace AffineMap

variable {F : Type*} [Field F]

/-- Evaluation of an affine map. -/
def eval (a : AffineMap F) (x : F) : F := a.slope * x + a.offset

end AffineMap

/-- Definition 3: a univariate algebraic CSP instance with `k` affine
neighborhood maps.

The first variable of `C` has degree at most `|H|`; the remaining variables
carry total degree at most three.  These are the paper's coordinatewise and
remaining-variable bounds, rather than a total-degree surrogate over all
`k + 1` variables.

Definition 3 of the paper additionally calls `C` *multi-linear* in the
remaining variables.  That extra clause is recorded separately as
`UnivariateAlgebraicCSP.Multilinear` rather than as a field, because it is
strictly stronger than what the paper's own construction produces and than
what the rest of the argument uses:

* the characteristic-two coloring arithmetization enforces membership in the
  color alphabet with the factor `X * (X + 1)`, which has degree two in the
  reflected query variable, so the concrete instance built in
  `PCP.BenSassonSudan.Coloring.CSP` is *not* literally multilinear;
* every degree computation that uses the instance
  (`natDegree_constraintPolynomial_le_four_mul_card`, hence the `deg(P_B) ≤ 4|H|` bound of
  Section 5) uses only `firstDegree` and `remainingTotalDegree`.

As a field, multilinearity would make the structure uninstantiable by the paper's
construction. -/
structure UnivariateAlgebraicCSP (k : ℕ) where
  F : Type*
  [fieldF : Field F]
  [fintypeF : Fintype F]
  [decidableEqF : DecidableEq F]
  H : Finset F
  affine : Fin k → AffineMap F
  C : MvPolynomial (Fin (k + 1)) F
  firstDegree : C.degreeOf (0 : Fin (k + 1)) ≤ (H.card : WithBot ℕ)
  remainingTotalDegree : ∀ m ∈ C.support, ∑ i : Fin k, m i.succ ≤ 3

namespace UnivariateAlgebraicCSP

attribute [instance] fieldF fintypeF decidableEqF

variable {k : ℕ} (P : UnivariateAlgebraicCSP k)

/-- The literal multilinearity clause of Definition 3: every non-index variable
of the constraint occurs with degree at most one.  See the note on
`UnivariateAlgebraicCSP` for why this is a predicate and not a field. -/
def Multilinear : Prop := ∀ i : Fin k, P.C.degreeOf i.succ ≤ (1 : WithBot ℕ)

/-- The argument vector supplied to the constraint polynomial by a candidate
assignment polynomial.  The first coordinate is the constraint point itself;
the remaining coordinates are the assignment evaluated at the affine
neighborhood points. -/
def evalArgs (A : Polynomial P.F) (x : P.F) : Fin (k + 1) → P.F :=
  Fin.cons x (fun i => A.eval ((P.affine i).eval x))

/-- A polynomial assignment `A` satisfies the instance: `deg A ≤ |H|` and the constraint
polynomial vanishes at `evalArgs A x` for every `x ∈ H`. -/
def Satisfies (A : Polynomial P.F) : Prop :=
  A.natDegree ≤ P.H.card ∧
    ∀ x : P.F, x ∈ P.H →
      MvPolynomial.eval (P.evalArgs A x) P.C = 0

/-- The instance is satisfiable: some polynomial assignment satisfies it. -/
def Accepts : Prop := ∃ A : Polynomial P.F, P.Satisfies A

end UnivariateAlgebraicCSP

end
end
end PCP.BenSassonSudan
