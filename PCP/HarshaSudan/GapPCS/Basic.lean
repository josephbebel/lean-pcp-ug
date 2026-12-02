import Mathlib.Algebra.MvPolynomial.Degrees
import PCP.BGHSV05.Arithmetization
import Probability.Events.Basic

/-!
# Definition 9: the Gap Polynomial Constraint Satisfaction problem `GapPCS`

> Prahladh Harsha, Madhu Sudan, *Small PCPs with low query complexity*, ECCC TR00-061.

This file formalizes **Definition 9** (§3.2), the promise problem
`GapPCS_{ε,m,b,q}`.

## Modeling notes

* `m, b, q, d, k, s, t` are explicit `ℕ` parameters and `ε : ℝ`. There are no asymptotics: the
  paper's `b(n)`-bounds on `d, k, s` become ordinary `≤` hypotheses or fields.
* "An algebraic constraint, given by an algebraic circuit `A_j` of size `s` on `k` inputs" is
  modeled as a `PCP.BGHSV05.AlgCircuit F k` (the de Bruijn-indexed straight-line-program
  model of the module `PCP.BGHSV05.Arithmetization`), with its `.size` bounded by `s`, rather than
  as a plain function.
* The satisfied fraction is phrased via `Probability.eventProb` over the finite index type
  `Fin t`, as a probability rather than a raw count, so that `IsNo`'s `≤ ε` reads as the paper's
  "at most `ε(n)·t` of the constraints ... are satisfied".
* `𝔽` is a field of size `q(n)`. `F` is a `Type*` parameter of `GapPCSInstance` with `[Field F]`,
  and there is no `card_eq : Fintype.card F = q` field: Definition 9 fixes `q` as a parameter of
  the problem `GapPCS_{ε,m,b,q}`, not as a datum of the instance (just as `b` is a parameter of the
  problem while `d, k, s ≤ b(n)` are per-instance bounds). Nothing in this file needs
  `Fintype F`.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

noncomputable section

/-! ## Definition 9 (§3.2): the promise problem `GapPCS_{ε,m,b,q}` -/

/-- **Definition 9** (§3.2): an instance `(1^n, d, k, s, 𝔽; C_1, …, C_t)` of
`GapPCS_{ε,m,b,q}`: `t` constraints, each an algebraic circuit of size at most `s` on `k` points
of `F^m`. The degree bound `d` is an argument of `IsYes` and `IsNo` rather than a field, and the
bounds `d, k, s ≤ b(n)` are hypotheses where they are needed. -/
structure GapPCSInstance (F : Type*) [Field F] (m k s t : ℕ) where
  /-- The constraint circuits `A_1, …, A_t`, each an algebraic circuit on `k` inputs. -/
  A : Fin t → PCP.BGHSV05.AlgCircuit F k
  /-- Each circuit has size at most `s`. -/
  A_size_le : ∀ j, (A j).size ≤ s
  /-- The variable names `x_1^{(j)}, …, x_k^{(j)} ∈ F^m` for each constraint `j`. -/
  x : Fin t → Fin k → (Fin m → F)

namespace GapPCSInstance

variable {F : Type*} [Field F] {m k s t : ℕ} (I : GapPCSInstance F m k s t)

/-- Constraint `C_j` is satisfied by `p`: `A_j(p(x_1^{(j)}), …, p(x_k^{(j)})) = 0`
(§3.2). -/
def SatisfiesAt (p : MvPolynomial (Fin m) F) (j : Fin t) : Prop :=
  (I.A j).eval (fun i => MvPolynomial.eval (I.x j i) p) = 0

/-- `p` satisfies every constraint of `I`. -/
def Satisfies (p : MvPolynomial (Fin m) F) : Prop :=
  ∀ j, I.SatisfiesAt p j

/-- **YES-instances** (§3.2): there exists a polynomial `p` of degree at most `d`
satisfying every constraint. -/
def IsYes (d : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin m) F, p.totalDegree ≤ d ∧ I.Satisfies p

/-- The fraction of constraints `C_1, …, C_t` satisfied by `p`, as a probability over the uniform
distribution on `Fin t` (see the module docstring). -/
def satisfiedFraction (p : MvPolynomial (Fin m) F) : ℝ :=
  Probability.eventProb (I.SatisfiesAt p)

/-- **NO-instances** (§3.2): every polynomial `p` of degree at most `d` satisfies at
most an `ε(n)`-fraction of the constraints. -/
def IsNo (d : ℕ) (ε : ℝ) : Prop :=
  ∀ p : MvPolynomial (Fin m) F, p.totalDegree ≤ d → I.satisfiedFraction p ≤ ε

end GapPCSInstance

end
end
end PCP.HarshaSudan
