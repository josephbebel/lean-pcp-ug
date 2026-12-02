import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype

/-!
# The sign hypercube `{−1,1}^ι`

The two-element type `Sign` with its coercion to `ℝ`, the hypercube `Ω ι = ι → Sign`, and the
uniform average over it.
-/

namespace Boolean.Hypercube

open scoped BigOperators

/-- The sign type `{−1,1}`. -/
inductive Sign
  | neg
  | pos
  deriving DecidableEq, Inhabited

instance : Fintype Sign where
  elems := {.neg, .pos}
  complete x := by
    cases x <;> simp

/-- The real value of a sign: `pos ↦ 1`, `neg ↦ -1`. -/
def signToReal : Sign → ℝ
  | .pos => 1
  | .neg => -1

instance : CoeTC Sign ℝ where
  coe := signToReal

/-- The (literal) hypercube `{−1,1}^ι` as functions `ι → Sign`. -/
abbrev Ω (ι : Type*) := ι → Sign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance : Fintype (Ω ι) := by
  delta Ω
  infer_instance

/-- Uniform average over the finite hypercube `{−1,1}^ι`. -/
noncomputable def avg (f : Ω ι → ℝ) : ℝ :=
  (1 : ℝ) / (Fintype.card (Ω ι)) * ∑ x : Ω ι, f x

end Boolean.Hypercube
