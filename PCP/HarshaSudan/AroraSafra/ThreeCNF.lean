import Mathlib.Data.Fintype.Basic

namespace PCP.HarshaSudan.AroraSafra

/-- A 3CNF formula over the variable type `V`: a finite clause set, three literals per clause. -/
structure ThreeCNF (V : Type) where
  /-- The clause index type. -/
  Clause : Type
  /-- The clauses form a finite set. -/
  clauseFintype : Fintype Clause
  /-- The variable of clause `c`'s `j`-th literal. -/
  lit : Fin 3 → Clause → V
  /-- The polarity of clause `c`'s `j`-th literal. -/
  pol : Fin 3 → Clause → Bool

attribute [instance] ThreeCNF.clauseFintype

namespace ThreeCNF

variable {V : Type}

/-- `α` satisfies `Φ`: every clause has a literal whose variable carries its polarity.  This is
`PCP.HarshaSudan.AroraSafra.LiteralTrue` read over `Bool`. -/
def Sat (Φ : ThreeCNF V) (α : V → Bool) : Prop :=
  ∀ c : Φ.Clause, ∃ j : Fin 3, α (Φ.lit j c) = Φ.pol j c

end ThreeCNF

/-- A generous bound on the Tseitin 3CNF of a fan-in-two circuit of size `s` on `n` inputs: at most
`n + s + 1` variables (inputs, internal gate wires, the output wire) and at most `3(s+1) + 1`
clauses (three per gate, plus the unit clause forcing the output). -/
def tseitinBound (n s : ℕ) : ℕ := 4 * (n + s) + 4

end PCP.HarshaSudan.AroraSafra
