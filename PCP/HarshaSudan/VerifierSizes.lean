import Mathlib.Data.Nat.Log

namespace PCP.HarshaSudan

/-- Number of independently encoded field-coefficient slots in the computational answer layout. -/
def hsAnswerCoeffCount (r d gridSize : ℕ) : ℕ :=
  1 + (d + 1) ^ 2 + (r * gridSize * d + 1) ^ r

/-- An explicit bit budget for the three finite answer variants.  The extra two bits dominate
the three-way tag, while the remaining factor bounds every polynomial coefficient box. -/
def hsAnswerBitBudget (f r d gridSize : ℕ) : ℕ :=
  2 + hsAnswerCoeffCount r d gridSize * f

/-- The number of points of `𝔽^{m+1}` at which the constraint `C_x` reads the bundled polynomial
`p`: the paper's `k ≈ (m+2)(h+1)`. -/
def gapPCSQueryCount (m h : ℕ) : ℕ := (m + 2) + 6 + m * h + 1

/-- The bound `(m+2)(sψ + 4h + 5⌊log₂(q-1)⌋ + 16) + 5` on the size of the circuit of `C_x`, proved
in `size_gapPCSConstraintCircuit_le`; see errata 1 and 2 in the module docstring for why it has
the `log q` and `|supp ψ̂|` terms that the paper's "size of the same order as `k`" omits. -/
def gapPCSCircuitSizeBound (m h q sψ : ℕ) : ℕ :=
  (m + 2) * (sψ + 4 * h + 5 * Nat.log 2 (q - 1) + 16) + 5

namespace AroraSudan

/-- The payload has enough coefficient slots for a field answer, a bivariate degree-`d`
polynomial, or a univariate degree-`D` polynomial. -/
def composedAnswerCoeffCount (d D : ℕ) : ℕ :=
  max 1 (max ((d + 1) ^ 2) (D + 1))

/-- Two tag bits followed by equal-width field-coefficient slots. -/
def composedAnswerBitBudget (f d D : ℕ) : ℕ :=
  2 + composedAnswerCoeffCount d D * f

end AroraSudan
end PCP.HarshaSudan
