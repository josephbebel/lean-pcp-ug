import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Logarithmic scales for PCP parameters

Shared definitions of the logarithmic and inverse-error scales (`log₂ n`, `(ln n)^α`, `1/ε`) in
which PCP theorems state query complexity, alphabet size and error. Logarithms are taken of
`max n 2`, so they are positive for every `n`.
-/

namespace PCP
section

noncomputable section

/-- The base-2 logarithm `log₂ (max n 2)` of the input size `n`. -/
def logInputSize (n : ℕ) : ℝ :=
  Real.log (((Nat.max n 2 : ℕ) : ℝ)) / Real.log 2

/-- The power `(ln (max n 2))^α` of the natural logarithm of `n`. -/
def logPowerScale (α : ℝ) (n : ℕ) : ℝ :=
  Real.rpow (Real.log (((Nat.max n 2 : ℕ) : ℝ))) α

/-- The natural logarithm `ln (max N 2)` of a size parameter `N`. -/
def logNatSize (N : ℕ) : ℝ :=
  Real.log (((Nat.max N 2 : ℕ) : ℝ))

/-- The inverse-error scale `1 / ε` used in low-error PCP statements. -/
def inverseErrorScale (ε : ℝ) : ℝ :=
  1 / ε

end

end
end PCP
