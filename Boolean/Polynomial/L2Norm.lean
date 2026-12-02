import Boolean.Polynomial.Basic

/-!
# The `L²` norm of a multilinear polynomial

`polyL2NormSq p = Σ_S c_S²`.
-/

namespace Boolean
/-- The sum of squared coefficients `Σ_S c_S²` of a multilinear polynomial. It equals
`E[p(X)²]` when the coordinates `Xᵢ` are independent with mean 0 and variance 1. -/
noncomputable def polyL2NormSq {n : ℕ} (p : MultilinearPoly n) : ℝ :=
  ∑ S : Finset (Fin n), (p.coeff S)^2
end Boolean
