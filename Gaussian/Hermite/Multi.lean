import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-! # Multivariate Hermite polynomials

The product Hermite polynomial `H_α(x) = ∏ᵢ h_{αᵢ}(xᵢ)` on `ℝⁿ` for a multi-index
`α : Fin n → ℕ`, built from mathlib's probabilists' Hermite polynomials. -/

namespace Gaussian
/-- The multivariate Hermite polynomial `H_α(x) = ∏ᵢ h_{αᵢ}(xᵢ)`, where `h_k` is the `k`-th
univariate probabilists' Hermite polynomial.

mathlib's `Polynomial.hermite` uses the probabilists' convention, with recurrence
`h_{n+1}(x) = x·h_n(x) - h_n'(x)`. -/
noncomputable def hermiteMulti (α : Fin n → ℕ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, Polynomial.aeval (x i) (Polynomial.hermite (α i))

/-- `H_0 = 1`. -/
lemma hermiteMulti_zero (x : Fin n → ℝ) : hermiteMulti (0 : Fin n → ℕ) x = 1 := by
  simp only [hermiteMulti, Pi.zero_apply, Polynomial.hermite_zero, map_one, Finset.prod_const_one]
end Gaussian
