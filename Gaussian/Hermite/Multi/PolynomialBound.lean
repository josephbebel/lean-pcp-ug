import Gaussian.Hermite.Multi
import Gaussian.Hermite.PolynomialBound

/-!
# Polynomial growth of multivariate Hermite polynomials

There is a constant `C > 0` with `‖H_α(x)‖ ≤ C ∏ᵢ (1 + |xᵢ|^{αᵢ})` for all `x ∈ ℝⁿ`.
-/

namespace Gaussian
open Polynomial Gaussian Gaussian.Hermite

/-- **Multivariate Hermite polynomial bound**: there is `C > 0` such that
`‖H_α(x)‖ ≤ C * ∏_i (1 + |x_i|^{α_i})` for all `x`.

The constant is the product of the univariate constants from `hermite_polynomial_bound`. -/
lemma hermiteMulti_polynomial_bound (α : Fin n → ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℝ, ‖hermiteMulti α x‖ ≤ C * ∏ i, (1 + |x i|^(α i)) := by
  have h_bounds : ∀ i, ∃ Ci : ℝ, 0 < Ci ∧ ∀ y, |aeval y (hermite (α i))| ≤ Ci * (1 + |y|^(α i)) :=
    fun i => hermite_polynomial_bound (α i)
  choose C hC using h_bounds
  use ∏ i : Fin n, C i
  constructor
  · exact Finset.prod_pos (fun i _ => (hC i).1)
  · intro x
    unfold hermiteMulti
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ i : Fin n, |aeval (x i) (hermite (α i))|
        ≤ ∏ i : Fin n, C i * (1 + |x i|^(α i)) :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => (hC i).2 (x i))
      _ = (∏ i : Fin n, C i) * ∏ i : Fin n, (1 + |x i|^(α i)) := Finset.prod_mul_distrib
end Gaussian
