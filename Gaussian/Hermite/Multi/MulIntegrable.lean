import Gaussian.Measure.Mean
import Gaussian.Hermite.Integrable

/-!
# Integrability of products of multivariate Hermite polynomials

The product `H_α H_β` of two multivariate Hermite polynomials is integrable against the standard
Gaussian measure on `ℝⁿ`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory
/-- `x ↦ H_α(x) H_β(x)` is integrable for the standard Gaussian measure on `ℝⁿ`: it is a product
over coordinates of the integrable functions `h_{αᵢ} h_{βᵢ}`. -/
lemma hermiteMulti_mul_integrable_gaussianPi (α β : Fin n → ℕ) :
    Integrable (fun x => hermiteMulti (n := n) α x * hermiteMulti (n := n) β x) (_root_.gaussianPi n) := by
  -- Reduce to a product of univariate integrable functions.
  unfold hermiteMulti _root_.gaussianPi
  have h_integrand :
      (fun x : Fin n → ℝ =>
          (∏ i : Fin n, aeval (x i) (hermite (α i))) *
            (∏ i : Fin n, aeval (x i) (hermite (β i)))) =
        (fun x : Fin n → ℝ =>
          ∏ i : Fin n, (aeval (x i) (hermite (α i)) * aeval (x i) (hermite (β i)))) := by
    funext x
    simp [Finset.prod_mul_distrib]
  rw [h_integrand]
  exact Integrable.fintype_prod (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun i x => aeval x (hermite (α i)) * aeval x (hermite (β i)))
    (fun i => hermite_mul_integrable_gaussianReal (α i) (β i))
end Gaussian
