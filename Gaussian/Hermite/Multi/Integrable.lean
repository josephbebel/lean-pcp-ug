import Gaussian.Hermite.Multi
import Gaussian.Hermite.Integrable
import Gaussian.Measure.Basic

/-!
# Integrability of multivariate Hermite polynomials

Every product Hermite polynomial `H_α` is integrable against the standard Gaussian measure on
`ℝⁿ`.
-/

namespace Gaussian
open Polynomial ProbabilityTheory MeasureTheory
/-- Multivariate Hermite polynomials are integrable against the product Gaussian measure.

Each factor `h_{αᵢ}` is integrable by `hermite_integrable_gaussianReal`, and a product of
coordinatewise integrable functions is integrable for the product measure
(`Integrable.fintype_prod`). -/
lemma hermiteMulti_integrable_gaussianPi (α : Fin n → ℕ) :
    Integrable (hermiteMulti α) (_root_.gaussianPi n) := by
  unfold hermiteMulti _root_.gaussianPi
  exact Integrable.fintype_prod (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun i x => aeval x (hermite (α i))) (fun i => hermite_integrable_gaussianReal (α i))
end Gaussian
