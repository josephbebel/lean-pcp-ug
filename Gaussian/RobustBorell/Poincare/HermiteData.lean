import Gaussian.Calculus.Gradient.Basic
import Gaussian.Measure.Basic
import Gaussian.Measure.ExpectedValue
import Gaussian.Hermite.Multi.Coeff
import Gaussian.Hermite.Multi.Index

/-!
# Hermite/Poincaré hypotheses on a Gaussian-space function

The structures `HermitePoincareData` and `HermiteAffineData` collect the hypotheses on a function
`v` under which the correlated Poincaré inequality `poincare_gradient_correlated` applies:
`L²` membership of `v` and of its partial derivatives, the identity between `E[∂ᵢv]` and the
degree-one Hermite coefficient, and the Hermite coefficients of `∂ᵢv` in terms of those of `v`.
The file also defines the affine approximation `affineOfExpectedGradient v`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

/-- The affine function `x ↦ ⟨x, E[∇v]⟩ + E[v]` built from the expected gradient and the mean of
`v`. -/
def affineOfExpectedGradient (v : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => (∑ i : Fin n, x i * expectedGradient (n := n) v i) + expectedValue (n := n) v

/-- A coordinate projection belongs to Gaussian `L²`. -/
lemma memLp_coord_gaussianPi (i : Fin n) :
    MemLp (fun x : Fin n → ℝ => x i) 2 (gaussianPi n) := by
  have hid : MemLp (fun x : ℝ => x) 2 (ProbabilityTheory.gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  change MemLp (fun x : Fin n → ℝ => x i) 2
    (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
  simpa [Function.comp_def] using
    hid.comp_measurePreserving
      (MeasureTheory.measurePreserving_eval (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) i)

/-- Hypotheses on `v` for the correlated Poincaré inequality: `v` and each partial derivative
`∂ᵢv` are in Gaussian `L²` (`memLp`, `gradMemLp`); `E[∂ᵢv]` equals the Hermite coefficient of `v`
at the unit multi-index `eᵢ` (`deg1`); and the Hermite coefficients of `∂ᵢv` satisfy
`ĉ(∂ᵢv, α) = √(αᵢ + 1) · ĉ(v, α + eᵢ)` (`gradCoeff`). -/
structure HermitePoincareData (n : ℕ) (v : (Fin n → ℝ) → ℝ) where
  memLp : MemLp v 2 (gaussianPi n)
  gradMemLp : ∀ i : Fin n, MemLp (fun x => gradient' v x i) 2 (gaussianPi n)
  deg1 : ∀ i : Fin n,
    expectedGradient (n := n) v i =
      hermiteCoeff (n := n) v (unitMultiIndex (n := n) i)
  gradCoeff : ∀ i : Fin n, ∀ α : Fin n → ℕ,
    hermiteCoeff (n := n) (fun x => gradient' v x i) α =
      Real.sqrt (α i + 1 : ℝ) *
        hermiteCoeff (n := n) v (addUnit (n := n) α i)

/--
`HermitePoincareData` plus measurability of `v` and integrability of
`(v - affineOfExpectedGradient v)²`, the hypotheses needed to compose the affine approximation
with `stdNormalCDF`.
-/
structure HermiteAffineData (n : ℕ) (v : (Fin n → ℝ) → ℝ) extends
    HermitePoincareData n v where
  measurable : Measurable v
  affineResidualIntegrable : Integrable
    (fun x : Fin n → ℝ => (v x - affineOfExpectedGradient (n := n) v x) ^ 2)
    (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

end

end Gaussian.RobustBorell
