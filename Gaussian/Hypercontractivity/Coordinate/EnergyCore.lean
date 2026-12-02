import Gaussian.Hypercontractivity.Coordinate.ProductSectionsCore

/-!
# Gaussian energy integrands on a product space

The energy integrands `½ |∂G|² / G` of a positive function `G` on `ℝ × ℝⁿ`, split into the first
coordinate and the remaining coordinates, and the proposition that both are integrable for the
standard Gaussian measure.
-/

namespace Gaussian

open MeasureTheory Gaussian

noncomputable section

/-- The first-coordinate energy integrand `½ |∂_z G(z, y)|² / G(z, y)` at `p = (z, y)`. -/
def gaussianEnergyProdLeftIntegrand
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) / G p)

/-- The energy integrand `½ |∇_y G(z, y)|² / G(z, y)` of the remaining coordinates at
`p = (z, y)`. -/
def gaussianEnergyProdRightIntegrand
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) (p : ℝ × (Fin n → ℝ)) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) / G p)

/-- The proposition that, for every `n` and every positive `C¹` function `G` on `ℝ × ℝⁿ`, both
energy integrands are integrable for the standard Gaussian measure.  It is not true without growth
conditions on `G` (for `G = exp(x⁴)` the left integrand is not integrable), so a result assuming
it holds vacuously. -/
def MooGaussianCoordinateEnergyProdIntegrable : Prop :=
  ∀ n (G : ℝ × (Fin n → ℝ) → ℝ),
    (∀ p, 0 < G p) →
    ContDiff ℝ 1 G →
    Integrable (gaussianEnergyProdLeftIntegrand n G)
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) ∧
    Integrable (gaussianEnergyProdRightIntegrand n G)
      ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n))

lemma gaussianEnergyProd_integrand_eq_add
    {n : ℕ} (G : ℝ × (Fin n → ℝ) → ℝ) :
    (fun p =>
      gaussianEnergyProdLeftIntegrand n G p + gaussianEnergyProdRightIntegrand n G p) =
      (fun p => (1 / 2 : ℝ) *
        (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
          ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) / G p)) := by
  funext p
  by_cases hGp : G p = 0
  · simp [gaussianEnergyProdLeftIntegrand, gaussianEnergyProdRightIntegrand, hGp]
  · dsimp [gaussianEnergyProdLeftIntegrand, gaussianEnergyProdRightIntegrand]
    field_simp [hGp]

end

end Gaussian
