import Gaussian.Hypercontractivity.Coordinate.EnergyCore

/-!
# Fubini for the product energy

If both product energy integrands of `G` on `ℝ × ℝⁿ` are integrable, Fubini's theorem splits the
product energy into the integrated energies of the two families of sections. This file proves
`MooGaussianCoordinateEnergyProdDecomposition` from the integrability proposition
`MooGaussianCoordinateEnergyProdIntegrable`.
-/

namespace Gaussian

open MeasureTheory Gaussian

noncomputable section

lemma gaussianEnergyProd_leftSection_eq_integral
    {n : ℕ} (G : ℝ × (Fin n → ℝ) → ℝ)
    (hint :
      Integrable (gaussianEnergyProdLeftIntegrand n G)
        ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n))) :
    (∫ y, gaussianEnergyProdLeftSection n G y ∂Gaussian.coordinateGaussian n) =
      ∫ p, gaussianEnergyProdLeftIntegrand n G p
        ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  simpa [gaussianEnergyProdLeftSection, gaussianEnergyProdLeftIntegrand] using
    (MeasureTheory.integral_prod_symm
      (μ := ProbabilityTheory.gaussianReal 0 1)
      (ν := Gaussian.coordinateGaussian n)
      (f := gaussianEnergyProdLeftIntegrand n G)
      hint).symm

lemma gaussianEnergyProd_rightSection_eq_integral
    {n : ℕ} (G : ℝ × (Fin n → ℝ) → ℝ)
    (hint :
      Integrable (gaussianEnergyProdRightIntegrand n G)
        ((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n))) :
    (∫ x, gaussianEnergyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1) =
      ∫ p, gaussianEnergyProdRightIntegrand n G p
        ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  simpa [gaussianEnergyProdRightSection, gaussianEnergyProdRightIntegrand, MeasureTheory.integral_prod] using
    (MeasureTheory.integral_prod
      (μ := ProbabilityTheory.gaussianReal 0 1) (ν := Gaussian.coordinateGaussian n)
      (f := gaussianEnergyProdRightIntegrand n G)
      hint).symm

/-- The integrability proposition `MooGaussianCoordinateEnergyProdIntegrable` implies the energy
decomposition `MooGaussianCoordinateEnergyProdDecomposition`. -/
theorem mooGaussianCoordinateEnergyProdDecomposition_of_integrable
    (hint : MooGaussianCoordinateEnergyProdIntegrable) :
    MooGaussianCoordinateEnergyProdDecomposition := by
  intro n G hGpos hG
  obtain ⟨hleft_int, hright_int⟩ := hint n G hGpos hG
  rw [gaussianEnergyProd_leftSection_eq_integral G hleft_int]
  rw [gaussianEnergyProd_rightSection_eq_integral G hright_int]
  rw [← MeasureTheory.integral_add hleft_int hright_int]
  simp [gaussianEnergyProd_integrand_eq_add]

end

end Gaussian
