import Gaussian.Hypercontractivity.Coordinate.ProductSectionsCore

/-!
# Tensorization on `ℝ × ℝⁿ` from three section statements

This file proves the product-space log-Sobolev inequality
`MooGaussianCoordinateEntropyProductTransport` from

1. entropy tensorization on `ℝ × (Fin n → ℝ)` (`MooGaussianCoordinateEntropyTensorizationProd`);
2. the energy decomposition by Fubini (`MooGaussianCoordinateEnergyProdDecomposition`);
3. the one-dimensional and `n`-dimensional log-Sobolev bounds, integrated over the sections
   (`MooGaussianCoordinateSectionEntropyEnergyComparison`).
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The section-wise log-Sobolev comparison: for every positive `C¹` function `G` on `ℝ × ℝⁿ`, the
integral over `y` of the entropies of the sections `z ↦ G (z, y)` is at most the integral of their
energies, and likewise for the sections `w ↦ G (x, w)`.

It is stated for the integrated section entropies and energies: the pointwise log-Sobolev
inequalities for each section do not imply it without integrability of the section entropies and
energies.

No integrability is assumed and the integrals are Bochner integrals (`0` on non-integrable
functions), so the statement is false: at `n = 0` the first comparison is the one-dimensional
log-Sobolev inequality for the single section, which fails for a bounded positive function with
infinite Fisher information (right side `0`, positive entropy). It is used only as a
hypothesis. -/
def MooGaussianCoordinateSectionEntropyEnergyComparison : Prop :=
  ∀ n (G : ℝ × (Fin n → ℝ) → ℝ),
    (∀ p, 0 < G p) →
    ContDiff ℝ 1 G →
    (∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n) ≤
      ∫ y, gaussianEnergyProdLeftSection n G y ∂Gaussian.coordinateGaussian n ∧
    (∫ x, gaussianEntropyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1) ≤
      ∫ x, gaussianEnergyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1

/-- Entropy tensorization, the energy decomposition and the section-wise comparison give the
log-Sobolev inequality for `G` on `ℝ × ℝⁿ`. -/
theorem mooGaussianCoordinateEntropyProductTransport_of_tensorization_sections
    (hent : MooGaussianCoordinateEntropyTensorizationProd)
    (henergy : MooGaussianCoordinateEnergyProdDecomposition)
    (hsec : MooGaussianCoordinateSectionEntropyEnergyComparison)
    {n : ℕ} (G : ℝ × (Fin n → ℝ) → ℝ)
    (hGpos : ∀ p, 0 < G p) (hG : ContDiff ℝ 1 G) :
    gaussianEntropyProd n G ≤
      ∫ p, (1 / 2 : ℝ) *
        (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
          ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
          G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) := by
  have hbase := hent n G hGpos hG
  obtain ⟨hleft, hright⟩ := hsec n G hGpos hG
  calc
    gaussianEntropyProd n G
      ≤
        ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n +
          ∫ x, gaussianEntropyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1 := hbase
    _ ≤
        (∫ y, gaussianEnergyProdLeftSection n G y ∂Gaussian.coordinateGaussian n) +
          (∫ x, gaussianEnergyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1) := by
        linarith
    _ ≤
        ∫ p, (1 / 2 : ℝ) *
          (((deriv (fun z : ℝ => G (z, p.2)) p.1) ^ (2 : ℕ) +
            ∑ j : Fin n, (gradient' (fun y : Fin n → ℝ => G (p.1, y)) p.2 j) ^ (2 : ℕ)) /
            G p) ∂((ProbabilityTheory.gaussianReal 0 1).prod (Gaussian.coordinateGaussian n)) :=
        henergy n G hGpos hG

theorem mooGaussianCoordinateEntropyTensorization_of_sections
    (hent : MooGaussianCoordinateEntropyTensorizationProd)
    (henergy : MooGaussianCoordinateEnergyProdDecomposition)
    (hsec : MooGaussianCoordinateSectionEntropyEnergyComparison) :
    MooGaussianCoordinateEntropyProductTransport := by
  intro n G hGpos hG
  exact mooGaussianCoordinateEntropyProductTransport_of_tensorization_sections
    hent henergy hsec G hGpos hG

theorem mooGaussianEuclideanLogSobolevSq_of_real_tensorization_sections
    (hent : MooGaussianCoordinateEntropyTensorizationProd)
    (henergy : MooGaussianCoordinateEnergyProdDecomposition)
    (hsec : MooGaussianCoordinateSectionEntropyEnergyComparison)
    (hreal : GaussianRealLogSobolevEntropyForm) :
    GaussianEuclideanLogSobolevSq := by
  exact
    mooGaussianEuclideanLogSobolevSq_of_real_and_productTransport hreal
      (mooGaussianCoordinateEntropyTensorization_of_sections hent henergy hsec)

end

end Gaussian
