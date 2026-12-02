import Gaussian.Hypercontractivity.Coordinate.ProductSectionsCore
import Gaussian.Entropy.ChainRule

/-!
# Gaussian entropy tensorization from the generic product statement

The entropy of a function on `ℝ × ℝⁿ` under `γ₁ ⊗ γₙ`, and its section entropies, are
definitionally the generic product-measure expressions of `Gaussian.Entropy.ChainRule`. So the
generic tensorization inequality `ProductEntropyTensorizationGeneric` for the pair
`(γ₁, γₙ)` gives the Gaussian tensorization statement
`MooGaussianCoordinateEntropyTensorizationProd`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

lemma gaussianEntropyProd_eq_generic
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) :
    gaussianEntropyProd n G =
      productEntropyGeneric
        (ProbabilityTheory.gaussianReal 0 1) (Gaussian.coordinateGaussian n) G := by
  rfl

lemma gaussianEntropyProdLeftSection_eq_generic
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    gaussianEntropyProdLeftSection n G y =
      productEntropyLeftSectionGeneric
        (ProbabilityTheory.gaussianReal 0 1) G y := by
  rfl

lemma gaussianEntropyProdRightSection_eq_generic
    (n : ℕ) (G : ℝ × (Fin n → ℝ) → ℝ) (x : ℝ) :
    gaussianEntropyProdRightSection n G x =
      productEntropyRightSectionGeneric
        (Gaussian.coordinateGaussian n) G x := by
  rfl

/-- For fixed `n`, generic entropy tensorization for `(γ₁, γₙ)` gives
`Ent(G) ≤ ∫ Ent(G(·, y)) dγₙ(y) + ∫ Ent(G(x, ·)) dγ₁(x)` for every positive `C¹` function `G`
on `ℝ × ℝⁿ`. -/
theorem mooGaussianCoordinateEntropyTensorizationProd_at_of_generic
    {n : ℕ}
    (hgen :
      ProductEntropyTensorizationGeneric
        (ProbabilityTheory.gaussianReal 0 1) (Gaussian.coordinateGaussian n)) :
    ∀ (G : ℝ × (Fin n → ℝ) → ℝ),
      (∀ p, 0 < G p) →
      ContDiff ℝ 1 G →
      gaussianEntropyProd n G ≤
        ∫ y, gaussianEntropyProdLeftSection n G y ∂Gaussian.coordinateGaussian n +
        ∫ x, gaussianEntropyProdRightSection n G x ∂ProbabilityTheory.gaussianReal 0 1 := by
  intro G hGpos hG
  have hmeas : Measurable G := hG.continuous.measurable
  have hbase := hgen G hGpos hmeas
  simpa [gaussianEntropyProd_eq_generic, gaussianEntropyProdLeftSection_eq_generic,
    gaussianEntropyProdRightSection_eq_generic] using hbase

/-- Generic entropy tensorization `ProductEntropyTensorizationGeneric` for the pair
`(gaussianReal 0 1, coordinateGaussian n)`, for every `n`. A universal claim over all positive
measurable functions, used as a hypothesis. -/
def MooGaussianEntropyTensorizationGeneric : Prop :=
  ∀ n,
    ProductEntropyTensorizationGeneric
      (ProbabilityTheory.gaussianReal 0 1) (Gaussian.coordinateGaussian n)

/-- Generic entropy tensorization for every pair `(γ₁, γₙ)` implies the Gaussian tensorization
statement `MooGaussianCoordinateEntropyTensorizationProd`. -/
theorem mooGaussianCoordinateEntropyTensorizationProd_of_genericCurried
    (hgen : MooGaussianEntropyTensorizationGeneric) :
    MooGaussianCoordinateEntropyTensorizationProd := by
  intro n G hGpos hG
  exact mooGaussianCoordinateEntropyTensorizationProd_at_of_generic (hgen n) G hGpos hG

end

end Gaussian
