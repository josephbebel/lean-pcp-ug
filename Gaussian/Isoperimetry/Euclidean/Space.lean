import Gaussian.Isoperimetry.Euclidean.LinearFunctional
import Gaussian.Isoperimetry.Euclidean.Distance
import Gaussian.Isoperimetry.Euclidean.HalfspaceMeasure
import Gaussian.Isoperimetry.Euclidean.HalfspaceThickening

/-!
# Euclidean Gaussian space

The space `GaussianSpaceEuc n` (`ℝⁿ` with the L2 metric) with its standard Gaussian measure
`gaussianMeasureEuc n`, and the measurable equivalence with the coordinate model `Fin n → ℝ`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

open Classical


/-! #### Euclidean Gaussian space and measure -/

/-- `ℝⁿ` with the Euclidean metric (Lean's `EuclideanSpace`), the ambient space for
thickenings in the Gaussian isoperimetric inequality. -/
abbrev GaussianSpaceEuc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The standard Gaussian measure on `GaussianSpaceEuc n`. -/
noncomputable abbrev gaussianMeasureEuc (n : ℕ) : MeasureTheory.Measure (GaussianSpaceEuc n) :=
  gaussianPiEuclidean n

/-- For measurable `A`, `gaussianMeasureEuc n A` is the product Gaussian measure of the preimage of
`A` in `Fin n → ℝ`. -/
lemma gaussianMeasureEuc_apply {n : ℕ} (A : Set (GaussianSpaceEuc n))
    (hA : MeasurableSet A) :
    gaussianMeasureEuc n A =
      (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
        ((MeasurableEquiv.toLp 2 (Fin n → ℝ)) ⁻¹' A) := by
  unfold gaussianMeasureEuc gaussianPiEuclidean
  exact MeasureTheory.Measure.map_apply
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable hA

/-- The standard Gaussian measure on `Fin n → ℝ` (coordinate model). -/
noncomputable abbrev coordinateGaussian (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

/-- The measurable equivalence between `GaussianSpaceEuc n` and `Fin n → ℝ`. -/
abbrev euclideanToCoord (n : ℕ) : (Fin n → ℝ) ≃ᵐ GaussianSpaceEuc n :=
  MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)

/-- `gaussianMeasureEuc n` is the pushforward of `coordinateGaussian n` through `euclideanToCoord`. -/
lemma gaussianMeasureEuc_eq_map (n : ℕ) :
    gaussianMeasureEuc n = (coordinateGaussian n).map (euclideanToCoord n) := rfl

end Gaussian
