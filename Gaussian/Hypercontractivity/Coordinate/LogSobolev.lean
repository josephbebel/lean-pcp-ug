import Gaussian.Hypercontractivity.OU.LogSobolevReduction
import Gaussian.Entropy.Coordinate

/-!
# Euclidean log-Sobolev inequality from the coordinate one

This file transfers the Gaussian log-Sobolev inequality from the coordinate model `Fin n → ℝ` to
Euclidean Gaussian space, in the form `Ent(v²) ≤ 2 ∫ Γ(v)`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The coordinate log-Sobolev inequality implies the Euclidean one, `Ent(v²) ≤ 2 ∫ Γ(v)`. -/
theorem mooGaussianEuclideanLogSobolevSq_of_coordinate
    (hcoord : GaussianCoordinateLogSobolevEntropyForm) :
    GaussianEuclideanLogSobolevSq := by
  exact
    mooGaussianEuclideanLogSobolevSq_of_entropyForm
      (gaussianEuclideanLogSobolevEntropyForm_of_coordinate hcoord)
