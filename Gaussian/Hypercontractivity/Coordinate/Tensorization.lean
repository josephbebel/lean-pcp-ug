import Gaussian.Hypercontractivity.Coordinate.Induction

/-!
# Log-Sobolev inequality by tensorization

This file derives the Gaussian log-Sobolev inequality on `Fin n → ℝ` in every dimension from

1. the one-dimensional inequality (`MooGaussianCoordinateLogSobolevEntropyOneDim`);
2. the tensorization step from dimensions `1` and `n` to `n + 1`
   (`MooGaussianCoordinateEntropyTensorization`).
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The Gaussian log-Sobolev inequality in entropy form on `Fin 1 → ℝ`:
`MooGaussianCoordinateLogSobolevEntropyFormAt 1`. -/
def MooGaussianCoordinateLogSobolevEntropyOneDim : Prop :=
  MooGaussianCoordinateLogSobolevEntropyFormAt 1

/-- Tensorization of the Gaussian log-Sobolev inequality: for every `n`, the inequality in
dimensions `1` and `n` implies it in dimension `n + 1`. -/
def MooGaussianCoordinateEntropyTensorization : Prop :=
  ∀ n,
    MooGaussianCoordinateLogSobolevEntropyFormAt 1 →
    MooGaussianCoordinateLogSobolevEntropyFormAt n →
    MooGaussianCoordinateLogSobolevEntropyFormAt (n + 1)

theorem mooGaussianCoordinateLogSobolevEntropyStep_of_tensorization
    (h1 : MooGaussianCoordinateLogSobolevEntropyOneDim)
    (htensor : MooGaussianCoordinateEntropyTensorization) :
    MooGaussianCoordinateLogSobolevEntropyStep := by
  intro n hn
  exact htensor n h1 hn

/-- The one-dimensional inequality and the tensorization step give the coordinate log-Sobolev
inequality in every dimension. -/
theorem mooGaussianCoordinateLogSobolevEntropyForm_of_oneDim_and_tensorization
    (h1 : MooGaussianCoordinateLogSobolevEntropyOneDim)
    (htensor : MooGaussianCoordinateEntropyTensorization) :
    GaussianCoordinateLogSobolevEntropyForm := by
  have hstep : MooGaussianCoordinateLogSobolevEntropyStep :=
    mooGaussianCoordinateLogSobolevEntropyStep_of_tensorization h1 htensor
  rw [mooGaussianCoordinateLogSobolevEntropyForm_iff_forall]
  exact mooGaussianCoordinateLogSobolevEntropyFormAt_of_zero_and_step
    mooGaussianCoordinateLogSobolevEntropyFormAt_zero hstep

theorem mooGaussianEuclideanLogSobolevSq_of_oneDim_and_tensorization
    (h1 : MooGaussianCoordinateLogSobolevEntropyOneDim)
    (htensor : MooGaussianCoordinateEntropyTensorization) :
    GaussianEuclideanLogSobolevSq := by
  exact
    mooGaussianEuclideanLogSobolevSq_of_coordinate
      (mooGaussianCoordinateLogSobolevEntropyForm_of_oneDim_and_tensorization h1 htensor)

end

end Gaussian
