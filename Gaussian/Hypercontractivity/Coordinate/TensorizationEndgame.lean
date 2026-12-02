import Gaussian.Hypercontractivity.Coordinate.Tensorization
import Gaussian.Hypercontractivity.Coordinate.Endgame

/-!
# Hypercontractivity at `ρ = 1/√2` from one dimension and tensorization

This file derives the `(2,3)`-hypercontractive bound `E[|T_ρ f|³] ≤ (E[f²])^{3/2}` at
`ρ = 1/√2` from the one-dimensional Gaussian log-Sobolev inequality and the tensorization step.
-/

namespace Gaussian

open MeasureTheory Gaussian

noncomputable section

/-- From the one-dimensional log-Sobolev inequality and tensorization:
`E[(T_ρ f)³] ≤ (E[f²])^{3/2}` at `ρ = 1/√2` for every measurable `[0,1]`-valued `f`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_oneDim_and_tensorization
    (h1 : MooGaussianCoordinateLogSobolevEntropyOneDim)
    (htensor : MooGaussianCoordinateEntropyTensorization)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  exact
    mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_coordinate
      (mooGaussianCoordinateLogSobolevEntropyForm_of_oneDim_and_tensorization h1 htensor)
      f hf_meas hf_range

/-- From the one-dimensional log-Sobolev inequality and tensorization:
`E[|T_ρ f|³] ≤ (E[f²])^{3/2}` at `ρ = 1/√2` for every bounded measurable `f`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_oneDim_and_tensorization_of_bdd
    (h1 : MooGaussianCoordinateLogSobolevEntropyOneDim)
    (htensor : MooGaussianCoordinateEntropyTensorization) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
      Measurable f →
      (∃ C, ∀ z, |f z| ≤ C) →
      Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
        (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  intro n f hf_meas hf_bdd
  exact
    mooGaussianOUHypercontractiveSqrtTwo_of_coordinate_of_bdd
      (mooGaussianCoordinateLogSobolevEntropyForm_of_oneDim_and_tensorization h1 htensor)
      f hf_meas hf_bdd

end

end Gaussian
