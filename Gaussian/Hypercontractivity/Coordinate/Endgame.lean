import Gaussian.Hypercontractivity.Coordinate.LogSobolev
import Gaussian.Hypercontractivity.OU.EntropyEndgame

/-!
# Hypercontractivity at `ρ = 1/√2` from the coordinate log-Sobolev inequality

Assuming the Gaussian log-Sobolev inequality on `Fin n → ℝ`
(`GaussianCoordinateLogSobolevEntropyForm`), this file derives the `(2,3)`-hypercontractive bound
`E[|T_ρ f|³] ≤ (E[f²])^{3/2}` at `ρ = 1/√2` for measurable `[0,1]`-valued `f` and for bounded
measurable `f`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- Assuming the coordinate log-Sobolev inequality, `E[(T_ρ f)³] ≤ (E[f²])^{3/2}` at `ρ = 1/√2` for
every measurable `[0,1]`-valued `f`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_coordinate
    (hcoord : GaussianCoordinateLogSobolevEntropyForm)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  exact
    mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_entropyForm
      (gaussianEuclideanLogSobolevEntropyForm_of_coordinate hcoord) f hf_meas hf_range

/-- Assuming the coordinate log-Sobolev inequality, `E[|T_ρ f|³] ≤ (E[f²])^{3/2}` at `ρ = 1/√2` for
every bounded measurable `f`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_coordinate_of_bdd
    (hcoord : GaussianCoordinateLogSobolevEntropyForm) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
      Measurable f →
      (∃ C, ∀ z, |f z| ≤ C) →
      Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
        (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  intro n f hf_meas hf_bdd
  exact
    mooGaussianOUHypercontractiveSqrtTwo_of_entropyForm_of_bdd
      (gaussianEuclideanLogSobolevEntropyForm_of_coordinate hcoord) f hf_meas hf_bdd
