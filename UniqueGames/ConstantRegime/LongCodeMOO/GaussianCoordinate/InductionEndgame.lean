import Gaussian.Hypercontractivity.Coordinate.Induction
import Gaussian.Hypercontractivity.Coordinate.Endgame

/-!
# UniqueGames.ConstantRegime.LongCodeMOO.GaussianCoordinate.InductionEndgame

Gaussian O-U endpoint consequences of the dimension-zero entropy form and coordinate
tensorization step. The final variants use the dimension-zero theorem to require only
the coordinate step.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory Gaussian

noncomputable section

theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_coordinate_zero_and_step
    (h0 : MooGaussianCoordinateLogSobolevEntropyFormAt 0)
    (hstep : MooGaussianCoordinateLogSobolevEntropyStep)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  exact
    mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_coordinate
      (mooGaussianCoordinateLogSobolevEntropyForm_of_zero_and_step h0 hstep)
      f hf_meas hf_range

theorem mooGaussianOUHypercontractiveSqrtTwo_of_coordinate_zero_and_step_of_bdd
    (h0 : MooGaussianCoordinateLogSobolevEntropyFormAt 0)
    (hstep : MooGaussianCoordinateLogSobolevEntropyStep) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
      Measurable f →
      (∃ C, ∀ z, |f z| ≤ C) →
      Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
        (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  intro n f hf_meas hf_bdd
  exact
    mooGaussianOUHypercontractiveSqrtTwo_of_coordinate_of_bdd
      (mooGaussianCoordinateLogSobolevEntropyForm_of_zero_and_step h0 hstep)
      f hf_meas hf_bdd

theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_coordinate_step
    (hstep : MooGaussianCoordinateLogSobolevEntropyStep)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  exact
    mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_coordinate_zero_and_step
      mooGaussianCoordinateLogSobolevEntropyFormAt_zero hstep f hf_meas hf_range

theorem mooGaussianOUHypercontractiveSqrtTwo_of_coordinate_step_of_bdd
    (hstep : MooGaussianCoordinateLogSobolevEntropyStep) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
      Measurable f →
      (∃ C, ∀ z, |f z| ≤ C) →
      Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
        (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  intro n f hf_meas hf_bdd
  exact
    mooGaussianOUHypercontractiveSqrtTwo_of_coordinate_zero_and_step_of_bdd
      mooGaussianCoordinateLogSobolevEntropyFormAt_zero hstep f hf_meas hf_bdd

end

end UniqueGames.ConstantRegime
