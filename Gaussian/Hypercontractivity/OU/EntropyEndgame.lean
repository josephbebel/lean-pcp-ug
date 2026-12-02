import Gaussian.Hypercontractivity.OU.LogSobolevReduction
import Gaussian.Hypercontractivity.OU.SmoothContinuityClosure
import Gaussian.Hypercontractivity.OU.BoundedEndpoint

/-!
# The `L² → L³` estimate from the Euclidean log-Sobolev inequality

Assuming the entropy form `Ent(g) ≤ ½ ∫ Γ(g)/g` of the Euclidean Gaussian log-Sobolev
inequality, this file derives the Gaussian `L² → L³` estimate at `ρ = 1/√2` in three cases: the
`ε`-regularized estimate for smooth `[0,1]`-valued inputs (`MooGaussianAεSmoothInput`), the
estimate for measurable `[0,1]`-valued inputs, and the estimate `E[|U_ρ f|³] ≤ E[f²]^{3/2}` for
bounded measurable inputs. Each is the corresponding square-form result composed with
`mooGaussianEuclideanLogSobolevSq_of_entropyForm`.

`GaussianEuclideanLogSobolevEntropyForm` assumes no integrability and, with Bochner integrals, is
false as stated (see its docstring), so these results are conditional reductions. The
unconditional bounded estimate is `mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- Assuming the Euclidean Gaussian log-Sobolev inequality, the `ε`-regularized `L² → L³`
estimate `‖U_{1/√2} f + ε‖₃ ≤ ‖f + ε‖₂` holds for every smooth input `f` and `ε > 0`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_of_entropyForm
    (hls : GaussianEuclideanLogSobolevEntropyForm) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      (Gaussian.gaussianMean n
          (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z + ε) ^ (3 : ℝ))) ^ (1 / 3 : ℝ) ≤
        (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
  exact
    mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_of_euclideanLogSobolevSq
      (mooGaussianEuclideanLogSobolevSq_of_entropyForm hls)

/-- Assuming the Euclidean Gaussian log-Sobolev inequality,
`E[(U_{1/√2} f)³] ≤ E[f²]^{3/2}` for every measurable `f` with values in `[0,1]`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_entropyForm
    (hls : GaussianEuclideanLogSobolevEntropyForm)
    {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_range : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    Gaussian.gaussianMean n (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z) ^ (3 : ℕ)) ≤
      (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  exact
    mooGaussianOUHypercontractiveSqrtTwoNonneg_range01_of_euclideanLogSobolevSq
      (mooGaussianEuclideanLogSobolevSq_of_entropyForm hls) f hf_meas hf_range

/-- Assuming the Euclidean Gaussian log-Sobolev inequality,
`E[|U_{1/√2} f|³] ≤ E[f²]^{3/2}` for every bounded measurable `f`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_entropyForm_of_bdd
    (hls : GaussianEuclideanLogSobolevEntropyForm) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
      Measurable f →
      (∃ C, ∀ z, |f z| ≤ C) →
      Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
        (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  intro n f hf_meas hf_bdd
  exact
    mooGaussianOUHypercontractiveSqrtTwo_of_euclideanLogSobolevSq_of_bdd_exists
      (mooGaussianEuclideanLogSobolevSq_of_entropyForm hls) f hf_meas hf_bdd

end

end Gaussian
