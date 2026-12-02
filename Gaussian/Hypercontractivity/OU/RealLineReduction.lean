import Gaussian.Hypercontractivity.Coordinate.TensorizationEndgame
import Gaussian.Entropy.RealLine

/-!
# Reduction of the coordinate log-Sobolev inequality to the real line

The one-dimensional coordinate Gaussian log-Sobolev inequality (on `Fin 1 → ℝ`) follows from the
log-Sobolev inequality `Ent(h) ≤ ½ ∫ h'²/h` for the standard Gaussian `gaussianReal 0 1` on `ℝ`.
Combined with tensorization, the real-line inequality then gives the Euclidean log-Sobolev
inequality in square form and the bounded Gaussian `L² → L³` estimate at `ρ = 1/√2`.

The hypotheses `GaussianRealLogSobolevEntropyForm` and
`MooGaussianCoordinateEntropyTensorization` are universal statements taken as hypotheses;
`GaussianRealLogSobolevEntropyForm` assumes no integrability and is false as stated (see its
docstring). The unconditional bounded estimate is
`mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- The real-line Gaussian log-Sobolev inequality implies its one-coordinate version on
`Fin 1 → ℝ`. -/
theorem mooGaussianCoordinateLogSobolevEntropyOneDim_of_real
    (hreal : GaussianRealLogSobolevEntropyForm) :
    MooGaussianCoordinateLogSobolevEntropyOneDim := by
  intro g hg_pos hg_smooth
  let h : ℝ → ℝ := fun z => g (fun _ : Fin 1 => z)
  have hEqg : g = fun x : Fin 1 → ℝ => h (x 0) := by
    funext x
    dsimp [h]
    have hx : (fun _ : Fin 1 => x 0) = x := by
      funext i
      fin_cases i
      rfl
    rw [hx]
  have hh_pos : ∀ z, 0 < h z := by
    intro z
    exact hg_pos (fun _ : Fin 1 => z)
  have hh_smooth : ContDiff ℝ 1 h := by
    let c : ℝ → Fin 1 → ℝ := fun z _ => z
    have hc : ContDiff ℝ 1 c := by
      refine contDiff_pi.2 ?_
      intro i
      convert (contDiff_id : ContDiff ℝ 1 id) using 1
      ext z
      rfl
    exact hg_smooth.comp hc
  have hbase := hreal h hh_pos hh_smooth
  rw [← gaussianEntropyCoord_one_eq_real h] at hbase
  calc
    gaussianEntropyCoord 1 g = gaussianEntropyCoord 1 (fun x : Fin 1 → ℝ => h (x 0)) := by
        rw [hEqg]
    _ ≤
        ∫ z, (1 / 2 : ℝ) * ((deriv h z) ^ (2 : ℕ) / h z) ∂ProbabilityTheory.gaussianReal 0 1 := hbase
    _ = ∫ x : Fin 1 → ℝ,
          (1 / 2 : ℝ) *
            ((∑ i : Fin 1, (gradient' g x i) ^ (2 : ℕ)) / g x) ∂Gaussian.coordinateGaussian 1 := by
          simpa [hEqg] using (coordinateGaussian_one_energy_eq_real h).symm

/-- The real-line log-Sobolev inequality and coordinate tensorization imply the Euclidean Gaussian
log-Sobolev inequality `Ent(v²) ≤ 2 ∫ |∇v|²` in every dimension. -/
theorem mooGaussianEuclideanLogSobolevSq_of_real_and_tensorization
    (hreal : GaussianRealLogSobolevEntropyForm)
    (htensor : MooGaussianCoordinateEntropyTensorization) :
    GaussianEuclideanLogSobolevSq := by
  exact
    mooGaussianEuclideanLogSobolevSq_of_oneDim_and_tensorization
      (mooGaussianCoordinateLogSobolevEntropyOneDim_of_real hreal) htensor

/-- The real-line log-Sobolev inequality and coordinate tensorization imply the Gaussian
`L² → L³` estimate `E[|U_{1/√2} f|³] ≤ E[f²]^{3/2}` for every bounded measurable `f`. -/
theorem mooGaussianOUHypercontractiveSqrtTwo_of_real_and_tensorization_of_bdd
    (hreal : GaussianRealLogSobolevEntropyForm)
    (htensor : MooGaussianCoordinateEntropyTensorization) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ),
      Measurable f →
      (∃ C, ∀ z, |f z| ≤ C) →
      Gaussian.gaussianMean n (fun z => |gaussianNoiseOp n (1 / Real.sqrt 2) f z| ^ (3 : ℕ)) ≤
        (Gaussian.gaussianMean n (fun z => (f z) ^ (2 : ℕ))) ^ (3 / 2 : ℝ) := by
  exact
    mooGaussianOUHypercontractiveSqrtTwo_of_oneDim_and_tensorization_of_bdd
      (mooGaussianCoordinateLogSobolevEntropyOneDim_of_real hreal) htensor

end

end Gaussian
