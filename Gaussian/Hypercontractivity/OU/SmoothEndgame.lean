import Gaussian.Hypercontractivity.OU.LogSobolevClosure

/-!
# The smooth-input estimate given continuity of the profile

Assuming the Euclidean log-Sobolev inequality in square form and continuity of `Φ_ε` on
`[0, log √2]` for smooth inputs, `Φ_ε` is antitone there, which gives the regularized estimate
`‖U_{1/√2} f + ε‖₃ ≤ ‖f + ε‖₂` for smooth inputs `f`. Continuity is proved in
`Gaussian.Hypercontractivity.OU.SmoothContinuityClosure`.

`GaussianEuclideanLogSobolevSq` assumes no integrability and, with Bochner integrals, is false as
stated (see its docstring), so these results are conditional reductions. The unconditional
bounded estimate is `mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- Continuity of the profile on `[0, T]`: for every smooth input `f` and `ε > 0`, `Φ_ε` is
continuous on `[0, T]`. -/
def MooGaussianGrossNelsonSmoothContinuousOn (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ContinuousOn (gaussianΦε n f ε) (Set.Icc (0 : ℝ) T)

/-- Assuming `GaussianEuclideanLogSobolevSq` and continuity of `Φ_ε` on `[0, log √2]`, `Φ_ε` is
antitone on `[0, log √2]` for every smooth input `f` and `ε > 0`. -/
theorem mooGaussianGrossNelsonAntitone_smooth_of_euclideanLogSobolevSq_of_continuousOn
    (hls : GaussianEuclideanLogSobolevSq)
    (hcont : MooGaussianGrossNelsonSmoothContinuousOn (Real.log (Real.sqrt 2))) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      AntitoneOn (gaussianΦε n f ε) (Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2))) := by
  intro n f ε hsmooth hε
  refine antitoneOn_of_deriv_nonpos (D := Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)))
    (convex_Icc _ _) ?_ ?_ ?_
  · exact hcont f ε hsmooth hε
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      simpa [interior_Icc] using ht
    exact
      gaussianΦε_differentiableAt_smooth_of_euclideanLogSobolevSq
        hls f ε hsmooth hε t ht' |>.differentiableWithinAt
  · intro t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      simpa [interior_Icc] using ht
    exact
      mooGaussianGrossNelsonDeriv_nonpos_smooth_of_euclideanLogSobolevSq
        hls f ε hsmooth hε t ht'

/-- Assuming `GaussianEuclideanLogSobolevSq` and continuity of `Φ_ε` on `[0, log √2]`, the
regularized estimate `‖U_{1/√2} f + ε‖₃ ≤ ‖f + ε‖₂` holds for every smooth input `f` and
`ε > 0`. -/
theorem mooGaussianOUHypercontractiveSqrtTwoNonnegEps_smooth_of_euclideanLogSobolevSq_of_continuousOn
    (hls : GaussianEuclideanLogSobolevSq)
    (hcont : MooGaussianGrossNelsonSmoothContinuousOn (Real.log (Real.sqrt 2))) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      (Gaussian.gaussianMean n
          (fun z => (gaussianNoiseOp n (1 / Real.sqrt 2) f z + ε) ^ (3 : ℝ))) ^ (1 / 3 : ℝ) ≤
        (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
  intro n f ε hsmooth hε
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hsmooth.range x).1
  have hA0 :
      0 < gaussianAε n f ε 0 := by
    have hAint :
        Integrable (fun x => (gaussianUε n f ε 0 x) ^ gaussianGrossQ 0) (Gaussian.gaussianPi n) :=
      gaussianAε_integrable_of_smoothInput hsmooth hε
        ⟨le_rfl, log_sqrt_two_nonneg⟩
    exact gaussianAε_pos (n := n) (f := f) (ε := ε) (t := 0) hf_nonneg hε hAint
  have hAT :
      0 < gaussianAε n f ε (Real.log (Real.sqrt 2)) := by
    have hAint :
        Integrable
          (fun x => (gaussianUε n f ε (Real.log (Real.sqrt 2)) x) ^ gaussianGrossQ (Real.log (Real.sqrt 2)))
          (Gaussian.gaussianPi n) :=
      gaussianAε_integrable_of_smoothInput hsmooth hε
        ⟨log_sqrt_two_nonneg, le_rfl⟩
    exact
      gaussianAε_pos (n := n) (f := f) (ε := ε) (t := Real.log (Real.sqrt 2)) hf_nonneg hε hAint
  have hΦ :
      gaussianΦε n f ε (Real.log (Real.sqrt 2)) ≤ gaussianΦε n f ε 0 := by
    have hanti :=
      mooGaussianGrossNelsonAntitone_smooth_of_euclideanLogSobolevSq_of_continuousOn
        hls hcont f ε hsmooth hε
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      constructor
      · rfl
      · exact log_sqrt_two_nonneg
    have hT : Real.log (Real.sqrt 2) ∈ Set.Icc (0 : ℝ) (Real.log (Real.sqrt 2)) := by
      constructor <;> simp [log_sqrt_two_nonneg]
    exact hanti h0 hT log_sqrt_two_nonneg
  have hA :=
    gaussianAε_rpow_le_of_gaussianΦε_le (n := n) (f := f) (ε := ε) hAT hA0 hΦ
  have hleft :
      (gaussianAε n f ε (Real.log (Real.sqrt 2))) ^ (1 / gaussianGrossQ (Real.log (Real.sqrt 2))) =
        (Gaussian.gaussianMean n (fun z =>
          (gaussianNoiseOp n (1 / Real.sqrt 2) f z + ε) ^ (3 : ℝ))) ^ (1 / 3 : ℝ) := by
    rw [gaussianGrossQ_log_sqrt_two]
    congr 1
    unfold gaussianAε gaussianUε ornsteinUhlenbeck'
    congr 1
    funext z
    simp [gaussianGrossQ_log_sqrt_two, exp_neg_log_sqrt_two]
  have hright :
      (gaussianAε n f ε 0) ^ (1 / gaussianGrossQ 0) =
        (Gaussian.gaussianMean n (fun z => (f z + ε) ^ (2 : ℝ))) ^ (1 / 2 : ℝ) := by
    rw [gaussianGrossQ_zero]
    unfold gaussianAε gaussianUε ornsteinUhlenbeck'
    simp [gaussianNoiseOp, Gaussian.gaussianMean, _root_.gaussianMean, gaussianGrossQ_zero]
  rw [hleft, hright] at hA
  exact hA

end

end Gaussian
