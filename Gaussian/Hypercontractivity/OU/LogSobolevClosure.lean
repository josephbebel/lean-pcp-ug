import Gaussian.Hypercontractivity.Aeps.RawSmoothStep
import Gaussian.Hypercontractivity.Aeps.IntegralClosure
import Gaussian.Hypercontractivity.Aeps.CancellationPowered
import Gaussian.Hypercontractivity.Aeps.AnalyticReduction
import Gaussian.Hypercontractivity.Aeps.DominationReduction

/-!
# The Gross–Nelson inequality for smooth inputs from log-Sobolev

Assuming the square form `Ent(v²) ≤ 2 ∫ |∇v|²` of the Euclidean Gaussian log-Sobolev inequality
(`GaussianEuclideanLogSobolevSq`), this file proves for every smooth input `f`
(`MooGaussianAεSmoothInput`), `ε > 0` and `t ∈ (0, log √2)`:

* the local step: for some `D`, `A_ε'(t) = q'(t) E[u^q log u] - q(t)(q(t)-1) D` and
  `Ent(u^q) ≤ (q(t)²/2) D`, where `u = P_t f + ε`;
* hence the differential inequality `q A_ε' ≤ q' A_ε log A_ε`;
* hence `Φ_ε' ≤ 0`, together with differentiability and continuity of `Φ_ε` at `t`.

`GaussianEuclideanLogSobolevSq` assumes no integrability and, with Bochner integrals, is false as
stated (see its docstring), so these results are conditional reductions. The unconditional
bounded estimate is `mooGaussianOUHypercontractiveSqrtTwo_of_bdd_exists_theorem`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

/-- For a smooth input `f`, `ε > 0` and `t ∈ [0, T]`, the function `(P_t f + ε)^{q(t)}` is
integrable for the Gaussian measure. -/
lemma gaussianAε_integrable_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t T : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hε : 0 < ε)
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Integrable (fun x => (gaussianUε n f ε t x) ^ gaussianGrossQ t) (Gaussian.gaussianPi n) := by
  have hu_cont : Continuous (gaussianUε n f ε t) := by
    refine (ornsteinUhlenbeck'_continuous t f hsmooth.smooth.continuous ?_).add continuous_const
    intro x
    have hx := hsmooth.range x
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hmeas : AEStronglyMeasurable (fun x => (gaussianUε n f ε t x) ^ gaussianGrossQ t) (Gaussian.gaussianPi n) := by
    have hq_nonneg : 0 ≤ gaussianGrossQ t := by
      linarith [gaussianGrossQ_one_lt t]
    exact ((Real.continuous_rpow_const hq_nonneg).comp hu_cont).aestronglyMeasurable
  have : IsProbabilityMeasure (Gaussian.gaussianPi n) := inferInstance
  refine Integrable.of_bound hmeas ((1 + ε) ^ gaussianGrossQ T) ?_
  filter_upwards with x
  have hu_range := ornsteinUhlenbeck'_range_01 (n := n) (f := f) (hf := hsmooth.range) t x
  have hu_nonneg : 0 ≤ gaussianUε n f ε t x := by
    dsimp [gaussianUε]
    linarith
  have hu_le : gaussianUε n f ε t x ≤ 1 + ε := by
    dsimp [gaussianUε]
    linarith
  have hq_nonneg : 0 ≤ gaussianGrossQ t := by
    linarith [gaussianGrossQ_one_lt t]
  have hq_le3 : gaussianGrossQ t ≤ gaussianGrossQ T := gaussianGrossQ_le_of_le ht.2
  rw [Real.norm_eq_abs, abs_of_nonneg]
  · calc
      (gaussianUε n f ε t x) ^ gaussianGrossQ t
          ≤ (1 + ε) ^ gaussianGrossQ t := by
            exact Real.rpow_le_rpow hu_nonneg hu_le hq_nonneg
      _ ≤ (1 + ε) ^ gaussianGrossQ T := by
            exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ε) hq_le3
  · exact Real.rpow_nonneg hu_nonneg _

/-- Assuming `GaussianEuclideanLogSobolevSq`: the local smooth step. For a smooth input `f`,
`ε > 0` and `t ∈ (0, log √2)`, with `u = P_t f + ε` and `q = q(t)`, there are `A'` and `D` with
`A_ε'(t) = A'`, `A' = q' E[u^q log u] - q(q-1) D` and `Ent(u^q) ≤ (q²/2) D`. -/
theorem mooGaussianAεLocalSmoothStep_theorem_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
        ∃ A' D,
          HasDerivAt (gaussianAε n f ε) A' t ∧
          A' =
            deriv gaussianGrossQ t *
              gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
            gaussianGrossQ t * (gaussianGrossQ t - 1) * D ∧
          gaussianGrossEntropy n (gaussianUε n f ε t) (gaussianGrossQ t) ≤
            ((gaussianGrossQ t) ^ 2 / 2) * D :=
  by
    exact
      mooGaussianAεLocalSmoothStep_of_generatorLocalSmoothStep
        (mooGaussianAεGeneratorLocalSmoothStep_of_smoothSteps
          mooGaussianAεSmoothRawDerivativeStep_theorem
          mooGaussianAεSmoothGeneratorCancellationStep_theorem
          (mooGaussianAεSmoothLogSobolevStep_of_euclideanLogSobolevSq hls))

/-- Assuming `GaussianEuclideanLogSobolevSq`: for a smooth input `f`, `ε > 0` and
`t ∈ (0, log √2)`, `A_ε` has a derivative `A'` at `t` with `q(t) A' ≤ q'(t) A_ε(t) log A_ε(t)`. -/
theorem mooGaussianGrossNelsonAεLogBound_smooth_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
        ∃ A',
          HasDerivAt (gaussianAε n f ε) A' t ∧
          gaussianGrossQ t * A' ≤
            deriv gaussianGrossQ t * gaussianAε n f ε t *
              Real.log (gaussianAε n f ε t) := by
  intro n f ε hsmooth hε t ht
  rcases
      mooGaussianAεLocalSmoothStep_theorem_of_euclideanLogSobolevSq hls f ε hsmooth hε t ht with
    ⟨A', D, hA', hAeq, hEnt⟩
  refine ⟨A', hA', ?_⟩
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hsmooth.range x).1
  have hu_pos : ∀ x, 0 < gaussianUε n f ε t x := gaussianUε_pos hf_nonneg hε
  have hqprime_nonneg : 0 ≤ deriv gaussianGrossQ t := by
    rw [deriv_gaussianGrossQ_eq_two_mul_sub_one]
    have : 0 ≤ gaussianGrossQ t - 1 := by
      linarith [gaussianGrossQ_one_lt t]
    positivity
  have hEnt' :
      gaussianGrossQ t *
          gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
        gaussianAε n f ε t * Real.log (gaussianAε n f ε t) ≤
          ((gaussianGrossQ t) ^ 2 / 2) * D := by
    simpa [gaussianAε, gaussianGrossEntropy_eq hu_pos] using hEnt
  have hmul :=
    mul_le_mul_of_nonneg_left hEnt' hqprime_nonneg
  have hmul' :
      deriv gaussianGrossQ t *
          (gaussianGrossQ t *
            gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
              gaussianAε n f ε t * Real.log (gaussianAε n f ε t)) ≤
        deriv gaussianGrossQ t * (((gaussianGrossQ t) ^ 2 / 2) * D) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hmain :
      gaussianGrossQ t * A' ≤
        deriv gaussianGrossQ t * gaussianAε n f ε t *
          Real.log (gaussianAε n f ε t) := by
    rw [hAeq]
    rw [deriv_gaussianGrossQ_eq_two_mul_sub_one] at hmul'
    have hright :
        (2 * (gaussianGrossQ t - 1)) * (((gaussianGrossQ t) ^ 2 / 2) * D) =
          (gaussianGrossQ t) ^ 2 * (gaussianGrossQ t - 1) * D := by
      ring
    rw [hright] at hmul'
    have hleft :
        (2 * (gaussianGrossQ t - 1)) *
            (gaussianGrossQ t *
              gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
                gaussianAε n f ε t * Real.log (gaussianAε n f ε t)) =
          deriv gaussianGrossQ t * gaussianGrossQ t *
              gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) -
            deriv gaussianGrossQ t * gaussianAε n f ε t *
              Real.log (gaussianAε n f ε t) := by
      rw [deriv_gaussianGrossQ_eq_two_mul_sub_one]
      ring
    rw [hleft] at hmul'
    linarith
  exact hmain

/-- Assuming `GaussianEuclideanLogSobolevSq`: for a smooth input `f` and `ε > 0`, `Φ_ε' ≤ 0`
on `(0, log √2)`. -/
theorem mooGaussianGrossNelsonDeriv_nonpos_smooth_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
        deriv (gaussianΦε n f ε) t ≤ 0 := by
  intro n f ε hsmooth hε t ht
  rcases
      mooGaussianGrossNelsonAεLogBound_smooth_of_euclideanLogSobolevSq
        hls f ε hsmooth hε t ht with
    ⟨A', hA', hineq⟩
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hsmooth.range x).1
  have hAint :
      Integrable (fun x => (gaussianUε n f ε t x) ^ gaussianGrossQ t) (Gaussian.gaussianPi n) :=
    gaussianAε_integrable_of_smoothInput hsmooth hε ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hApos : 0 < gaussianAε n f ε t :=
    gaussianAε_pos (n := n) (f := f) (ε := ε) (t := t) hf_nonneg hε hAint
  have hΦ' := deriv_gaussianΦε_eq_of_hasDerivAt_gaussianAε
    (n := n) (f := f) (ε := ε) (t := t) (A' := A') hApos hA'
  have hq_pos : 0 < gaussianGrossQ t := by
    exact lt_trans zero_lt_one (gaussianGrossQ_one_lt t)
  rw [hΦ']
  have hAinv_nonneg : 0 ≤ (gaussianAε n f ε t)⁻¹ := by
    positivity
  have hmul_le :
      (A' / gaussianAε n f ε t) * gaussianGrossQ t ≤
        Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t := by
    have := mul_le_mul_of_nonneg_right hineq hAinv_nonneg
    have hAinv_mul :
        gaussianGrossQ t * A' * (gaussianAε n f ε t)⁻¹ =
          (A' / gaussianAε n f ε t) * gaussianGrossQ t := by
      field_simp [hApos.ne']
    have hright_mul :
        deriv gaussianGrossQ t * gaussianAε n f ε t *
            Real.log (gaussianAε n f ε t) *
            (gaussianAε n f ε t)⁻¹ =
          Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t := by
      field_simp [hApos.ne']
    rw [hAinv_mul, hright_mul] at this
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hnum_nonpos :
      (A' / gaussianAε n f ε t) * gaussianGrossQ t -
        Real.log (gaussianAε n f ε t) * deriv gaussianGrossQ t ≤ 0 := by
    linarith
  exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos
    (show 0 ≤ (gaussianGrossQ t) ^ 2 by positivity)

/-- Assuming `GaussianEuclideanLogSobolevSq`: for a smooth input `f` and `ε > 0`, `Φ_ε` is
differentiable on `(0, log √2)`. -/
theorem gaussianΦε_differentiableAt_smooth_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
        DifferentiableAt ℝ (gaussianΦε n f ε) t := by
  intro n f ε hsmooth hε t ht
  rcases
      mooGaussianGrossNelsonAεLogBound_smooth_of_euclideanLogSobolevSq
        hls f ε hsmooth hε t ht with
    ⟨A', hA', _⟩
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x => (hsmooth.range x).1
  have hAint :
      Integrable (fun x => (gaussianUε n f ε t x) ^ gaussianGrossQ t) (Gaussian.gaussianPi n) :=
    gaussianAε_integrable_of_smoothInput hsmooth hε ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hApos : 0 < gaussianAε n f ε t :=
    gaussianAε_pos (n := n) (f := f) (ε := ε) (t := t) hf_nonneg hε hAint
  exact
    (hasDerivAt_gaussianΦε_of_hasDerivAt_gaussianAε
      (n := n) (f := f) (ε := ε) (t := t) (A' := A') hApos hA').differentiableAt

/-- Assuming `GaussianEuclideanLogSobolevSq`: for a smooth input `f` and `ε > 0`, `Φ_ε` is
continuous on `(0, log √2)`. -/
theorem gaussianΦε_continuousAt_interior_smooth_of_euclideanLogSobolevSq
    (hls : GaussianEuclideanLogSobolevSq) :
    ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
      MooGaussianAεSmoothInput n f →
      0 < ε →
      ∀ t ∈ Set.Ioo (0 : ℝ) (Real.log (Real.sqrt 2)),
        ContinuousAt (gaussianΦε n f ε) t := by
  intro n f ε hsmooth hε t ht
  exact
    (gaussianΦε_differentiableAt_smooth_of_euclideanLogSobolevSq
      hls f ε hsmooth hε t ht).continuousAt

end

end Gaussian
