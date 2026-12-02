import Gaussian.Hypercontractivity.Aeps.TimeDerivative

/-!
# The smooth raw derivative formula for `A_ε`

This file proves `MooGaussianAεSmoothRawDerivativeStep`: for a smooth input `f`, `ε > 0` and
`t ∈ (0, T)`, `A_ε'(t) = q'(t) E[u^q log u] + q(t) ∫ u^(q-1) L u dγ` with `u = P_t f + ε`. It
combines the generator bound (`mooGaussianAεSmoothLocalGeneratorPolyBound_theorem`), the
resulting domination of the derivative integrand, and differentiation under the integral sign.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

theorem mooGaussianAεSmoothDerivativePolynomialDomination_theorem :
    MooGaussianAεSmoothDerivativePolynomialDomination T :=
  mooGaussianAεSmoothDerivativePolynomialDomination_of_generator
    mooGaussianAεSmoothLocalGeneratorPolyBound_theorem

theorem mooGaussianAεSmoothDifferentiationUnderIntegral_theorem :
    MooGaussianAεSmoothDifferentiationUnderIntegral T :=
  mooGaussianAεSmoothDifferentiationUnderIntegral_of_polynomialDomination
    mooGaussianAεSmoothDerivativePolynomialDomination_theorem

theorem mooGaussianAεSmoothIntegralLeibnizStep_theorem :
    MooGaussianAεSmoothIntegralLeibnizStep T := by
  intro n f ε hsmooth hε t ht
  have hAeq :
      gaussianAε n f ε =
        fun s => ∫ x, (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s ∂Gaussian.gaussianMeasureEuc n := by
    funext s
    exact gaussianAε_eq_integral_euc (n := n) (f := f) (ε := ε) (t := s)
  have hu_range : ∀ x, 0 ≤ gaussianUεEuc n f ε t x ∧ gaussianUεEuc n f ε t x ≤ 1 + ε := by
    intro x
    have hPt := ornsteinUhlenbeck'_range_01 (n := n) (f := f) (hf := hsmooth.range) t x.ofLp
    constructor <;> dsimp [gaussianUεEuc, gaussianUε] <;> linarith
  have hu_pos : ∀ x : Gaussian.GaussianSpaceEuc n, 0 < gaussianUεEuc n f ε t x :=
    gaussianUεEuc_pos (n := n) (f := f) (ε := ε) (t := t) (fun x => (hsmooth.range x).1) hε
  have hQ1 : 1 < gaussianGrossQ T := gaussianGrossQ_one_lt T
  have hq_le3 : gaussianGrossQ t ≤ gaussianGrossQ T :=
    gaussianGrossQ_le_endpoint_of_mem_Ioo ht
  have hq_ge1 : 1 ≤ gaussianGrossQ t := by
    linarith [gaussianGrossQ_one_lt t]
  have hdu_le4 : deriv gaussianGrossQ t ≤ 2 * (gaussianGrossQ T - 1) :=
    deriv_gaussianGrossQ_le_endpoint_of_mem_Ioo ht
  have hterm1_meas :
      AEStronglyMeasurable
        (fun x : Gaussian.GaussianSpaceEuc n =>
          deriv gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
            Real.log (gaussianUεEuc n f ε t x))
        (Gaussian.gaussianMeasureEuc n) := by
    have hu_cont : Continuous (gaussianUεEuc n f ε t) :=
      (gaussianUεEuc_contDiff_one_of_smoothInput hsmooth).continuous
    have hpow_cont : Continuous (fun x : Gaussian.GaussianSpaceEuc n =>
        (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t) := by
      have hq_nonneg : 0 ≤ gaussianGrossQ t := by
        linarith [gaussianGrossQ_one_lt t]
      change Continuous ((fun y : ℝ => y ^ gaussianGrossQ t) ∘ gaussianUεEuc n f ε t)
      exact (Real.continuous_rpow_const hq_nonneg).comp hu_cont
    have hlog_cont : Continuous (fun x : Gaussian.GaussianSpaceEuc n =>
        Real.log (gaussianUεEuc n f ε t x)) := by
      refine continuous_iff_continuousAt.2 ?_
      intro x
      exact (Real.continuousAt_log (hu_pos x).ne').comp hu_cont.continuousAt
    exact ((continuous_const.mul hpow_cont).mul hlog_cont).aestronglyMeasurable
  have hterm1_int :
      Integrable
        (fun x : Gaussian.GaussianSpaceEuc n =>
          deriv gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
            Real.log (gaussianUεEuc n f ε t x))
        (Gaussian.gaussianMeasureEuc n) := by
    have : IsProbabilityMeasure (Gaussian.gaussianMeasureEuc n) := by
      unfold Gaussian.gaussianMeasureEuc Gaussian.gaussianPiEuclidean
      infer_instance
    refine Integrable.of_bound hterm1_meas
      (2 * (gaussianGrossQ T - 1) * ((1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε)))) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hu_ge_eps : ε ≤ gaussianUεEuc n f ε t x := by
      dsimp [gaussianUεEuc, gaussianUε]
      have hPt := ornsteinUhlenbeck'_range_01 (n := n) (f := f) (hf := hsmooth.range) t x.ofLp
      linarith
    have hlog :
        |Real.log (gaussianUεEuc n f ε t x)| ≤ |Real.log ε| + (1 + ε) := by
      calc
        |Real.log (gaussianUεEuc n f ε t x)|
            ≤ |Real.log ε| + gaussianUεEuc n f ε t x :=
              abs_log_le_abs_log_eps_add_self hε hu_ge_eps
        _ ≤ |Real.log ε| + (1 + ε) := by
              simpa using add_le_add_left (hu_range x).2 |Real.log ε|
    have hu_rpow_le :
        (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t ≤ (1 + ε) ^ gaussianGrossQ T := by
      have hu_nonneg : 0 ≤ gaussianUεEuc n f ε t x := (hu_range x).1
      have hu_le : gaussianUεEuc n f ε t x ≤ 1 + ε := (hu_range x).2
      have hq_nonneg : 0 ≤ gaussianGrossQ t := by
        linarith [gaussianGrossQ_one_lt t]
      calc
        (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t
            ≤ (1 + ε) ^ gaussianGrossQ t := by
              exact Real.rpow_le_rpow hu_nonneg hu_le hq_nonneg
        _ ≤ (1 + ε) ^ gaussianGrossQ T := by
              exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1 + ε) hq_le3
    have hdu_nonneg : 0 ≤ deriv gaussianGrossQ t := by
      rw [deriv_gaussianGrossQ]
      positivity
    have hA : |deriv gaussianGrossQ t| ≤ 2 * (gaussianGrossQ T - 1) := by
      rw [abs_of_nonneg]
      · exact hdu_le4
      · exact hdu_nonneg
    have hB : |(gaussianUεEuc n f ε t x) ^ gaussianGrossQ t| ≤ (1 + ε) ^ gaussianGrossQ T := by
      rw [abs_of_nonneg]
      · exact hu_rpow_le
      · exact Real.rpow_nonneg ((hu_range x).1) _
    have hmain :
      |deriv gaussianGrossQ t| * |(gaussianUεEuc n f ε t x) ^ gaussianGrossQ t| *
          |Real.log (gaussianUεEuc n f ε t x)|
          ≤ 2 * (gaussianGrossQ T - 1) * (1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε)) := by
      gcongr
    have hmain' :
        |deriv gaussianGrossQ t| * |(gaussianUεEuc n f ε t x) ^ gaussianGrossQ t| *
            |Real.log (gaussianUεEuc n f ε t x)|
          ≤ 2 * (gaussianGrossQ T - 1) * ((1 + ε) ^ gaussianGrossQ T * (|Real.log ε| + (1 + ε))) := by
      simpa [mul_assoc] using hmain
    simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using hmain'
  obtain ⟨CLu, mLu, hmLu, hLu⟩ :=
    mooGaussianAεSmoothLocalGeneratorPolyBound_theorem (n := n) f ε hsmooth hε t ht
  have h0 : t ∈ Metric.ball t (gaussianGrossLocalRadius T t) := by
    exact Metric.mem_ball_self (gaussianGrossLocalRadius_pos ht)
  have hterm2_meas :
      AEStronglyMeasurable
        (fun x : Gaussian.GaussianSpaceEuc n =>
          gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
            Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x)
        (Gaussian.gaussianMeasureEuc n) := by
    have hu_contDiff2 : ContDiff ℝ 2 (gaussianUεEuc n f ε t) :=
      gaussianUεEuc_contDiff_two_of_smoothInput hsmooth
    have hu_cont : Continuous (gaussianUεEuc n f ε t) := hu_contDiff2.continuous
    have hLu_cont : Continuous (fun x : Gaussian.GaussianSpaceEuc n =>
        Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x) := by
      simpa using
        (Gaussian.ouGeneratorEuc_contDiff (n := n) (k := (0 : ℕ∞)) (gaussianUεEuc n f ε t)
          (by simpa using hu_contDiff2)).continuous
    have hpow_cont : Continuous (fun x : Gaussian.GaussianSpaceEuc n =>
        (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1)) := by
      have hq_sub_nonneg : 0 ≤ gaussianGrossQ t - 1 := by
        linarith [gaussianGrossQ_one_lt t]
      change Continuous ((fun y : ℝ => y ^ (gaussianGrossQ t - 1)) ∘ gaussianUεEuc n f ε t)
      exact (Real.continuous_rpow_const hq_sub_nonneg).comp hu_cont
    exact ((continuous_const.mul hpow_cont).mul hLu_cont).aestronglyMeasurable
  have hterm2_int :
      Integrable
        (fun x : Gaussian.GaussianSpaceEuc n =>
          gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
            Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x)
        (Gaussian.gaussianMeasureEuc n) := by
    have hbase :
        Integrable (fun x : Gaussian.GaussianSpaceEuc n => 1 + ‖x.ofLp‖ ^ mLu) (Gaussian.gaussianMeasureEuc n) :=
      Gaussian.integrable_one_add_norm_ofLp_rpow_gaussianMeasureEuc (n := n) hmLu
    have hdom_int :
        Integrable
          (fun x : Gaussian.GaussianSpaceEuc n =>
            (gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * |CLu|) * (1 + ‖x.ofLp‖ ^ mLu))
          (Gaussian.gaussianMeasureEuc n) := by
      simpa [mul_assoc] using hbase.const_mul (gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * |CLu|)
    refine Integrable.mono' hdom_int hterm2_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hu_pow_le :
        (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) ≤ 1 + (1 + ε) ^ (gaussianGrossQ T - 1) := by
      have h1 := rpow_sub_one_le_one_add_rpow (hu_pos x) hq_ge1 hq_le3
      have hu_sq_le :
          (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ T - 1) ≤
            (1 + ε) ^ (gaussianGrossQ T - 1) := by
        exact Real.rpow_le_rpow (le_of_lt (hu_pos x)) (hu_range x).2 (by linarith)
      linarith
    have hA : |gaussianGrossQ t| ≤ gaussianGrossQ T := by
      rw [abs_of_nonneg]
      · exact hq_le3
      · positivity
    have hB : |(gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1)| ≤ 1 + (1 + ε) ^ (gaussianGrossQ T - 1) := by
      rw [abs_of_nonneg]
      · exact hu_pow_le
      · exact Real.rpow_nonneg (le_of_lt (hu_pos x)) _
    have hC : |Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x| ≤ |CLu| * (1 + ‖x.ofLp‖ ^ mLu) := by
      calc
        |Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x| ≤ CLu * (1 + ‖x.ofLp‖ ^ mLu) := hLu x t h0
        _ ≤ |CLu| * (1 + ‖x.ofLp‖ ^ mLu) := by
          have hpoly : 0 ≤ 1 + ‖x.ofLp‖ ^ mLu := by positivity
          gcongr
          exact le_abs_self CLu
    have hmain :
      |gaussianGrossQ t| * |(gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1)| *
          |Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x|
          ≤ gaussianGrossQ T * (1 + (1 + ε) ^ (gaussianGrossQ T - 1)) * (|CLu| * (1 + ‖x.ofLp‖ ^ mLu)) := by
      gcongr
    simpa [Real.norm_eq_abs, abs_mul, mul_assoc] using hmain
  have hMoment :
      ∫ x, (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t * Real.log (gaussianUεEuc n f ε t x)
          ∂Gaussian.gaussianMeasureEuc n
        =
      gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) := by
    simpa [gaussianUεEuc] using
      (gaussianGrossMomentLog_eq_integral_euc
        (n := n) (u := gaussianUεEuc n f ε t) (q := gaussianGrossQ t)).symm
  refine ⟨∫ x,
      deriv gaussianGrossQ t *
        (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
        Real.log (gaussianUεEuc n f ε t x) +
      gaussianGrossQ t *
        (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
        Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x
      ∂Gaussian.gaussianMeasureEuc n, ?_, ?_⟩
  · simpa [hAeq] using mooGaussianAεSmoothDifferentiationUnderIntegral_theorem
      (n := n) f ε hsmooth hε t ht
  · calc
      ∫ x,
          deriv gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
              Real.log (gaussianUεEuc n f ε t x) +
            gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
              Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x
          ∂Gaussian.gaussianMeasureEuc n
          =
        ∫ x,
            deriv gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
              Real.log (gaussianUεEuc n f ε t x) ∂Gaussian.gaussianMeasureEuc n +
          ∫ x,
            gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
              Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x ∂Gaussian.gaussianMeasureEuc n := by
            rw [MeasureTheory.integral_add hterm1_int hterm2_int]
      _ = deriv gaussianGrossQ t *
            ∫ x, (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
              Real.log (gaussianUεEuc n f ε t x) ∂Gaussian.gaussianMeasureEuc n +
          gaussianGrossQ t *
            ∫ x, (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
              Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x ∂Gaussian.gaussianMeasureEuc n := by
            simp_rw [mul_assoc]
            rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ = deriv gaussianGrossQ t * gaussianGrossMomentLog n (gaussianUε n f ε t) (gaussianGrossQ t) +
          gaussianGrossQ t * gaussianGrossRawDriftEuc n (gaussianUεEuc n f ε t) (gaussianGrossQ t) := by
            rw [hMoment, gaussianGrossRawDriftEuc]

/-- The smooth raw derivative formula for `A_ε` holds on `(0, T)`. -/
theorem mooGaussianAεSmoothRawDerivativeStep_theorem :
    MooGaussianAεSmoothRawDerivativeStep T :=
  mooGaussianAεSmoothRawDerivativeStep_of_integralLeibniz
    mooGaussianAεSmoothIntegralLeibnizStep_theorem

end

end Gaussian
