import Gaussian.Hypercontractivity.Aeps.PointwiseDerivative
import Gaussian.Isoperimetry.Bobkov.Domination

/-!
# Differentiation under the integral for `A_ε`

This file reduces differentiation under the integral sign in `A_ε(s) = ∫ (P_s f + ε)^{q(s)} dγ`
to a polynomial domination of the pointwise derivative integrand, uniformly for `s` in a small
time ball (`MooGaussianAεSmoothDerivativePolynomialDomination`). Together with the pointwise
chain rule, the dominated differentiation lemma for Gaussian integrals then gives the derivative
of `A_ε`.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

variable {T : ℝ}

/-- The integrand `x ↦ u_s(x)^{q(s)}` of `A_ε(s)`, where `u_s = P_s f + ε` on Euclidean Gaussian
space. -/
def gaussianAεPointwiseIntegrand
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ε s : ℝ) :
    Gaussian.GaussianSpaceEuc n → ℝ :=
  fun x => (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s

/-- The time derivative of the integrand of `A_ε` given by the pointwise chain rule:
`q'(s) u^q log u + q(s) u^(q-1) L u`, where `u = P_s f + ε` and `L` is the Ornstein–Uhlenbeck
generator. -/
def gaussianAεPointwiseDerivIntegrand
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (ε s : ℝ) :
    Gaussian.GaussianSpaceEuc n → ℝ :=
  fun x =>
    deriv gaussianGrossQ s *
      (gaussianUεEuc n f ε s x) ^ gaussianGrossQ s *
      Real.log (gaussianUεEuc n f ε s x) +
    gaussianGrossQ s *
      (gaussianUεEuc n f ε s x) ^ (gaussianGrossQ s - 1) *
      Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε s) x

/-- The radius `min (t/2) ((T - t)/2)`, chosen so that the ball of this radius around
`t ∈ (0, T)` lies in `(0, T)`.

The right endpoint `T` of the time interval is a parameter; `T = Real.log (Real.sqrt 2)` gives
the range `q ≤ 3`. -/
def gaussianGrossLocalRadius (T t : ℝ) : ℝ :=
  min (t / 2) ((T - t) / 2)

lemma gaussianGrossLocalRadius_pos
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    0 < gaussianGrossLocalRadius T t := by
  dsimp [gaussianGrossLocalRadius]
  apply lt_min
  · nlinarith [ht.1]
  · nlinarith [ht.2]

lemma mem_Ioo_of_mem_gaussianGrossLocalBall
    {t s : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (hs : s ∈ Metric.ball t (gaussianGrossLocalRadius T t)) :
    s ∈ Set.Ioo (0 : ℝ) T := by
  have ht_left : 0 < t := ht.1
  have ht_right : t < T := ht.2
  have hs' : |s - t| < gaussianGrossLocalRadius T t := Metric.mem_ball.mp hs
  constructor
  · have hrad_le : gaussianGrossLocalRadius T t ≤ t / 2 := by
      dsimp [gaussianGrossLocalRadius]
      exact min_le_left _ _
    have : |s - t| < t / 2 := lt_of_lt_of_le hs' hrad_le
    rw [abs_sub_lt_iff] at this
    linarith
  · have hrad_le : gaussianGrossLocalRadius T t ≤ (T - t) / 2 := by
      dsimp [gaussianGrossLocalRadius]
      exact min_le_right _ _
    have : |s - t| < (T - t) / 2 := lt_of_lt_of_le hs' hrad_le
    rw [abs_sub_lt_iff] at this
    linarith

lemma gaussianUεEuc_contDiff_two_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {ε t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ContDiff ℝ 2 (gaussianUεEuc n f ε t) := by
  have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖ ^ m) := by
    refine ⟨1, 0, by norm_num, by norm_num, fun y => ?_⟩
    have hy := hsmooth.range y
    have hnorm : ‖f y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
      linarith
    have hpow : ‖y‖ ^ (0 : ℝ) = 1 := by simp
    rw [hpow]
    nlinarith
  have hPt_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t f) :=
    ornsteinUhlenbeck'_contDiff f t hsmooth.smooth hf_growth hsmooth.grad_growth
      hsmooth.hess_growth
  have h_ofLp : ContDiff ℝ 2 (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) :=
    PiLp.contDiff_ofLp
  have hcomp : ContDiff ℝ 2 (fun x : Gaussian.GaussianSpaceEuc n => ornsteinUhlenbeck' n t f x.ofLp) :=
    hPt_c2.comp h_ofLp
  change ContDiff ℝ 2 (fun x : Gaussian.GaussianSpaceEuc n => ornsteinUhlenbeck' n t f x.ofLp + ε)
  exact hcomp.add contDiff_const

/-- Polynomial domination of the derivative integrand: for every smooth input `f`, `ε > 0` and
`t ∈ (0, T)` there are `C` and `m ≥ 0` with
`‖gaussianAεPointwiseDerivIntegrand n f ε s x‖ ≤ C (1 + ‖x‖^m)` for all `x` and all `s` in the
ball of radius `gaussianGrossLocalRadius T t` around `t`. -/
def MooGaussianAεSmoothDerivativePolynomialDomination (T : ℝ) : Prop :=
  ∀ {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ε : ℝ),
    MooGaussianAεSmoothInput n f →
    0 < ε →
    ∀ t ∈ Set.Ioo (0 : ℝ) T,
      ∃ C m : ℝ, 0 ≤ m ∧
        ∀ x : Gaussian.GaussianSpaceEuc n, ∀ s ∈ Metric.ball t (gaussianGrossLocalRadius T t),
          ‖gaussianAεPointwiseDerivIntegrand n f ε s x‖ ≤ C * (1 + ‖x.ofLp‖ ^ m)

/-- Polynomial domination of the derivative integrand allows differentiating `A_ε` under the
integral sign. -/
theorem mooGaussianAεSmoothDifferentiationUnderIntegral_of_polynomialDomination
    (hdom : MooGaussianAεSmoothDerivativePolynomialDomination T) :
    MooGaussianAεSmoothDifferentiationUnderIntegral T := by
  intro n f ε hsmooth hε t ht
  obtain ⟨C, m, hm, hbound⟩ := hdom (n := n) f ε hsmooth hε t ht
  let F : ℝ → Gaussian.GaussianSpaceEuc n → ℝ := gaussianAεPointwiseIntegrand n f ε
  let F' : ℝ → Gaussian.GaussianSpaceEuc n → ℝ := gaussianAεPointwiseDerivIntegrand n f ε
  have hrad_pos : 0 < gaussianGrossLocalRadius T t := gaussianGrossLocalRadius_pos ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := Gaussian.gaussianMeasureEuc n)
      (F := F) (F' := F')
      (bound := fun x : Gaussian.GaussianSpaceEuc n => C * (1 + ‖x.ofLp‖ ^ m))
      (s := Metric.ball t (gaussianGrossLocalRadius T t))
      (hs := Metric.ball_mem_nhds t hrad_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · apply Filter.eventually_of_mem (Metric.ball_mem_nhds t hrad_pos)
    intro s hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) T :=
      mem_Ioo_of_mem_gaussianGrossLocalBall ht hs
    have hu_cont : Continuous (gaussianUεEuc n f ε s) :=
      (gaussianUεEuc_contDiff_one_of_smoothInput hsmooth).continuous
    have hpow_cont : Continuous (fun x : Gaussian.GaussianSpaceEuc n => F s x) := by
      dsimp [F, gaussianAεPointwiseIntegrand]
      have hq_nonneg : 0 ≤ gaussianGrossQ s := by
        linarith [gaussianGrossQ_one_lt s]
      simpa [Function.comp_def] using (Real.continuous_rpow_const hq_nonneg).comp hu_cont
    exact hpow_cont.aestronglyMeasurable
  · have hu_range : ∀ x, 0 ≤ gaussianUεEuc n f ε t x ∧ gaussianUεEuc n f ε t x ≤ 1 + ε := by
      intro x
      have hPt := ornsteinUhlenbeck'_range_01 (n := n) (f := f) (hf := hsmooth.range) t x.ofLp
      constructor
      · dsimp [gaussianUεEuc, gaussianUε]
        linarith
      · dsimp [gaussianUεEuc, gaussianUε]
        linarith
    have hF_meas : AEStronglyMeasurable (F t) (Gaussian.gaussianMeasureEuc n) := by
      have hu_cont : Continuous (gaussianUεEuc n f ε t) :=
        (gaussianUεEuc_contDiff_one_of_smoothInput hsmooth).continuous
      have hpow_cont : Continuous (fun x : Gaussian.GaussianSpaceEuc n => F t x) := by
        dsimp [F, gaussianAεPointwiseIntegrand]
        have hq_nonneg : 0 ≤ gaussianGrossQ t := by
          linarith [gaussianGrossQ_one_lt t]
        simpa [Function.comp_def] using (Real.continuous_rpow_const hq_nonneg).comp hu_cont
      exact hpow_cont.aestronglyMeasurable
    have : IsProbabilityMeasure (Gaussian.gaussianMeasureEuc n) := by
      unfold Gaussian.gaussianMeasureEuc Gaussian.gaussianPiEuclidean
      infer_instance
    refine Integrable.of_bound hF_meas ((1 + ε) ^ gaussianGrossQ t) ?_
    filter_upwards with x
    have hu_nonneg := (hu_range x).1
    have hu_le := (hu_range x).2
    have hq_nonneg : 0 ≤ gaussianGrossQ t := by
      linarith [gaussianGrossQ_one_lt t]
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · exact Real.rpow_le_rpow hu_nonneg hu_le hq_nonneg
    · exact Real.rpow_nonneg hu_nonneg _
  · have hu_contDiff2 : ContDiff ℝ 2 (gaussianUεEuc n f ε t) :=
      gaussianUεEuc_contDiff_two_of_smoothInput hsmooth
    have hu_cont : Continuous (gaussianUεEuc n f ε t) := hu_contDiff2.continuous
    have hu_pos : ∀ x : Gaussian.GaussianSpaceEuc n, 0 < gaussianUεEuc n f ε t x :=
      gaussianUεEuc_pos (n := n) (f := f) (ε := ε) (t := t) (fun x => (hsmooth.range x).1) hε
    have hLu_cont : Continuous (fun x : Gaussian.GaussianSpaceEuc n => Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x) := by
      simpa using
        (Gaussian.ouGeneratorEuc_contDiff (n := n) (k := (0 : ℕ∞)) (gaussianUεEuc n f ε t)
          (by simpa using hu_contDiff2)).continuous
    have hcont1 : Continuous (fun x : Gaussian.GaussianSpaceEuc n =>
        deriv gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t *
          Real.log (gaussianUεEuc n f ε t x)) := by
      have hpow : Continuous (fun x : Gaussian.GaussianSpaceEuc n =>
          (gaussianUεEuc n f ε t x) ^ gaussianGrossQ t) := by
        have hq_nonneg : 0 ≤ gaussianGrossQ t := by
          linarith [gaussianGrossQ_one_lt t]
        simpa [Function.comp_def] using (Real.continuous_rpow_const hq_nonneg).comp hu_cont
      have hlog : Continuous (fun x : Gaussian.GaussianSpaceEuc n =>
          Real.log (gaussianUεEuc n f ε t x)) := by
        refine continuous_iff_continuousAt.2 ?_
        intro x
        exact (Real.continuousAt_log (hu_pos x).ne').comp hu_cont.continuousAt
      change Continuous
        (((fun _ : Gaussian.GaussianSpaceEuc n => deriv gaussianGrossQ t) *
          fun x => gaussianUεEuc n f ε t x ^ gaussianGrossQ t) *
            fun x => Real.log (gaussianUεEuc n f ε t x))
      exact (continuous_const.mul hpow).mul hlog
    have hcont2 : Continuous (fun x : Gaussian.GaussianSpaceEuc n =>
        gaussianGrossQ t * (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1) *
          Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x) := by
      have hpow : Continuous (fun x : Gaussian.GaussianSpaceEuc n =>
          (gaussianUεEuc n f ε t x) ^ (gaussianGrossQ t - 1)) := by
        have hq_sub_nonneg : 0 ≤ gaussianGrossQ t - 1 := by
          linarith [gaussianGrossQ_one_lt t]
        simpa [Function.comp_def] using (Real.continuous_rpow_const hq_sub_nonneg).comp hu_cont
      change Continuous
        (((fun _ : Gaussian.GaussianSpaceEuc n => gaussianGrossQ t) *
          fun x => gaussianUεEuc n f ε t x ^ (gaussianGrossQ t - 1)) *
            fun x => Gaussian.ouGeneratorEuc (gaussianUεEuc n f ε t) x)
      exact (continuous_const.mul hpow).mul hLu_cont
    exact (hcont1.add hcont2).aestronglyMeasurable
  · filter_upwards with x
    intro s hs
    exact hbound x s hs
  · have hbase :
        Integrable (fun x : Gaussian.GaussianSpaceEuc n => (1 : ℝ) + ‖x.ofLp‖ ^ m) (Gaussian.gaussianMeasureEuc n) :=
      Gaussian.integrable_one_add_norm_ofLp_rpow_gaussianMeasureEuc (n := n) hm
    simpa [mul_add] using hbase.const_mul C
  · filter_upwards with x
    intro s hs
    have hsIoo : s ∈ Set.Ioo (0 : ℝ) T :=
      mem_Ioo_of_mem_gaussianGrossLocalBall ht hs
    rcases mooGaussianAεSmoothPointwiseDerivativeStep_theorem
      (n := n) f ε hsmooth hε s hsIoo x with ⟨d, hd, hdeq⟩
    simpa [F, F', gaussianAεPointwiseIntegrand, gaussianAεPointwiseDerivIntegrand, hdeq] using hd
