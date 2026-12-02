import Gaussian.Entropy.Dissipation
import Gaussian.Hypercontractivity.Aeps.PointwiseDerivative
import Gaussian.Entropy.BoundedIntegrability
import Gaussian.Hypercontractivity.OU.GrowthCore
import Gaussian.Isoperimetry.Bobkov.Domination
import Gaussian.Isoperimetry.Bobkov.Weights
import Gaussian.BakryLedoux.Growth.Term
import Gaussian.OU.ContDiff
import Gaussian.OU.Range
import Gaussian.BakryLedoux.CoefficientPointwise
import Gaussian.BakryLedoux.CoefficientIntegrated
import Gaussian.BakryLedoux.CoefficientRegularity
import Gaussian.BakryLedoux.Growth.EHessOU
import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.Euclidean.OUContinuity

/-!
# Entropy dissipation along the Ornstein–Uhlenbeck semigroup

For a smooth input `f` (`MooGaussianAεSmoothInput`) bounded below by some `c > 0`, the entropy
of `P_s f` on Euclidean Gaussian space is differentiable in `s > 0`, with derivative minus the
Fisher information:

`d/ds Ent(P_s f) |_{s=t} = -∫ |∇P_t f|² / P_t f dγ`

(`gaussianEntropyEuc_hasDerivAt_ornsteinUhlenbeck_of_smoothInput`). The preliminary lemmas give
the growth bounds needed to differentiate under the integral sign.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian

noncomputable section

lemma abs_one_add_log_le_of_bounds
    {c u : ℝ} (hc : 0 < c) (hcu : c ≤ u) (hu1 : u ≤ 1) :
    |1 + Real.log u| ≤ 1 + |Real.log c| := by
  have hu_pos : 0 < u := lt_of_lt_of_le hc hcu
  have hc_le_one : c ≤ 1 := le_trans hcu hu1
  have hlogu_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu_pos.le hu1
  have hlogc_nonpos : Real.log c ≤ 0 := Real.log_nonpos hc.le hc_le_one
  have hlogc_le : Real.log c ≤ Real.log u := Real.log_le_log hc hcu
  have habs_log :
      |Real.log u| ≤ |Real.log c| := by
    rw [abs_of_nonpos hlogu_nonpos, abs_of_nonpos hlogc_nonpos]
    linarith
  calc
    |1 + Real.log u| ≤ |1| + |Real.log u| := by
      simpa [Real.norm_eq_abs] using norm_add_le (1 : ℝ) (Real.log u)
    _ ≤ 1 + |Real.log c| := by
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1)]
      linarith

lemma gaussianInputEuc_measurable_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    Measurable (fun x : Gaussian.GaussianSpaceEuc n => f x.ofLp) := by
  exact (gaussianInputEuc_smooth_of_smoothInput hsmooth).continuous.measurable

lemma gaussianInputEuc_value_growth_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n, ‖f x.ofLp‖ ≤ C * (1 + ‖x‖ ^ m) := by
  exact gaussianInputEuc_value_growth_of_smoothInput_core hsmooth

lemma ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) :
    ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t (fun x : Gaussian.GaussianSpaceEuc n => f x.ofLp)) := by
  exact ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput_core hsmooth

lemma ornsteinUhlenbeckEuc_fderiv_growth_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n,
        ‖fderiv ℝ (Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)) x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  exact ornsteinUhlenbeckEuc_fderiv_growth_of_smoothInput_core hsmooth ht

lemma ornsteinUhlenbeckEuc_hess_growth_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f) (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n,
        ‖iteratedFDeriv ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)) x‖ ≤
          C * (1 + ‖x‖ ^ m) := by
  exact ornsteinUhlenbeckEuc_hess_growth_of_smoothInput_core hsmooth ht

/-- For a smooth input `f ≥ c > 0` and `t > 0`, `|(log P_s f + 1) · L P_s f|` is bounded by
`C (1 + ‖x‖^m)` uniformly for `s` in the ball of radius `t/2` around `t`; this is the domination
bound for differentiating `∫ P_s f log P_s f` in `s`. -/
lemma ornsteinUhlenbeckEuc_deriv_mul_log_bound_on_ball_of_smoothInput
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} {c t : ℝ}
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hc : 0 < c)
    (hlower : ∀ x, c ≤ f x)
    (ht : 0 < t) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : Gaussian.GaussianSpaceEuc n, ∀ s ∈ Metric.ball t (t / 2),
        ‖(Real.log (Gaussian.ornsteinUhlenbeckEuc n s (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp) x) + 1) *
            Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)) x‖ ≤
          C * (1 + ‖x.ofLp‖ ^ m) := by
  obtain ⟨Cgrad, mgrad, hCgrad, hmgrad, hgrad⟩ := hsmooth.grad_growth
  let γn : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let Cz : ℝ := ∫ z, (1 + ‖z‖ ^ (mgrad + 1)) ∂γn
  let sigmaHalf : ℝ := Real.sqrt (1 - Real.exp (-t))
  let Cball0 : ℝ :=
    (8 * (n : ℝ) * Cgrad * (1 + 2 * (2 : ℝ) ^ mgrad) * (1 + 2 / sigmaHalf)) * (Cz + 1) + 1
  refine ⟨(1 + |Real.log c|) * Cball0, mgrad + 1, ?_, by linarith, ?_⟩
  · positivity
  intro x s hs
  have hs_big : s ∈ Metric.ball t (t / 2) := hs
  obtain ⟨_, _, _, hs_pos⟩ := Gaussian.mem_ball_half_props ht hs_big
  have hderiv_ou :
      |deriv (fun r => ornsteinUhlenbeck' n r f x.ofLp) s| ≤
        ((8 * (n : ℝ) * Cgrad *
            (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
            (|Real.exp (-s)| +
              |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) * (Cz + 1) + 1) *
          (1 + ‖x.ofLp‖ ^ (mgrad + 1)) := by
    simpa [γn, Cz] using
      (Gaussian.ornsteinUhlenbeck'_deriv_bound
        (f := f) (s := s) (x := x.ofLp) (C_grad := Cgrad) (m_grad := mgrad)
        hsmooth.range hs_pos hsmooth.smooth hCgrad hmgrad hgrad)
  have hrho_le : |Real.exp (-s)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith [hs_pos] : -s ≤ 0)
  have hkmax_le :
      |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))| ≤ 2 / sigmaHalf := by
    have htmp :
        |deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) s| ≤
          2 / Real.sqrt (1 - Real.exp (-2 * (t / 2))) := by
      simpa using ((Gaussian.abs_deriv_sigma_le_in_ball t ht) s hs_big)
    calc
      |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|
          = |deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) s| := by
              rw [Gaussian.deriv_sqrt_one_minus_exp_neg_two s hs_pos]
      _ ≤ 2 / Real.sqrt (1 - Real.exp (-2 * (t / 2))) := htmp
      _ = 2 / sigmaHalf := by
            have ht_eq : (-2 : ℝ) * (t / 2) = -t := by ring
            simp [sigmaHalf, ht_eq]
  have hpow_le : |Real.exp (-s)| ^ mgrad ≤ 1 := by
    exact Real.rpow_le_one (abs_nonneg _) hrho_le hmgrad
  have hcoeff_le :
      (8 * (n : ℝ) * Cgrad *
          (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
          (|Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) *
        (Cz + 1) + 1 ≤ Cball0 := by
    have hsigma_pos : 0 < sigmaHalf := by
      have ht2 : 0 < t / 2 := by linarith
      have hpos : 0 < 1 - Real.exp (-t) := by
        have hpos' : 0 < 1 - Real.exp (-2 * (t / 2)) :=
          Gaussian.one_sub_exp_neg_two_t_pos (t / 2) ht2
        have ht_eq : (-2 : ℝ) * (t / 2) = -t := by ring
        simpa [ht_eq] using hpos'
      exact Real.sqrt_pos.mpr hpos
    have hCz_nonneg : 0 ≤ Cz := by
      have hnonneg : ∀ z : Fin n → ℝ, 0 ≤ (1 : ℝ) + ‖z‖ ^ (mgrad + 1) := by
        intro z
        have hz : 0 ≤ ‖z‖ ^ (mgrad + 1) := Real.rpow_nonneg (norm_nonneg z) _
        linarith
      exact MeasureTheory.integral_nonneg hnonneg
    have hleft_nonneg :
        0 ≤ 8 * (n : ℝ) * Cgrad *
          (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) := by
      positivity
    have hmid :
        1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad ≤
          1 + 2 * (2 : ℝ) ^ mgrad := by
      calc
        1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad
            ≤ 1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * 1 := by
              gcongr
        _ = 1 + 2 * (2 : ℝ) ^ mgrad := by ring
    have hright :
        |Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))| ≤
          1 + 2 / sigmaHalf := by
      linarith
    calc
      (8 * (n : ℝ) * Cgrad *
          (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
          (|Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) *
        (Cz + 1) + 1
          ≤
        (8 * (n : ℝ) * Cgrad *
          (1 + 2 * (2 : ℝ) ^ mgrad) *
          (1 + 2 / sigmaHalf)) * (Cz + 1) + 1 := by
            gcongr
      _ = Cball0 := by simp [Cball0]
  let gE : Gaussian.GaussianSpaceEuc n → ℝ := fun y => f y.ofLp
  have hg_meas : Measurable gE := gaussianInputEuc_measurable_of_smoothInput hsmooth
  have hg_range : ∀ y : Gaussian.GaussianSpaceEuc n, 0 ≤ gE y ∧ gE y ≤ 1 := by
    intro y
    simpa [gE] using hsmooth.range y.ofLp
  have hu_bounds :=
    Gaussian.ornsteinUhlenbeckEuc_bounds_of_forall_bounds gE hg_meas hg_range
      (by intro y; simpa [gE] using hlower y.ofLp)
      (by intro y; simpa [gE] using (hsmooth.range y.ofLp).2) s x
  have hlower_s : c ≤ Gaussian.ornsteinUhlenbeckEuc n s gE x := hu_bounds.1
  have hupper_s : Gaussian.ornsteinUhlenbeckEuc n s gE x ≤ 1 := hu_bounds.2
  have hlog_bd :
      |Real.log (Gaussian.ornsteinUhlenbeckEuc n s gE x) + 1| ≤ 1 + |Real.log c| := by
    simpa [gE, add_comm, add_left_comm, add_assoc] using
      abs_one_add_log_le_of_bounds hc hlower_s hupper_s
  have hderiv_eq :
      deriv (fun r => Gaussian.ornsteinUhlenbeckEuc n r gE x) s =
        Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s gE) x := by
    exact
      Gaussian.ornsteinUhlenbeckEuc_deriv_eq_generator gE
        (gaussianInputEuc_range_of_smoothInput hsmooth)
        (gaussianInputEuc_smooth_of_smoothInput hsmooth)
        (gaussianInputEuc_grad_growth_of_smoothInput hsmooth)
        (gaussianInputEuc_hess_growth_of_smoothInput hsmooth)
        (gaussianInputEuc_third_growth_of_smoothInput hsmooth)
        s hs_pos x
  have hOU :
      |Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s gE) x| ≤
        (((8 * (n : ℝ) * Cgrad *
            (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
            (|Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) *
          (Cz + 1) + 1) *
          (1 + ‖x.ofLp‖ ^ (mgrad + 1))) := by
    rw [← hderiv_eq]
    simpa [gE, Gaussian.ornsteinUhlenbeckEuc] using hderiv_ou
  calc
    ‖(Real.log (Gaussian.ornsteinUhlenbeckEuc n s gE x) + 1) *
        Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s gE) x‖
        = |Real.log (Gaussian.ornsteinUhlenbeckEuc n s gE x) + 1| *
            |Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s gE) x| := by
              rw [Real.norm_eq_abs, abs_mul]
    _ ≤ (1 + |Real.log c|) *
        (((8 * (n : ℝ) * Cgrad *
            (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
            (|Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) *
          (Cz + 1) + 1) *
          (1 + ‖x.ofLp‖ ^ (mgrad + 1))) := by
            exact mul_le_mul hlog_bd hOU (abs_nonneg _) (by positivity)
    _ ≤ (1 + |Real.log c|) * (Cball0 * (1 + ‖x.ofLp‖ ^ (mgrad + 1))) := by
          have hcoeff_le' :
              (((8 * (n : ℝ) * Cgrad *
                  (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-s)| ^ mgrad) *
                  (|Real.exp (-s)| + |Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))|)) *
                (Cz + 1) + 1) *
                (1 + ‖x.ofLp‖ ^ (mgrad + 1))) ≤
                Cball0 * (1 + ‖x.ofLp‖ ^ (mgrad + 1)) := by
            exact mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
          exact mul_le_mul_of_nonneg_left hcoeff_le' (by positivity)
    _ = ((1 + |Real.log c|) * Cball0) * (1 + ‖x.ofLp‖ ^ (mgrad + 1)) := by ring

/-- For a smooth input `f ≥ c > 0` and `t > 0`, `s ↦ ∫ P_s f · log P_s f dγ` has derivative
`-∫ |∇P_t f|² / P_t f dγ` at `t`. -/
theorem ornsteinUhlenbeckEuc_integral_mul_log_hasDerivAt_of_smoothInput
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (c t : ℝ)
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hc : 0 < c)
    (hlower : ∀ x, c ≤ f x)
    (ht : 0 < t) :
    HasDerivAt
      (fun s =>
        ∫ x, Gaussian.ornsteinUhlenbeckEuc n s (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp) x *
            Real.log (Gaussian.ornsteinUhlenbeckEuc n s (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp) x)
          ∂Gaussian.gaussianMeasureEuc n)
      (-∫ x,
          Gaussian.carreduChampSelfEuc
              (Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)) x /
            Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp) x
        ∂Gaussian.gaussianMeasureEuc n)
      t := by
  let gE : Gaussian.GaussianSpaceEuc n → ℝ := fun y => f y.ofLp
  let μ := Gaussian.gaussianMeasureEuc n
  have : IsProbabilityMeasure μ := by
    unfold μ Gaussian.gaussianMeasureEuc Gaussian.gaussianPiEuclidean
    infer_instance
  have : IsFiniteMeasure μ := by infer_instance
  let F : ℝ → Gaussian.GaussianSpaceEuc n → ℝ := fun s x =>
    Gaussian.ornsteinUhlenbeckEuc n s gE x * Real.log (Gaussian.ornsteinUhlenbeckEuc n s gE x)
  let F' : ℝ → Gaussian.GaussianSpaceEuc n → ℝ := fun s x =>
    (Real.log (Gaussian.ornsteinUhlenbeckEuc n s gE x) + 1) *
      Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s gE) x
  have hg_meas : Measurable gE := gaussianInputEuc_measurable_of_smoothInput hsmooth
  have hg_range : ∀ y : Gaussian.GaussianSpaceEuc n, 0 ≤ gE y ∧ gE y ≤ 1 := by
    intro y
    simpa [gE] using hsmooth.range y.ofLp
  have h_u_bounds :
      ∀ s ∈ Metric.ball t (t / 2), ∀ x : Gaussian.GaussianSpaceEuc n,
        c ≤ Gaussian.ornsteinUhlenbeckEuc n s gE x ∧ Gaussian.ornsteinUhlenbeckEuc n s gE x ≤ 1 := by
    intro s hs x
    exact
      Gaussian.ornsteinUhlenbeckEuc_bounds_of_forall_bounds gE hg_meas hg_range
        (by intro y; simpa [gE] using hlower y.ofLp)
        (by intro y; simpa [gE] using (hsmooth.range y.ofLp).2) s x
  have hF_meas :
      ∀ᶠ s in nhds t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [Metric.ball_mem_nhds t (by linarith : 0 < t / 2)] with s hs
    have hs_pos : 0 < s := (Gaussian.mem_ball_half_props ht hs).2.2.2
    have hcont_u : ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n s gE) := by
      exact ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput hsmooth
    have hmeas_u : Measurable (Gaussian.ornsteinUhlenbeckEuc n s gE) := hcont_u.continuous.measurable
    have hpos : ∀ x : Gaussian.GaussianSpaceEuc n, 0 < Gaussian.ornsteinUhlenbeckEuc n s gE x := by
      intro x
      exact lt_of_lt_of_le hc (h_u_bounds s hs x).1
    have hmeas_log : Measurable (fun x => Real.log (Gaussian.ornsteinUhlenbeckEuc n s gE x)) := by
      simpa [Function.comp_def] using Real.measurable_log.comp hmeas_u
    exact (hmeas_u.mul hmeas_log).aestronglyMeasurable
  have hF_int : Integrable (F t) μ := by
    apply integrable_mul_log_of_bounds_prob hc
    · intro x
      have hx := h_u_bounds t (by simp [Metric.mem_ball, ht]) x
      exact hx
    · have hcont_u : ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t gE) :=
        ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput hsmooth
      exact hcont_u.continuous.measurable
  have hF'_meas : AEStronglyMeasurable (F' t) μ := by
    have hcont_u : ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t gE) :=
      ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput hsmooth
    have hmeas_u : Measurable (Gaussian.ornsteinUhlenbeckEuc n t gE) := hcont_u.continuous.measurable
    have hmeas_log : Measurable (fun x => Real.log (Gaussian.ornsteinUhlenbeckEuc n t gE x)) := by
      simpa [Function.comp_def] using Real.measurable_log.comp hmeas_u
    have hmeas_Lu : Measurable (fun x => Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x) := by
      exact
        (Gaussian.ouGeneratorEuc_contDiff (k := (0 : ℕ∞)) (Gaussian.ornsteinUhlenbeckEuc n t gE)
          (by simpa using hcont_u)).continuous.measurable
    exact ((hmeas_log.add measurable_const).mul hmeas_Lu).aestronglyMeasurable
  obtain ⟨C, m, hCpos, hm, hbound⟩ :=
    ornsteinUhlenbeckEuc_deriv_mul_log_bound_on_ball_of_smoothInput hsmooth hc hlower ht
  have h_bound :
      ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t (t / 2), ‖F' s x‖ ≤ (fun y => C * (1 + ‖y.ofLp‖ ^ m)) x := by
    refine ae_of_all _ ?_
    intro x s hs
    simpa [F', gE] using hbound x s hs
  have h_bound_int : Integrable (fun y : Gaussian.GaussianSpaceEuc n => C * (1 + ‖y.ofLp‖ ^ m)) μ := by
    simpa [mul_add] using
      (Gaussian.integrable_one_add_norm_ofLp_rpow_gaussianMeasureEuc (n := n) hm).const_mul C
  have h_diff :
      ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t (t / 2), HasDerivAt (F · x) (F' s x) s := by
    refine ae_of_all _ ?_
    intro x s hs
    have hs_pos : 0 < s := (Gaussian.mem_ball_half_props ht hs).2.2.2
    have hsem :
        HasDerivAt (fun r => Gaussian.ornsteinUhlenbeckEuc n r gE x)
          (Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n s gE) x) s :=
      Gaussian.ornsteinUhlenbeckEuc_hasDerivAt gE
        (gaussianInputEuc_range_of_smoothInput hsmooth)
        (gaussianInputEuc_smooth_of_smoothInput hsmooth)
        (gaussianInputEuc_grad_growth_of_smoothInput hsmooth)
        (gaussianInputEuc_hess_growth_of_smoothInput hsmooth)
        (gaussianInputEuc_third_growth_of_smoothInput hsmooth)
        s hs_pos x
    have hpos : 0 < Gaussian.ornsteinUhlenbeckEuc n s gE x := by
      exact lt_of_lt_of_le hc (h_u_bounds s hs x).1
    simpa [F, F', gE, Function.comp_def, add_comm, add_left_comm, add_assoc, mul_assoc, mul_comm,
      mul_left_comm] using
      (Real.hasDerivAt_mul_log hpos.ne').comp s hsem
  have hInt :
      HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, F' t x ∂μ) t := by
    exact
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := μ) (F := F) (F' := F') (s := Metric.ball t (t / 2))
        (bound := fun y => C * (1 + ‖y.ofLp‖ ^ m))
        (hs := Metric.ball_mem_nhds t (by linarith : 0 < t / 2))
        (hF_meas := hF_meas) (hF_int := hF_int) (hF'_meas := hF'_meas)
        (h_bound := h_bound) (bound_integrable := h_bound_int)
        (h_diff := h_diff)).2
  have hu_t_growth := gaussianInputEuc_value_growth_of_smoothInput hsmooth
  have hu_t_range :
      ∀ x : Gaussian.GaussianSpaceEuc n,
        0 ≤ Gaussian.ornsteinUhlenbeckEuc n t gE x ∧ Gaussian.ornsteinUhlenbeckEuc n t gE x ≤ 1 := by
    intro x
    exact
      Gaussian.ornsteinUhlenbeckEuc_bounds_of_forall_bounds gE hg_meas
        (by intro y; simpa [gE] using hsmooth.range y.ofLp)
        (by intro y; simpa [gE] using (hsmooth.range y.ofLp).1)
        (by intro y; simpa [gE] using (hsmooth.range y.ofLp).2) t x
  have hu_t_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ x : Gaussian.GaussianSpaceEuc n, ‖Gaussian.ornsteinUhlenbeckEuc n t gE x‖ ≤ C * (1 + ‖x‖ ^ m) := by
    refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    intro x
    have hx := hu_t_range x
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    simp
    linarith
  have hu_t_fderiv_growth := ornsteinUhlenbeckEuc_fderiv_growth_of_smoothInput hsmooth ht
  have hu_t_hess_growth := ornsteinUhlenbeckEuc_hess_growth_of_smoothInput hsmooth ht
  have hlog_id :
      ∫ x, F' t x ∂μ =
        -∫ x, Gaussian.carreduChampSelfEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x /
          Gaussian.ornsteinUhlenbeckEuc n t gE x ∂μ := by
    have hF't_int : Integrable (F' t) μ := by
      refine Integrable.mono' h_bound_int hF'_meas ?_
      filter_upwards [h_bound] with x hx
      simpa using hx t (by simp [Metric.mem_ball, ht])
    have h_int_Lu :
        Integrable (fun x => Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x) μ := by
      obtain ⟨Cgrad, mgrad, hCgrad, hmgrad, hgrad⟩ := hsmooth.grad_growth
      let γn : Measure (Fin n → ℝ) :=
        Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      let Cz : ℝ := ∫ z, (1 + ‖z‖ ^ (mgrad + 1)) ∂γn
      let CLu : ℝ :=
        ((8 * (n : ℝ) * Cgrad *
            (1 + (2 : ℝ) ^ mgrad + (2 : ℝ) ^ mgrad * |Real.exp (-t)| ^ mgrad) *
            (|Real.exp (-t)| +
              |Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))|)) *
          (Cz + 1) + 1)
      have hLu_bound :
          ∀ x : Gaussian.GaussianSpaceEuc n,
            |Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x| ≤
              CLu * (1 + ‖x.ofLp‖ ^ (mgrad + 1)) := by
        intro x
        have hderiv_ou :
            |deriv (fun r => ornsteinUhlenbeck' n r f x.ofLp) t| ≤
              CLu * (1 + ‖x.ofLp‖ ^ (mgrad + 1)) := by
          simpa [γn, Cz, CLu] using
            (Gaussian.ornsteinUhlenbeck'_deriv_bound
              (f := f) (s := t) (x := x.ofLp) (C_grad := Cgrad) (m_grad := mgrad)
              hsmooth.range ht hsmooth.smooth hCgrad hmgrad hgrad)
        have hderiv_eq :
            deriv (fun r => Gaussian.ornsteinUhlenbeckEuc n r gE x) t =
              Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x := by
          exact
            Gaussian.ornsteinUhlenbeckEuc_deriv_eq_generator gE
              (gaussianInputEuc_range_of_smoothInput hsmooth)
              (gaussianInputEuc_smooth_of_smoothInput hsmooth)
              (gaussianInputEuc_grad_growth_of_smoothInput hsmooth)
              (gaussianInputEuc_hess_growth_of_smoothInput hsmooth)
              (gaussianInputEuc_third_growth_of_smoothInput hsmooth)
              t ht x
        rw [← hderiv_eq]
        simpa [gE, Gaussian.ornsteinUhlenbeckEuc] using hderiv_ou
      have hmeas_Lu : AEStronglyMeasurable
          (fun x => Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x) μ := by
        have hcont_u : ContDiff ℝ 2 (Gaussian.ornsteinUhlenbeckEuc n t gE) :=
          ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput hsmooth
        exact
          (Gaussian.ouGeneratorEuc_contDiff (k := (0 : ℕ∞)) (Gaussian.ornsteinUhlenbeckEuc n t gE)
            (by simpa using hcont_u)).continuous.aestronglyMeasurable
      have hLu_bound' :
          ∀ x : Gaussian.GaussianSpaceEuc n,
            |Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x| ≤
              CLu * (1 + ‖x‖ ^ (mgrad + 1)) := by
        intro x
        calc
          |Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x|
              ≤ CLu * (1 + ‖x.ofLp‖ ^ (mgrad + 1)) := hLu_bound x
          _ ≤ CLu * (1 + ‖x‖ ^ (mgrad + 1)) := by
                have hpow :
                    ‖x.ofLp‖ ^ (mgrad + 1) ≤ ‖x‖ ^ (mgrad + 1) := by
                  exact Real.rpow_le_rpow (norm_nonneg _) (Gaussian.GaussianSpaceEuc_norm_ofLp_le x) (by linarith)
                have hone :
                    1 + ‖x.ofLp‖ ^ (mgrad + 1) ≤ 1 + ‖x‖ ^ (mgrad + 1) := by linarith
                exact mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ CLu)
      simpa [μ] using
        (Gaussian.polynomial_growth_integrable_gaussianMeasureEuc
          (fun x => Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x)
          (m := mgrad + 1) (hm := by linarith) hmeas_Lu hLu_bound')
    have h_int_add :
        Integrable
          (fun x =>
            Real.log (Gaussian.ornsteinUhlenbeckEuc n t gE x) *
              Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x) μ := by
      have h_eq :
          (fun x =>
            Real.log (Gaussian.ornsteinUhlenbeckEuc n t gE x) *
              Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x) =
            fun x => F' t x - Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x := by
        funext x
        simp [F']
        ring
      rw [h_eq]
      exact hF't_int.sub h_int_Lu
    have h1 :
        ∫ x, F' t x ∂μ =
          ∫ x, Real.log (Gaussian.ornsteinUhlenbeckEuc n t gE x) *
              Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x ∂μ +
          ∫ x, Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x ∂μ := by
      simp [F']
      calc
        ∫ x, F' t x ∂μ
            = ∫ x,
                (Real.log (Gaussian.ornsteinUhlenbeckEuc n t gE x) *
                  Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x) +
                Gaussian.ouGeneratorEuc (Gaussian.ornsteinUhlenbeckEuc n t gE) x ∂μ := by
                  refine integral_congr_ae ?_
                  refine ae_of_all _ ?_
                  intro x
                  ring
        _ = _ := integral_add h_int_add h_int_Lu
    have hdiss :=
      integral_log_mul_ouGeneratorEuc_eq_neg_integral_div
        (g := Gaussian.ornsteinUhlenbeckEuc n t gE) (c := c)
        (hg := ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput hsmooth)
        (hc := hc)
        (hlower := by intro x; exact (h_u_bounds t (by simp [Metric.mem_ball, ht]) x).1)
        (hgrowth := hu_t_growth)
        (hgrad := hu_t_fderiv_growth)
        (hhess := hu_t_hess_growth)
    have hzero :=
      Gaussian.integral_ouGeneratorEuc_eq_zero
        (g := Gaussian.ornsteinUhlenbeckEuc n t gE)
        (hg_diff := ornsteinUhlenbeckEuc_contDiff_two_of_smoothInput hsmooth)
        (hg_growth := hu_t_growth)
        (hg_grad_growth := hu_t_fderiv_growth)
        (hg_hess_growth := hu_t_hess_growth)
    rw [h1, hzero, add_zero, hdiss]
  have hRaw :
      HasDerivAt
        (fun s =>
          ∫ x, Gaussian.ornsteinUhlenbeckEuc n s (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp) x *
              Real.log (Gaussian.ornsteinUhlenbeckEuc n s (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp) x)
            ∂Gaussian.gaussianMeasureEuc n)
        (∫ x, F' t x ∂μ) t := by
    simpa [F] using hInt
  simpa [hlog_id] using hRaw

/-- **Entropy dissipation.** For a smooth input `f ≥ c > 0` and `t > 0`, `s ↦ Ent(P_s f)` has
derivative `-∫ |∇P_t f|² / P_t f dγ` at `t`. -/
theorem gaussianEntropyEuc_hasDerivAt_ornsteinUhlenbeck_of_smoothInput
    {n : ℕ} (f : (Fin n → ℝ) → ℝ) (c t : ℝ)
    (hsmooth : MooGaussianAεSmoothInput n f)
    (hc : 0 < c)
    (hlower : ∀ x, c ≤ f x)
    (ht : 0 < t) :
    HasDerivAt
      (fun s => gaussianEntropyEuc n (Gaussian.ornsteinUhlenbeckEuc n s (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)))
      (-∫ x,
          Gaussian.carreduChampSelfEuc
              (Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp)) x /
            Gaussian.ornsteinUhlenbeckEuc n t (fun y : Gaussian.GaussianSpaceEuc n => f y.ofLp) x
        ∂Gaussian.gaussianMeasureEuc n)
      t := by
  let gE : Gaussian.GaussianSpaceEuc n → ℝ := fun y => f y.ofLp
  let M : ℝ → ℝ := fun s => ∫ x, Gaussian.ornsteinUhlenbeckEuc n s gE x ∂Gaussian.gaussianMeasureEuc n
  have : IsProbabilityMeasure (Gaussian.gaussianMeasureEuc n) := by
    unfold Gaussian.gaussianMeasureEuc Gaussian.gaussianPiEuclidean
    infer_instance
  have hg_meas : Measurable gE := gaussianInputEuc_measurable_of_smoothInput hsmooth
  have hg_int : Integrable gE (Gaussian.gaussianMeasureEuc n) := by
    apply integrable_of_bounded_prob (M := 1)
    · exact hg_meas
    · intro x
      have hx := hsmooth.range x.ofLp
      rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
  have hM_event :
      ∀ᶠ s in nhds t, M s = ∫ x, gE x ∂Gaussian.gaussianMeasureEuc n := by
    filter_upwards [Metric.ball_mem_nhds t (by linarith : 0 < t / 2)] with s hs
    have hs_nonneg : 0 ≤ s := le_trans (by linarith : (0 : ℝ) ≤ t / 2) (Gaussian.mem_ball_half_props ht hs).2.2.1
    simp [M, Gaussian.ornsteinUhlenbeckEuc_preserves_integral, hs_nonneg, hg_int]
  have hM_deriv :
      HasDerivAt M 0 t := by
    let m0 : ℝ := ∫ x, gE x ∂Gaussian.gaussianMeasureEuc n
    have hconst : HasDerivAt (fun _ : ℝ => m0) 0 t := by simpa using hasDerivAt_const t m0
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [hM_event] with s hs
    simpa [m0, eq_comm] using hs
  have hM_pos : 0 < M t := by
    have hconst : M t = ∫ x, gE x ∂Gaussian.gaussianMeasureEuc n := by
      have ht_nonneg : 0 ≤ t := le_of_lt ht
      simp [M, Gaussian.ornsteinUhlenbeckEuc_preserves_integral, ht_nonneg, hg_int]
    rw [hconst]
    have hmono : c ≤ ∫ x : Gaussian.GaussianSpaceEuc n, gE x ∂Gaussian.gaussianMeasureEuc n := by
      calc
        c = ∫ x : Gaussian.GaussianSpaceEuc n, c ∂Gaussian.gaussianMeasureEuc n := by simp
        _ ≤ ∫ x : Gaussian.GaussianSpaceEuc n, gE x ∂Gaussian.gaussianMeasureEuc n := by
          exact integral_mono (integrable_const c) hg_int (by intro x; simpa using hlower x.ofLp)
    linarith
  have hMeanTerm :
      HasDerivAt
        (fun s => M s * Real.log (M s))
        0 t := by
    have hmul := (Real.hasDerivAt_mul_log hM_pos.ne').comp t hM_deriv
    simpa [Function.comp_def] using hmul
  have hRaw :=
    ornsteinUhlenbeckEuc_integral_mul_log_hasDerivAt_of_smoothInput
      f c t hsmooth hc hlower ht
  have hEq :
      (fun s => gaussianEntropyEuc n (Gaussian.ornsteinUhlenbeckEuc n s gE)) =
        fun s => (∫ x, Gaussian.ornsteinUhlenbeckEuc n s gE x * Real.log (Gaussian.ornsteinUhlenbeckEuc n s gE x)
          ∂Gaussian.gaussianMeasureEuc n) - (M s * Real.log (M s)) := by
    funext s
    simp [gaussianEntropyEuc, M, gE]
  rw [hEq]
  change HasDerivAt
    ((fun s =>
        ∫ x : Gaussian.GaussianSpaceEuc n,
          Gaussian.ornsteinUhlenbeckEuc n s gE x * Real.log (Gaussian.ornsteinUhlenbeckEuc n s gE x)
            ∂Gaussian.gaussianMeasureEuc n) -
      fun s => M s * Real.log (M s))
    (-∫ x : Gaussian.GaussianSpaceEuc n,
        Gaussian.carreduChampSelfEuc (Gaussian.ornsteinUhlenbeckEuc n t fun y => f y.ofLp) x /
          Gaussian.ornsteinUhlenbeckEuc n t (fun y => f y.ofLp) x ∂Gaussian.gaussianMeasureEuc n)
    t
  simpa [gE] using hRaw.sub hMeanTerm

end

end Gaussian
