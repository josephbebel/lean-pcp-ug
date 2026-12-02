import Gaussian.Hypercontractivity.OU.RealSemigroup
import Gaussian.Isoperimetry.ContinuityAtZero
import Gaussian.Isoperimetry.Roadmap
import Gaussian.Measure.CauchySchwarz
import Gaussian.Integrability.Basic
import Gaussian.Isoperimetry.BasicLemmas
import Gaussian.Isoperimetry.PolynomialNorms
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The Gaussian log-Sobolev inequality on the real line for smooth inputs

This file proves `Ent(h) ≤ ½ ∫ h'²/h dγ₁` for the standard Gaussian `γ₁` on `ℝ`, for every
`h ∈ MooGaussianRealSmoothInput` (a `C³` function with values in `[0,1]` whose first three
derivatives grow at most polynomially) bounded below by some `c > 0`
(`gaussianReal_logSobolev_of_smoothInput`).

The proof is the semigroup argument along the one-dimensional Ornstein–Uhlenbeck semigroup
`P_t`:
- entropy dissipation: `d/dt Ent(P_t h) = -I(P_t h)`, with `I` the Fisher information;
- Fisher information decay `I(P_t h) ≤ e^{-2t} I(h)`
  (`gaussianFisherReal_ornsteinUhlenbeck_le`);
- `Ent(P_t h) → 0` as `t → ∞` and `Ent(P_t h) → Ent(h)` as `t → 0⁺`;
- monotonicity of the compensated entropy profile `t ↦ Ent(P_t h) - ½ e^{-2t} I(h)`, whose
  values at `0⁺` and at `∞` give the inequality.
-/

namespace Gaussian

open MeasureTheory Gaussian Gaussian
open scoped BigOperators

noncomputable section

/-- A function on `ℝ` viewed as a function on one-coordinate space `Fin 1 → ℝ`. -/
def realToCoordOne (h : ℝ → ℝ) : (Fin 1 → ℝ) → ℝ := fun x => h (x 0)

lemma realToCoordOne_eq (h : ℝ → ℝ) :
    realToCoordOne h = fun x : Fin 1 → ℝ => h (x 0) := rfl

/-- The measurable equivalence identifying one-coordinate Gaussian space with `ℝ`. -/
noncomputable def coordOneRealMeasurableEquiv : (Fin 1 → ℝ) ≃ᵐ ℝ :=
  MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)

lemma measurePreserving_coordOneRealMeasurableEquiv :
    MeasurePreserving coordOneRealMeasurableEquiv
      (Gaussian.coordinateGaussian 1) (ProbabilityTheory.gaussianReal 0 1) := by
  simpa [coordOneRealMeasurableEquiv, Gaussian.coordinateGaussian] using
    (MeasureTheory.measurePreserving_piUnique
      (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1))

/-- The Fisher information `I(h) = ∫ h'²/h dγ₁` of `h` for the standard Gaussian on `ℝ`. -/
def gaussianFisherReal (h : ℝ → ℝ) : ℝ :=
  ∫ x, ((deriv h x) ^ (2 : ℕ)) / h x ∂ProbabilityTheory.gaussianReal 0 1

lemma sq_one_add_rpow_le_two_add_two_rpow
    {x m : ℝ} :
    (1 + |x| ^ m) ^ (2 : ℕ) ≤ 2 + 2 * |x| ^ (2 * m) := by
  have hnonneg : 0 ≤ |x| ^ m := by positivity
  have hcross : 2 * |x| ^ m ≤ 1 + (|x| ^ m) ^ (2 : ℕ) := by
    have hsquare : 0 ≤ (|x| ^ m - 1) ^ (2 : ℕ) := by positivity
    nlinarith
  have hpow : (|x| ^ m) ^ (2 : ℕ) = |x| ^ (2 * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
    ring_nf
  calc
    (1 + |x| ^ m) ^ (2 : ℕ)
        = 1 + 2 * |x| ^ m + (|x| ^ m) ^ (2 : ℕ) := by ring
    _ ≤ 2 + 2 * (|x| ^ m) ^ (2 : ℕ) := by
          nlinarith [hcross]
    _ = 2 + 2 * |x| ^ (2 * m) := by rw [hpow]

lemma abs_mul_log_le_of_bounds_real
    {c u : ℝ} (hc : 0 < c) (hcu : c ≤ u) (hu1 : u ≤ 1) :
    |u * Real.log u| ≤ 1 + |Real.log c| := by
  have hu_nonneg : 0 ≤ u := le_trans hc.le hcu
  have hlog :
      |Real.log u| ≤ |Real.log c| + u :=
    abs_log_le_abs_log_lower_add_self hc hcu
  calc
    |u * Real.log u| = u * |Real.log u| := by
      rw [abs_mul, abs_of_nonneg hu_nonneg]
    _ ≤ u * (|Real.log c| + u) := by
      gcongr
    _ ≤ |Real.log c| + 1 := by
      have hlog_term : u * |Real.log c| ≤ |Real.log c| := by
        have habs_nonneg : 0 ≤ |Real.log c| := abs_nonneg _
        nlinarith
      have hu_sq : u * u ≤ 1 := by
        nlinarith
      linarith
    _ = 1 + |Real.log c| := by ring

lemma gaussianMean_coord_one_eq_real
    (h : ℝ → ℝ) :
    Gaussian.gaussianMean 1 (realToCoordOne h) =
      ∫ z, h z ∂ProbabilityTheory.gaussianReal 0 1 := by
  simpa [Gaussian.gaussianMean, _root_.gaussianMean, realToCoordOne, Gaussian.coordinateGaussian,
    coordOneRealMeasurableEquiv]
    using
    (MeasureTheory.MeasurePreserving.integral_comp
      (h₁ := measurePreserving_coordOneRealMeasurableEquiv)
      (h₂ := coordOneRealMeasurableEquiv.measurableEmbedding) (g := h))

lemma integrable_realToCoordOne_iff
    {h : ℝ → ℝ} :
    Integrable (realToCoordOne h) (Gaussian.coordinateGaussian 1) ↔
      Integrable h (ProbabilityTheory.gaussianReal 0 1) := by
  change
    Integrable (fun x : Fin 1 → ℝ => h (x 0))
        (Measure.pi fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1) ↔
      Integrable h (ProbabilityTheory.gaussianReal 0 1)
  simpa [Gaussian.coordinateGaussian, coordOneRealMeasurableEquiv, Function.comp_def] using
    measurePreserving_coordOneRealMeasurableEquiv.integrable_comp_emb
      (g := h) coordOneRealMeasurableEquiv.measurableEmbedding

lemma gaussianMean_coord_one_eval_eq_real
    (f : (Fin 1 → ℝ) → ℝ) :
    Gaussian.gaussianMean 1 f =
      ∫ x, f (fun _ : Fin 1 => x) ∂ProbabilityTheory.gaussianReal 0 1 := by
  let g : ℝ → ℝ := fun z => f (fun _ : Fin 1 => z)
  have hg : realToCoordOne g = f := by
    funext x
    dsimp [realToCoordOne, g]
    have hx : (fun _ : Fin 1 => x 0) = x := by
      funext i
      fin_cases i
      rfl
    rw [hx]
  rw [← hg]
  exact gaussianMean_coord_one_eq_real g

lemma ornsteinUhlenbeckReal_preserves_integral
    {h : ℝ → ℝ} (h_int : Integrable h (ProbabilityTheory.gaussianReal 0 1))
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ x, ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)
      ∂ProbabilityTheory.gaussianReal 0 1 =
      ∫ x, h x ∂ProbabilityTheory.gaussianReal 0 1 := by
  have hcoord_int : Integrable (realToCoordOne h) (Gaussian.coordinateGaussian 1) :=
    (integrable_realToCoordOne_iff).2 h_int
  calc
    ∫ x, ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)
        ∂ProbabilityTheory.gaussianReal 0 1
      = Gaussian.gaussianMean 1 (ornsteinUhlenbeck' 1 t (realToCoordOne h)) := by
          symm
          exact gaussianMean_coord_one_eval_eq_real _
    _ = Gaussian.gaussianMean 1 (realToCoordOne h) := by
          exact Gaussian.ornsteinUhlenbeck'_preserves_mean (realToCoordOne h) hcoord_int t ht
    _ = ∫ x, h x ∂ProbabilityTheory.gaussianReal 0 1 := gaussianMean_coord_one_eq_real h

lemma integrable_realToCoordOne_of_bounded
    {h : ℝ → ℝ} (hcont : Continuous h) (hbounded : ∀ x, |h x| ≤ 1) :
    Integrable (realToCoordOne h) (Gaussian.coordinateGaussian 1) := by
  refine (integrable_realToCoordOne_iff).2 ?_
  refine integrable_of_bounded_prob (M := 1) hcont.measurable ?_
  intro x
  exact hbounded x

lemma ornsteinUhlenbeckReal_mem_Icc_of_bounds
    {h : ℝ → ℝ} (hcont : Continuous h) {c t x : ℝ}
    (hc : 0 < c) (hlower : ∀ y, c ≤ h y) (hupper : ∀ y, h y ≤ 1) :
    c ≤ ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x) ∧
      ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x) ≤ 1 := by
  let μ : Measure (Fin 1 → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin 1 => ProbabilityTheory.gaussianReal 0 1)
  let F : (Fin 1 → ℝ) → ℝ :=
    fun z =>
      realToCoordOne h
        (fun i =>
          Real.exp (-t) * (fun _ : Fin 1 => x) i +
            Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)
  have hmeas :
      Measurable F := by
    have haff :
        Measurable (fun z : Fin 1 → ℝ =>
          Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0) := by
      exact measurable_const.add (measurable_const.mul (measurable_pi_apply 0))
    simpa [F, realToCoordOne, Function.comp_def] using hcont.measurable.comp haff
  have hF_int : Integrable F μ := by
    refine integrable_of_bounded_prob (M := 1) hmeas ?_
    intro z
    have hz_lower :
        c ≤ h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0) :=
      hlower _
    have hz_upper :
        h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0) ≤ 1 :=
      hupper _
    have hnonneg : 0 ≤ F z := by
      simpa [F, realToCoordOne] using le_trans hc.le hz_lower
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have : F z ≤ 1 := by
      simpa [F, realToCoordOne] using hz_upper
    exact this
  have hconst_int : Integrable (fun _ : Fin 1 → ℝ => c) μ := integrable_const c
  have hone_int : Integrable (fun _ : Fin 1 → ℝ => (1 : ℝ)) μ := integrable_const 1
  have hlower_int :
      ∫ z, c ∂μ ≤ ∫ z, F z ∂μ := by
    refine integral_mono hconst_int hF_int ?_
    intro z
    simpa [F, realToCoordOne] using hlower (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0)
  have hupper_int :
      ∫ z, F z ∂μ ≤ ∫ z, (1 : ℝ) ∂μ := by
    refine integral_mono hF_int hone_int ?_
    intro z
    simpa [F, realToCoordOne] using hupper (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0)
  constructor
  · simpa [ornsteinUhlenbeck', gaussianNoiseOp, realToCoordOne, F] using hlower_int
  · simpa [ornsteinUhlenbeck', gaussianNoiseOp, realToCoordOne, F] using hupper_int

lemma realToCoordOne_continuous {h : ℝ → ℝ} (hcont : Continuous h) :
    Continuous (realToCoordOne h) := by
  exact hcont.comp (continuous_apply 0)

lemma realToCoordOne_contDiff {k : WithTop ℕ∞} {h : ℝ → ℝ}
    (hsmooth : ContDiff ℝ k h) :
    ContDiff ℝ k (realToCoordOne h) := by
  have hproj : ContDiff ℝ k (fun x : Fin 1 → ℝ => x 0) := by
    convert ((ContinuousLinearMap.proj 0 : (Fin 1 → ℝ) →L[ℝ] ℝ)).contDiff using 1
    ext x
    rfl
  change ContDiff ℝ k (fun x : Fin 1 → ℝ => h (x 0))
  simpa [Function.comp_def] using hsmooth.comp hproj

lemma realToCoordOne_range_of_smoothInput
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h) :
    ∀ x, 0 ≤ realToCoordOne h x ∧ realToCoordOne h x ≤ 1 := by
  intro x
  simpa [realToCoordOne] using hh.range (x 0)

lemma ornsteinUhlenbeckReal_mem_Icc_of_smoothInput
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c t x : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) :
    c ≤ ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x) ∧
      ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x) ≤ 1 := by
  exact
    ornsteinUhlenbeckReal_mem_Icc_of_bounds
      hh.smooth.continuous hc hlower (fun y => (hh.range y).2)

lemma deriv_ornsteinUhlenbeck_real_eq
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {t x : ℝ} (ht : 0 < t) :
    deriv (fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z)) x =
      Real.exp (-t) *
        ∫ z : Fin 1 → ℝ,
          deriv h
            (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0)
            ∂Gaussian.coordinateGaussian 1 := by
  have hgrad :=
    Gaussian.gradient_ornsteinUhlenbeck'
      (f := realToCoordOne h) (n := 1) (t := t) (x := fun _ : Fin 1 => x)
      (hf := realToCoordOne_range_of_smoothInput hh)
      (ht := ht)
      (hf_smooth := (mooGaussianAεSmoothInput_coordOne_of_real hh).smooth.of_le (by norm_num))
      (hf_grad_growth := by
        rcases hh.deriv_growth with ⟨C, m, hC, hm, hbound⟩
        refine ⟨C, m, hC, hm, ?_⟩
        intro i y
        fin_cases i
        have hy0 : ‖y 0‖ ≤ ‖y‖ := by
          simpa [Real.norm_eq_abs] using (Gaussian.BobkovHelpers.abs_coord_le_norm y 0)
        have hpow : ‖y 0‖ ^ m ≤ ‖y‖ ^ m := Real.rpow_le_rpow (norm_nonneg _) hy0 hm
        calc
          ‖gradient' (realToCoordOne h) y 0‖ = ‖deriv h (y 0)‖ := by
            change ‖gradient' (fun y : Fin 1 → ℝ => h (y 0)) y 0‖ = ‖deriv h (y 0)‖
            exact congrArg norm (gradient'_coord_one_eq_deriv (h := h) (x := y))
          _ ≤ C * (1 + ‖y 0‖ ^ m) := hbound (y 0)
          _ ≤ C * (1 + ‖y‖ ^ m) := by gcongr)
      (i := 0)
  calc
    deriv (fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z)) x
        = gradient' (ornsteinUhlenbeck' 1 t (realToCoordOne h)) (fun _ : Fin 1 => x) 0 := by
            have hfun :
                ornsteinUhlenbeck' 1 t (realToCoordOne h) =
                  fun y : Fin 1 → ℝ =>
                    ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ : Fin 1 => y 0) := by
              funext y
              congr 1
              funext i
              fin_cases i
              rfl
            rw [hfun]
            exact
              (gradient'_coord_one_eq_deriv
                (h := fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z))
                (x := fun _ : Fin 1 => x)).symm
    _ =
        Real.exp (-t) *
          ∫ z : Fin 1 → ℝ,
            gradient' (realToCoordOne h)
              (fun j => Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z j) 0
              ∂Gaussian.coordinateGaussian 1 := by
                have hsigma : Real.sqrt (1 - Real.exp (-(2 * t))) = Real.sqrt (1 - Real.exp (-t) ^ 2) := by
                  congr 1
                  rw [show Real.exp (-(2 * t)) = Real.exp (-t) ^ (2 : ℕ) by
                    rw [← Real.exp_nat_mul]
                    ring_nf]
                simpa [hsigma, Gaussian.coordinateGaussian] using hgrad
    _ =
        Real.exp (-t) *
          ∫ z : Fin 1 → ℝ,
            deriv h
              (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0)
              ∂Gaussian.coordinateGaussian 1 := by
            have hEq :
                (fun z : Fin 1 → ℝ =>
                  gradient' (realToCoordOne h)
                    (fun j => Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z j) 0)
                  =
                (fun z : Fin 1 → ℝ =>
                  deriv h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0)) := by
                    funext z
                    have hz :
                        (fun j : Fin 1 => Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z j)
                          =
                        (fun _ : Fin 1 => Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0) := by
                          funext j
                          fin_cases j
                          rfl
                    rw [hz]
                    change
                      gradient'
                          (fun y : Fin 1 → ℝ => h (y 0))
                          (fun _ : Fin 1 =>
                            Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0) 0 =
                        deriv h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0)
                    exact
                      gradient'_coord_one_eq_deriv h
                        (fun _ : Fin 1 => Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0)
            rw [hEq]

lemma integrable_gaussianFisherReal_integrand_of_smoothInput
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) :
    Integrable (fun x : ℝ => ((deriv h x) ^ (2 : ℕ)) / h x)
      (ProbabilityTheory.gaussianReal 0 1) := by
  rcases hh.deriv_growth with ⟨C, m, hC, hm, hbound⟩
  have hint_pow : Integrable (fun x : ℝ => |x| ^ (2 * m))
      (ProbabilityTheory.gaussianReal 0 1) :=
    integrable_abs_rpow_gaussianReal (show 0 ≤ 2 * m by nlinarith)
  have hint_dom :
      Integrable (fun x : ℝ => ((C ^ (2 : ℕ)) / c) * (2 + 2 * |x| ^ (2 * m)))
        (ProbabilityTheory.gaussianReal 0 1) := by
    simpa [mul_add, mul_assoc, mul_left_comm, mul_comm] using
      ((integrable_const 2).add (hint_pow.const_mul (2 : ℝ))).const_mul
        (((C ^ (2 : ℕ)) / c) : ℝ)
  refine hint_dom.mono' ?_ ?_
  · have hderiv_cont : Continuous (deriv h) :=
      hh.smooth.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hh_meas : Measurable h := hh.smooth.continuous.measurable
    have hderiv_meas : Measurable (deriv h) := hderiv_cont.measurable
    exact (hderiv_meas.pow_const 2).div hh_meas |>.aestronglyMeasurable
  · filter_upwards with x
    have hxpos : 0 < h x := lt_of_lt_of_le hc (hlower x)
    have hnorm_deriv : |deriv h x| ≤ C * (1 + |x| ^ m) := by
      simpa [Real.norm_eq_abs] using hbound x
    have hsq : (deriv h x) ^ (2 : ℕ) ≤ (C * (1 + |x| ^ m)) ^ (2 : ℕ) := by
      have habs := abs_le.mp hnorm_deriv
      have hupper : deriv h x ≤ C * (1 + |x| ^ m) := habs.2
      have hlower : -(C * (1 + |x| ^ m)) ≤ deriv h x := by
        linarith [habs.1]
      nlinarith
    have hdiv :
        ((deriv h x) ^ (2 : ℕ)) / h x ≤ ((C * (1 + |x| ^ m)) ^ (2 : ℕ)) / c := by
      calc
        ((deriv h x) ^ (2 : ℕ)) / h x ≤ ((deriv h x) ^ (2 : ℕ)) / c := by
          exact div_le_div_of_nonneg_left (by positivity) hc (hlower x)
        _ ≤ ((C * (1 + |x| ^ m)) ^ (2 : ℕ)) / c := by
          exact div_le_div_of_nonneg_right hsq hc.le
    have hpow_nonneg : 0 ≤ 1 + |x| ^ m := by positivity
    have hsquare :
        ((C * (1 + |x| ^ m)) ^ (2 : ℕ)) / c =
          ((C ^ (2 : ℕ)) / c) * (1 + |x| ^ m) ^ (2 : ℕ) := by
      field_simp [hc.ne']
    calc
      ‖((deriv h x) ^ (2 : ℕ)) / h x‖
          = ((deriv h x) ^ (2 : ℕ)) / h x := by
              rw [Real.norm_eq_abs, abs_of_nonneg]
              positivity
      _ ≤ ((C * (1 + |x| ^ m)) ^ (2 : ℕ)) / c := hdiv
      _ = ((C ^ (2 : ℕ)) / c) * (1 + |x| ^ m) ^ (2 : ℕ) := hsquare
      _ ≤ ((C ^ (2 : ℕ)) / c) * (2 + 2 * |x| ^ (2 * m)) := by
            gcongr
            exact sq_one_add_rpow_le_two_add_two_rpow (x := x) (m := m)

lemma gaussianFisherReal_integrand_le_poly_of_smoothInput
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : ℝ,
        ((deriv h x) ^ (2 : ℕ)) / h x ≤ C * (1 + |x| ^ m) := by
  rcases hh.deriv_growth with ⟨C, m, hC, hm, hbound⟩
  refine ⟨(C ^ (2 : ℕ)) / c * 2, 2 * m, by positivity, by nlinarith, ?_⟩
  intro x
  have hxpos : 0 < h x := lt_of_lt_of_le hc (hlower x)
  have hnorm_deriv : |deriv h x| ≤ C * (1 + |x| ^ m) := by
    simpa [Real.norm_eq_abs] using hbound x
  have hsq : (deriv h x) ^ (2 : ℕ) ≤ (C * (1 + |x| ^ m)) ^ (2 : ℕ) := by
    have habs := abs_le.mp hnorm_deriv
    have hupper : deriv h x ≤ C * (1 + |x| ^ m) := habs.2
    have hlower : -(C * (1 + |x| ^ m)) ≤ deriv h x := by
      linarith [habs.1]
    nlinarith
  have hdiv :
      ((deriv h x) ^ (2 : ℕ)) / h x ≤ ((C * (1 + |x| ^ m)) ^ (2 : ℕ)) / c := by
    calc
      ((deriv h x) ^ (2 : ℕ)) / h x ≤ ((deriv h x) ^ (2 : ℕ)) / c := by
        exact div_le_div_of_nonneg_left (by positivity) hc (hlower x)
      _ ≤ ((C * (1 + |x| ^ m)) ^ (2 : ℕ)) / c := by
        exact div_le_div_of_nonneg_right hsq hc.le
  have hsquare :
      ((C * (1 + |x| ^ m)) ^ (2 : ℕ)) / c =
        ((C ^ (2 : ℕ)) / c) * (1 + |x| ^ m) ^ (2 : ℕ) := by
    field_simp [hc.ne']
  calc
    ((deriv h x) ^ (2 : ℕ)) / h x
      ≤ ((C ^ (2 : ℕ)) / c) * (1 + |x| ^ m) ^ (2 : ℕ) := by
          simpa [hsquare] using hdiv
    _ ≤ ((C ^ (2 : ℕ)) / c) * (2 + 2 * |x| ^ (2 * m)) := by
          gcongr
          exact sq_one_add_rpow_le_two_add_two_rpow (x := x) (m := m)
    _ = ((C ^ (2 : ℕ)) / c * 2) * (1 + |x| ^ (2 * m)) := by ring

lemma ornsteinUhlenbeckReal_fisher_rhs_integrable
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c t : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) (ht : 0 < t) :
    Integrable
      (fun x =>
        ∫ w, ((deriv h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)) ^ (2 : ℕ)) /
          h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
          ∂ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.gaussianReal 0 1) := by
  let K : ℝ → ℝ := fun y => ((deriv h y) ^ (2 : ℕ)) / h y
  rcases gaussianFisherReal_integrand_le_poly_of_smoothInput hh hc hlower with
    ⟨C, m, hC, hm, hbound⟩
  let M : ℝ := ∫ w : ℝ, (1 + |w| ^ m) ∂ProbabilityTheory.gaussianReal 0 1
  have hM_int :
      Integrable (fun w : ℝ => 1 + |w| ^ m) (ProbabilityTheory.gaussianReal 0 1) := by
    exact (integrable_const 1).add (integrable_abs_rpow_gaussianReal hm)
  have hKcoord_meas : Measurable (realToCoordOne K) := by
    have hderiv_cont : Continuous (deriv h) :=
      hh.smooth.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
    have hnonzero : ∀ y, h y ≠ 0 := by
      intro y hy
      have hypos : 0 < h y := lt_of_lt_of_le hc (hlower y)
      linarith
    have hK_cont : Continuous K := by
      exact ((hderiv_cont.pow 2).div hh.smooth.continuous hnonzero)
    exact (realToCoordOne_continuous hK_cont).measurable
  have hmeas :
      Measurable
        (fun x =>
          ∫ w, K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
            ∂ProbabilityTheory.gaussianReal 0 1) := by
    have hsm :
        StronglyMeasurable (ornsteinUhlenbeck' 1 t (realToCoordOne K)) :=
      stronglyMeasurable_gaussianNoiseOp 1 (Real.exp (-t)) (realToCoordOne K) hKcoord_meas
    have hconst_meas : Measurable (fun x : ℝ => (fun _ : Fin 1 => x)) := by
      refine Measurable.of_eval ?_
      intro i
      exact measurable_id
    have hEq :
        (fun x =>
          ∫ w, K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
            ∂ProbabilityTheory.gaussianReal 0 1) =
          fun x => ornsteinUhlenbeck' 1 t (realToCoordOne K) (fun _ => x) := by
      funext x
      symm
      simpa [Gaussian.gaussianMean, _root_.gaussianMean, ornsteinUhlenbeck', gaussianNoiseOp,
        realToCoordOne, K] using
        gaussianMean_coord_one_eq_real
          (fun w => K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w))
    rw [hEq]
    exact hsm.measurable.comp hconst_meas
  have hpath_aux :
      ∀ {t x z : ℝ}, 0 < t →
        |Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z|
          ≤ (|x| + 1) * (1 + |z|) := by
    intro t x z ht
    have hρ : |Real.exp (-t)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
    have hσ : |Real.sqrt (1 - Real.exp (-t) ^ 2)| ≤ 1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [show (-2 : ℝ) * t = (-t) + (-t) by ring, Real.exp_add]
        ring
      have hinside_nonneg : 0 ≤ 1 - Real.exp (-t) ^ 2 := by
        rw [hsq]
        linarith [Real.exp_pos (-2 * t), Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
      have hinside_le_one : 1 - Real.exp (-t) ^ 2 ≤ 1 := by
        nlinarith
      have hsqrt_sq : (Real.sqrt (1 - Real.exp (-t) ^ 2)) ^ (2 : ℕ) = 1 - Real.exp (-t) ^ 2 := by
        simpa [pow_two] using (Real.sq_sqrt hinside_nonneg)
      have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - Real.exp (-t) ^ 2) := Real.sqrt_nonneg _
      nlinarith
    calc
      |Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z|
          ≤ |Real.exp (-t)| * |x| + |Real.sqrt (1 - Real.exp (-t) ^ 2)| * |z| := by
              have := norm_add_le (Real.exp (-t) * x) (Real.sqrt (1 - Real.exp (-t) ^ 2) * z)
              simpa [Real.norm_eq_abs, abs_mul] using this
      _ ≤ |x| + |z| := by
            exact add_le_add
              (mul_le_of_le_one_left (abs_nonneg _) hρ)
              (mul_le_of_le_one_left (abs_nonneg _) hσ)
      _ ≤ (|x| + 1) * (1 + |z|) := by
            nlinarith [abs_nonneg x, abs_nonneg z]
  have hpoint :
      ∀ x w,
        K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
          ≤ C * ((1 + |x| ^ m) * (1 + |w| ^ m) * (2 : ℝ) ^ (2 * m + 1)) := by
    intro x w
    have hpath : |Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w|
        ≤ (|x| + 1) * (1 + |w|) := hpath_aux ht
    calc
      K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
          ≤ C *
              (1 + |Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w| ^ m) := by
                exact hbound _
      _ ≤ C * (1 + ((|x| + 1) * (1 + |w|)) ^ m) := by
            gcongr
      _ = C * (1 + (|x| + 1) ^ m * (1 + |w|) ^ m) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ C * ((1 + |x| ^ m) * ((2 : ℝ) ^ (2 * m + 1) * (1 + |w| ^ m))) := by
            have hx : (|x| + 1) ^ m ≤ (2 : ℝ) ^ m * (1 + |x| ^ m) := by
              simpa [add_comm] using Gaussian.one_add_rpow_le_two_rpow_mul' hm (abs_nonneg x)
            have hw : (1 + |w|) ^ m ≤ (2 : ℝ) ^ m * (1 + |w| ^ m) := by
              simpa using Gaussian.one_add_rpow_le_two_rpow_mul' hm (abs_nonneg w)
            have hpow_ge_one : 1 ≤ (2 : ℝ) ^ (2 * m) := by
              exact Real.one_le_rpow (by norm_num) (by positivity)
            have hbase : 1 ≤ (1 + |x| ^ m) * (1 + |w| ^ m) := by
              have hx1 : 0 ≤ |x| ^ m := by positivity
              have hw1 : 0 ≤ |w| ^ m := by positivity
              nlinarith
            have hprod :
                (|x| + 1) ^ m * (1 + |w|) ^ m ≤
                  (2 : ℝ) ^ (2 * m) * ((1 + |x| ^ m) * (1 + |w| ^ m)) := by
              have htwopow :
                  (2 : ℝ) ^ m * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
                rw [show (2 * m : ℝ) = m + m by ring]
                rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2)]
              calc
                (|x| + 1) ^ m * (1 + |w|) ^ m
                    ≤ ((2 : ℝ) ^ m * (1 + |x| ^ m)) * ((2 : ℝ) ^ m * (1 + |w| ^ m)) := by
                        exact mul_le_mul hx hw (by positivity) (by positivity)
                _ = (2 : ℝ) ^ (2 * m) * ((1 + |x| ^ m) * (1 + |w| ^ m)) := by
                      calc
                        ((2 : ℝ) ^ m * (1 + |x| ^ m)) * ((2 : ℝ) ^ m * (1 + |w| ^ m))
                            = ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * ((1 + |x| ^ m) * (1 + |w| ^ m)) := by
                                ring
                        _ = (2 : ℝ) ^ (2 * m) * ((1 + |x| ^ m) * (1 + |w| ^ m)) := by
                                rw [htwopow]
            have hbase' : 1 ≤ (2 : ℝ) ^ (2 * m) * ((1 + |x| ^ m) * (1 + |w| ^ m)) := by
              nlinarith
            have hsum :
                1 + (|x| + 1) ^ m * (1 + |w|) ^ m ≤
                  2 * ((2 : ℝ) ^ (2 * m) * ((1 + |x| ^ m) * (1 + |w| ^ m))) := by
              nlinarith [hprod, hbase']
            have htwopow' :
                2 * ((2 : ℝ) ^ (2 * m) * ((1 + |x| ^ m) * (1 + |w| ^ m))) =
                  (1 + |x| ^ m) * ((2 : ℝ) ^ (2 * m + 1) * (1 + |w| ^ m)) := by
              have hpow :
                  (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by
                rw [show (2 * m + 1 : ℝ) = 1 + 2 * m by ring]
                rw [Real.rpow_add (by positivity : (0 : ℝ) < 2)]
                norm_num
              rw [hpow]
              ring
            have hinside_le :
                1 + (|x| + 1) ^ m * (1 + |w|) ^ m ≤
                  (1 + |x| ^ m) * ((2 : ℝ) ^ (2 * m + 1) * (1 + |w| ^ m)) := by
              rw [← htwopow']
              exact hsum
            exact mul_le_mul_of_nonneg_left hinside_le hC.le
      _ = C * ((1 + |x| ^ m) * (1 + |w| ^ m) * (2 : ℝ) ^ (2 * m + 1)) := by ring
  have hleft_int :
      ∀ x,
        Integrable
          (fun w => K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w))
          (ProbabilityTheory.gaussianReal 0 1) := by
    intro x
    have hright_int :
        Integrable
          (fun w => C * ((1 + |x| ^ m) * (1 + |w| ^ m) * (2 : ℝ) ^ (2 * m + 1)))
          (ProbabilityTheory.gaussianReal 0 1) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hM_int.const_mul (C * (1 + |x| ^ m) * (2 : ℝ) ^ (2 * m + 1))
    refine hright_int.mono' ?_ ?_
    · have hderiv_cont : Continuous (deriv h) :=
          hh.smooth.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
      have hh_meas : Measurable h := hh.smooth.continuous.measurable
      have hK_meas : Measurable K := by
        change Measurable (fun a => (deriv h a ^ (2 : ℕ)) / h a)
        exact (hderiv_cont.measurable.pow_const 2).div hh_meas
      have haff_meas :
          Measurable (fun w : ℝ => Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w) := by
        exact measurable_const.add (measurable_const.mul measurable_id)
      exact (hK_meas.comp haff_meas).aestronglyMeasurable
    · filter_upwards with w
      have hK_nonneg :
          0 ≤ K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w) := by
        unfold K
        exact div_nonneg (sq_nonneg _) (le_trans hc.le (hlower _))
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · exact hpoint x w
      · exact hK_nonneg
  have hdom :
      ∀ x,
        (∫ w, K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
            ∂ProbabilityTheory.gaussianReal 0 1)
          ≤ C * (2 : ℝ) ^ (2 * m + 1) * (1 + |x| ^ m) * M := by
    intro x
    have hright_int :
        Integrable
          (fun w => C * ((1 + |x| ^ m) * (1 + |w| ^ m) * (2 : ℝ) ^ (2 * m + 1)))
          (ProbabilityTheory.gaussianReal 0 1) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        hM_int.const_mul (C * (1 + |x| ^ m) * (2 : ℝ) ^ (2 * m + 1))
    calc
      ∫ w, K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
          ∂ProbabilityTheory.gaussianReal 0 1
        ≤ ∫ w, C * ((1 + |x| ^ m) * (1 + |w| ^ m) * (2 : ℝ) ^ (2 * m + 1))
            ∂ProbabilityTheory.gaussianReal 0 1 := by
              refine integral_mono (hleft_int x) hright_int ?_
              intro w
              exact hpoint x w
      _ = C * (2 : ℝ) ^ (2 * m + 1) * (1 + |x| ^ m) * M := by
            rw [show (fun w : ℝ => C * ((1 + |x| ^ m) * (1 + |w| ^ m) * (2 : ℝ) ^ (2 * m + 1))) =
                fun w : ℝ => (C * (2 : ℝ) ^ (2 * m + 1) * (1 + |x| ^ m)) * (1 + |w| ^ m) by
                  funext w
                  ring_nf]
            rw [integral_const_mul]
  have hdom_int :
      Integrable
        (fun x => C * (2 : ℝ) ^ (2 * m + 1) * (1 + |x| ^ m) * M)
        (ProbabilityTheory.gaussianReal 0 1) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      ((integrable_const 1).add (integrable_abs_rpow_gaussianReal hm)).const_mul
        (C * (2 : ℝ) ^ (2 * m + 1) * M)
  refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  have hnonneg_int :
      0 ≤ ∫ w, K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
        ∂ProbabilityTheory.gaussianReal 0 1 := by
    refine integral_nonneg ?_
    intro w
    unfold K
    exact div_nonneg (sq_nonneg _) (le_trans hc.le (hlower _))
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg_int]
  simpa [K, mul_assoc, mul_left_comm, mul_comm] using hdom x

lemma ou_path_abs_le_mul_one_add
    {t x z : ℝ} (ht : 0 < t) :
    |Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z|
      ≤ (|x| + 1) * (1 + |z|) := by
  have hρ : |Real.exp (-t)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
  have hσ : |Real.sqrt (1 - Real.exp (-t) ^ 2)| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [show (-2 : ℝ) * t = (-t) + (-t) by ring, Real.exp_add]
      ring
    have hinside_nonneg : 0 ≤ 1 - Real.exp (-t) ^ 2 := by
      rw [hsq]
      linarith [Real.exp_pos (-2 * t), Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
    have hinside_le_one : 1 - Real.exp (-t) ^ 2 ≤ 1 := by
      nlinarith
    have hsq_le : Real.sqrt (1 - Real.exp (-t) ^ 2) * Real.sqrt (1 - Real.exp (-t) ^ 2) ≤ 1 := by
      calc
        Real.sqrt (1 - Real.exp (-t) ^ 2) * Real.sqrt (1 - Real.exp (-t) ^ 2)
            = 1 - Real.exp (-t) ^ 2 := by
                simpa [pow_two] using (Real.sq_sqrt hinside_nonneg)
        _ ≤ 1 := hinside_le_one
    nlinarith [Real.sqrt_nonneg (1 - Real.exp (-t) ^ 2), hsq_le]
  calc
    |Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z|
        ≤ |Real.exp (-t)| * |x| + |Real.sqrt (1 - Real.exp (-t) ^ 2)| * |z| := by
            have := norm_add_le (Real.exp (-t) * x) (Real.sqrt (1 - Real.exp (-t) ^ 2) * z)
            simpa [Real.norm_eq_abs, abs_mul] using this
    _ ≤ |x| + |z| := by
          exact add_le_add
            (mul_le_of_le_one_left (abs_nonneg _) hρ)
            (mul_le_of_le_one_left (abs_nonneg _) hσ)
    _ ≤ (|x| + 1) * (1 + |z|) := by
          nlinarith [abs_nonneg x, abs_nonneg z]

lemma deriv_ornsteinUhlenbeck_real_eq_realIntegral
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {t x : ℝ} (ht : 0 < t) :
    deriv (fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z)) x =
      Real.exp (-t) *
        ∫ w, deriv h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
          ∂ProbabilityTheory.gaussianReal 0 1 := by
  rw [deriv_ornsteinUhlenbeck_real_eq hh ht]
  simpa [Gaussian.gaussianMean, _root_.gaussianMean, realToCoordOne] using
    gaussianMean_coord_one_eq_real
      (fun w => deriv h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w))

lemma ornsteinUhlenbeckReal_fisher_pointwise_le
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c t x : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) (ht : 0 < t) :
    ((deriv (fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z)) x) ^ (2 : ℕ)) /
        ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)
      ≤ Real.exp (-2 * t) *
        ∫ w, ((deriv h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)) ^ (2 : ℕ)) /
          h (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
          ∂ProbabilityTheory.gaussianReal 0 1 := by
  let Y : ℝ → ℝ :=
    fun w => Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w
  let a : ℝ → ℝ := fun w => deriv h (Y w) / Real.sqrt (h (Y w))
  let b : ℝ → ℝ := fun w => Real.sqrt (h (Y w))
  have hY_meas : Measurable Y := by
    unfold Y
    exact measurable_const.add (measurable_const.mul measurable_id)
  have hb_meas : Measurable b := by
    unfold b
    exact (Continuous.measurable Real.continuous_sqrt).comp
      (hh.smooth.continuous.measurable.comp hY_meas)
  have ha_meas : Measurable a := by
    unfold a
    exact (hh.smooth.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).measurable.comp hY_meas |>.div
      ((Continuous.measurable Real.continuous_sqrt).comp (hh.smooth.continuous.measurable.comp hY_meas))
  have hPt_bounds := ornsteinUhlenbeckReal_mem_Icc_of_smoothInput hh hc hlower (x := x) (t := t)
  have hYlower : ∀ w, c ≤ h (Y w) := by
    intro w
    exact hlower (Y w)
  have hb_sq_pointwise : ∀ w, (b w) ^ (2 : ℕ) = h (Y w) := by
    intro w
    simp [b, Real.sq_sqrt (le_trans hc.le (hYlower w))]
  have hb_sq_int : Integrable (fun w => (b w) ^ (2 : ℕ)) (ProbabilityTheory.gaussianReal 0 1) := by
    refine integrable_of_bounded_prob (M := 1) ?_ ?_
    · exact hb_meas.pow_const 2
    · intro w
      rw [hb_sq_pointwise w]
      have hw1 : h (Y w) ≤ 1 := (hh.range (Y w)).2
      rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hc.le (hYlower w))]
      exact hw1
  have ha_sq_int : Integrable (fun w => (a w) ^ (2 : ℕ)) (ProbabilityTheory.gaussianReal 0 1) := by
    rcases hh.deriv_growth with ⟨C, m, hC, hm, hbound⟩
    have hint_pow : Integrable (fun w : ℝ => |w| ^ (2 * m)) (ProbabilityTheory.gaussianReal 0 1) :=
      integrable_abs_rpow_gaussianReal (show 0 ≤ 2 * m by nlinarith)
    have hdom :
        Integrable
          (fun w : ℝ =>
            ((C ^ (2 : ℕ)) / c) *
              (2 + 8 * (((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) ^ (2 : ℕ) * (1 + |w| ^ (2 * m))))
          (ProbabilityTheory.gaussianReal 0 1) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        ((integrable_const 2).add (((integrable_const 1).add hint_pow).const_mul
          (8 * (((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) ^ (2 : ℕ)))).const_mul (((C ^ (2 : ℕ)) / c) : ℝ)
    refine hdom.mono' ?_ ?_
    · exact (ha_meas.pow_const 2).aestronglyMeasurable
    · filter_upwards with w
      have hYpos : 0 < h (Y w) := lt_of_lt_of_le hc (hYlower w)
      have hderiv_bd : |deriv h (Y w)| ≤ C * (1 + |Y w| ^ m) := by
        simpa [Real.norm_eq_abs] using hbound (Y w)
      have hpath : |Y w| ≤ (|x| + 1) * (1 + |w|) := ou_path_abs_le_mul_one_add ht
      have hpow_path :
          |Y w| ^ m ≤ ((|x| + 1) ^ m) * ((1 + |w|) ^ m) := by
        have hA : 0 ≤ |Y w| := abs_nonneg _
        have hB : 0 ≤ (|x| + 1) * (1 + |w|) := by positivity
        calc
          |Y w| ^ m ≤ ((|x| + 1) * (1 + |w|)) ^ m := Real.rpow_le_rpow hA hpath hm
          _ = ((|x| + 1) ^ m) * ((1 + |w|) ^ m) := by
                rw [Real.mul_rpow (by positivity) (by positivity)]
      have hone_pow :
          (1 + |w|) ^ m ≤ (2 : ℝ) ^ m * (1 + |w| ^ m) := by
        simpa using Gaussian.one_add_rpow_le_two_rpow_mul' hm (abs_nonneg w)
      have hY_sq :
          (1 + |Y w| ^ m) ^ (2 : ℕ)
            ≤ 2 + 8 * (((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) ^ (2 : ℕ) * (1 + |w| ^ (2 * m)) := by
        have h1 : |Y w| ^ m ≤ ((|x| + 1) ^ m) * ((2 : ℝ) ^ m * (1 + |w| ^ m)) := by
          calc
            |Y w| ^ m ≤ ((|x| + 1) ^ m) * ((1 + |w|) ^ m) := hpow_path
            _ ≤ ((|x| + 1) ^ m) * ((2 : ℝ) ^ m * (1 + |w| ^ m)) := by
                  gcongr
        have h1' : |Y w| ^ m ≤ (|x| + 1) ^ m * (2 : ℝ) ^ m * (1 + |w| ^ m) := by
          simpa [mul_assoc] using h1
        have h2 :
            (1 + |Y w| ^ m) ^ (2 : ℕ)
              ≤ (1 + (((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) * (1 + |w| ^ m)) ^ (2 : ℕ) := by
          gcongr
        -- simplify the square estimate by elementary algebra
        calc
          (1 + |Y w| ^ m) ^ (2 : ℕ)
              ≤ (1 + (((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) * (1 + |w| ^ m)) ^ (2 : ℕ) := h2
          _ ≤ 2 + 2 * ((((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) * (1 + |w| ^ m)) ^ (2 : ℕ) := by
                have hterm_nonneg :
                    0 ≤ (((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) * (1 + |w| ^ m) := by
                  positivity
                simpa [abs_of_nonneg hterm_nonneg] using
                  (sq_one_add_rpow_le_two_add_two_rpow
                    (x := (((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) * (1 + |w| ^ m)) (m := 1))
          _ ≤ 2 + 8 * (((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) ^ (2 : ℕ) * (1 + |w| ^ (2 * m)) := by
                have hsq_w : (1 + |w| ^ m) ^ (2 : ℕ) ≤ 2 + 2 * |w| ^ (2 * m) := by
                  exact sq_one_add_rpow_le_two_add_two_rpow (x := w) (m := m)
                nlinarith [hsq_w]
      calc
        ‖(a w) ^ (2 : ℕ)‖ = (a w) ^ (2 : ℕ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg]
          positivity
        _ = ((deriv h (Y w)) ^ (2 : ℕ)) / h (Y w) := by
            unfold a
            field_simp [hYpos.ne']
            ring_nf
            rw [Real.sq_sqrt (le_of_lt hYpos)]
        _ ≤ ((C ^ (2 : ℕ)) / c) * (1 + |Y w| ^ m) ^ (2 : ℕ) := by
            have hsq : (deriv h (Y w)) ^ (2 : ℕ) ≤ (C * (1 + |Y w| ^ m)) ^ (2 : ℕ) := by
              have habs := abs_le.mp hderiv_bd
              have hupper : deriv h (Y w) ≤ C * (1 + |Y w| ^ m) := habs.2
              have hlower' : -(C * (1 + |Y w| ^ m)) ≤ deriv h (Y w) := by
                linarith [habs.1]
              nlinarith
            have hdiv :
                ((deriv h (Y w)) ^ (2 : ℕ)) / h (Y w)
                  ≤ ((C * (1 + |Y w| ^ m)) ^ (2 : ℕ)) / c := by
              calc
                ((deriv h (Y w)) ^ (2 : ℕ)) / h (Y w) ≤ ((deriv h (Y w)) ^ (2 : ℕ)) / c := by
                  exact div_le_div_of_nonneg_left (by positivity) hc (hYlower w)
                _ ≤ ((C * (1 + |Y w| ^ m)) ^ (2 : ℕ)) / c := by
                  exact div_le_div_of_nonneg_right hsq hc.le
            have hsquare :
                ((C * (1 + |Y w| ^ m)) ^ (2 : ℕ)) / c =
                  ((C ^ (2 : ℕ)) / c) * (1 + |Y w| ^ m) ^ (2 : ℕ) := by
              field_simp [hc.ne']
            simpa [hsquare] using hdiv
        _ ≤ ((C ^ (2 : ℕ)) / c) *
              (2 + 8 * (((|x| + 1) ^ m) * ((2 : ℝ) ^ m)) ^ (2 : ℕ) * (1 + |w| ^ (2 * m))) := by
              exact mul_le_mul_of_nonneg_left hY_sq (by positivity)
  have hcs :=
    Gaussian.integral_abs_mul_le_sqrt_mul_sqrt
      (μ := ProbabilityTheory.gaussianReal 0 1) a b
      ha_meas.aestronglyMeasurable hb_meas.aestronglyMeasurable ha_sq_int hb_sq_int
  have hrepr :
      (fun w => deriv h (Y w)) = fun w => a w * b w := by
    funext w
    have hYpos : 0 < h (Y w) := lt_of_lt_of_le hc (hYlower w)
    unfold a b
    field_simp [hYpos.ne']
  have hmean :
      ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)
        = ∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1 := by
    rw [ornsteinUhlenbeck', gaussianNoiseOp]
    change
      (∫ z : Fin 1 → ℝ, h (Y (z 0)) ∂_root_.gaussianPi 1) =
        ∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1
    simpa [Gaussian.gaussianMean, _root_.gaussianMean, realToCoordOne] using
      gaussianMean_coord_one_eq_real (fun w => h (Y w))
  have hderiv :
      deriv (fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z)) x
        = Real.exp (-t) * ∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1 := by
    rw [deriv_ornsteinUhlenbeck_real_eq_realIntegral hh ht, hrepr]
  have hnonneg_h :
      0 ≤ ∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1 := by
    have := integral_nonneg (μ := ProbabilityTheory.gaussianReal 0 1)
      (fun w => le_trans hc.le (hYlower w))
    simpa using this
  rw [hderiv, hmean]
  have hmain :
      (Real.exp (-t) * ∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1) ^ (2 : ℕ) /
          ∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1
        ≤
        Real.exp (-2 * t) *
          ∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1 := by
    have habs_int :
        |∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1|
          ≤ Real.sqrt (∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) *
              Real.sqrt (∫ w, (b w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) := by
      have hnorm := norm_integral_le_integral_norm (μ := ProbabilityTheory.gaussianReal 0 1) (f := fun w => a w * b w)
      rw [Real.norm_eq_abs] at hnorm
      have habs_mul :
          ∫ w, ‖a w * b w‖ ∂ProbabilityTheory.gaussianReal 0 1
            = ∫ w, |a w| * |b w| ∂ProbabilityTheory.gaussianReal 0 1 := by
              congr 1
              funext w
              rw [Real.norm_eq_abs, abs_mul]
      calc
        |∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1|
            ≤ ∫ w, |a w| * |b w| ∂ProbabilityTheory.gaussianReal 0 1 := by
                simpa [habs_mul] using hnorm
        _ ≤ Real.sqrt (∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) *
              Real.sqrt (∫ w, (b w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) := hcs
    have hb_sq :
        ∫ w, (b w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1
          = ∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1 := by
      congr 1
      funext w
      exact hb_sq_pointwise w
    have hden_pos : 0 < ∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1 := by
      have hconst : ∫ w, c ∂ProbabilityTheory.gaussianReal 0 1 = c := by simp
      have hmono := integral_mono (integrable_const c) hb_sq_int
        (by intro w; simpa [hb_sq_pointwise w] using hYlower w)
      rw [hconst] at hmono
      linarith
    have hsq_abs :
        (∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1) ^ (2 : ℕ)
          = |∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1| ^ (2 : ℕ) := by
      rw [sq_abs]
    have habs_int' :
        |∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1|
          ≤ Real.sqrt (∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) *
              Real.sqrt (∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1) := by
      simpa [hb_sq] using habs_int
    have hsq_le :
        (∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1) ^ (2 : ℕ)
          ≤ (∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) *
              (∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1) := by
      rw [hsq_abs]
      have hA_nonneg : 0 ≤ ∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1 := by
        refine integral_nonneg ?_
        intro w
        positivity
      have hB_nonneg : 0 ≤ ∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1 := by
        exact hnonneg_h
      have hsquare :
          |∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1| ^ (2 : ℕ)
            ≤
            (Real.sqrt (∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) *
              Real.sqrt (∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1)) ^ (2 : ℕ) := by
        gcongr
      have hsqrtA :
          (Real.sqrt (∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1)) ^ (2 : ℕ)
            = ∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1 := by
        simpa [pow_two] using Real.sq_sqrt hA_nonneg
      have hsqrtB :
          (Real.sqrt (∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1)) ^ (2 : ℕ)
            = ∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1 := by
        simpa [pow_two] using Real.sq_sqrt hB_nonneg
      calc
        |∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1| ^ (2 : ℕ)
            ≤
            (Real.sqrt (∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) *
              Real.sqrt (∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1)) ^ (2 : ℕ) := hsquare
        _ = (∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1) *
              (∫ w, h (Y w) ∂ProbabilityTheory.gaussianReal 0 1) := by
              rw [mul_pow, hsqrtA, hsqrtB]
    have hρ_nonneg : 0 ≤ Real.exp (-2 * t) := by positivity
    have hρsq : (Real.exp (-t)) ^ (2 : ℕ) = Real.exp (-2 * t) := by
      rw [show (-2 : ℝ) * t = (-t) + (-t) by ring, Real.exp_add]
      ring
    have hscale :
        (Real.exp (-t) * ∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1) ^ (2 : ℕ)
          =
        Real.exp (-2 * t) *
          (∫ w, a w * b w ∂ProbabilityTheory.gaussianReal 0 1) ^ (2 : ℕ) := by
      rw [mul_pow, hρsq]
    rw [hscale]
    exact (div_le_iff₀ hden_pos).2 <| by
      nlinarith [hsq_le, hb_sq]
  have hsq_a :
    ∫ w, (a w) ^ (2 : ℕ) ∂ProbabilityTheory.gaussianReal 0 1 =
      ∫ w, ((deriv h (Y w)) ^ (2 : ℕ)) / h (Y w) ∂ProbabilityTheory.gaussianReal 0 1 := by
    congr 1
    funext w
    have hYpos : 0 < h (Y w) := lt_of_lt_of_le hc (hYlower w)
    unfold a
    field_simp [hYpos.ne']
    ring_nf
    rw [Real.sq_sqrt (le_of_lt hYpos)]
  simpa [Y, hsq_a] using hmain

/-- Fisher information decays along the Ornstein–Uhlenbeck semigroup:
`I(P_t h) ≤ e^{-2t} I(h)` for a smooth input `h ≥ c > 0` and `t > 0`. -/
lemma gaussianFisherReal_ornsteinUhlenbeck_le
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c t : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) (ht : 0 < t) :
    gaussianFisherReal (fun x => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x))
      ≤ Real.exp (-2 * t) * gaussianFisherReal h := by
  let K : ℝ → ℝ := fun y => ((deriv h y) ^ (2 : ℕ)) / h y
  let lhsFun : ℝ → ℝ :=
    fun x =>
      ((deriv (fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z)) x) ^ (2 : ℕ)) /
        ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)
  let rhsFun : ℝ → ℝ :=
    fun x =>
      Real.exp (-2 * t) *
        ∫ w, K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
          ∂ProbabilityTheory.gaussianReal 0 1
  have hK_int : Integrable K (ProbabilityTheory.gaussianReal 0 1) :=
    integrable_gaussianFisherReal_integrand_of_smoothInput hh hc hlower
  have hrhs_int :
      Integrable rhsFun (ProbabilityTheory.gaussianReal 0 1) := by
    simpa [rhsFun, K] using
      (ornsteinUhlenbeckReal_fisher_rhs_integrable hh hc hlower ht).const_mul
        (Real.exp (-2 * t))
  have hlhs_meas : Measurable lhsFun := by
    have hPt_meas : Measurable (fun x : ℝ => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)) := by
      have hconst_meas : Measurable (fun x : ℝ => (fun _ : Fin 1 => x)) := by
        refine Measurable.of_eval ?_
        intro i
        exact measurable_id
      change Measurable (fun x : ℝ =>
        gaussianNoiseOp 1 (Real.exp (-t)) (realToCoordOne h) (fun _ : Fin 1 => x))
      simpa [Function.comp_def] using
        ((stronglyMeasurable_gaussianNoiseOp 1 (Real.exp (-t)) (realToCoordOne h)
          ((realToCoordOne_continuous hh.smooth.continuous).measurable)).measurable.comp hconst_meas)
    have hderiv_meas : Measurable (fun x : ℝ =>
        deriv (fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z)) x) := by
      let D : ℝ → ℝ := deriv h
      have hD_meas : Measurable (realToCoordOne D) := by
        exact (realToCoordOne_continuous
          (hh.smooth.continuous_deriv (by norm_num : (1 : WithTop ℕ∞) ≤ 3))).measurable
      have hsm :
          StronglyMeasurable (ornsteinUhlenbeck' 1 t (realToCoordOne D)) :=
        stronglyMeasurable_gaussianNoiseOp 1 (Real.exp (-t)) (realToCoordOne D) hD_meas
      have hconst_meas : Measurable (fun x : ℝ => (fun _ : Fin 1 => x)) := by
        refine Measurable.of_eval ?_
        intro i
        exact measurable_id
      have hEq :
          (fun x : ℝ =>
            deriv (fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z)) x)
            =
          (fun x : ℝ => Real.exp (-t) *
            ornsteinUhlenbeck' 1 t (realToCoordOne D) (fun _ => x)) := by
        funext x
        rw [deriv_ornsteinUhlenbeck_real_eq_realIntegral hh ht]
        congr 1
        rw [ornsteinUhlenbeck', gaussianNoiseOp]
        change
          (∫ w : ℝ, D (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
              ∂ProbabilityTheory.gaussianReal 0 1) =
            ∫ z : Fin 1 → ℝ,
              D (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z 0)
              ∂_root_.gaussianPi 1
        simpa [Gaussian.gaussianMean, _root_.gaussianMean, realToCoordOne, D] using
          (gaussianMean_coord_one_eq_real
            (fun w => D (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w))).symm
      rw [hEq]
      exact measurable_const.mul (hsm.measurable.comp hconst_meas)
    change Measurable (fun x =>
      (deriv (fun z => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => z)) x ^ (2 : ℕ)) /
        ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x))
    exact (hderiv_meas.pow_const 2).div hPt_meas
  have hlhs_int :
      Integrable lhsFun (ProbabilityTheory.gaussianReal 0 1) := by
    refine hrhs_int.mono' hlhs_meas.aestronglyMeasurable ?_
    filter_upwards with x
    have hpt := ornsteinUhlenbeckReal_fisher_pointwise_le hh hc hlower ht (x := x)
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · simpa [lhsFun, rhsFun, K] using hpt
    · dsimp [lhsFun]
      exact div_nonneg (sq_nonneg _) <|
        le_trans hc.le (ornsteinUhlenbeckReal_mem_Icc_of_smoothInput hh hc hlower (x := x) (t := t)).1
  have hmono :
      ∫ x, lhsFun x ∂ProbabilityTheory.gaussianReal 0 1
        ≤ ∫ x, rhsFun x ∂ProbabilityTheory.gaussianReal 0 1 := by
    refine integral_mono hlhs_int hrhs_int ?_
    intro x
    simpa [lhsFun, rhsFun, K] using
      ornsteinUhlenbeckReal_fisher_pointwise_le hh hc hlower ht (x := x)
  have hK_coord_int : Integrable (realToCoordOne K) (Gaussian.coordinateGaussian 1) :=
    (integrable_realToCoordOne_iff).2 hK_int
  have hrhs_pt :
      rhsFun =
        fun x : ℝ => Real.exp (-2 * t) * ornsteinUhlenbeck' 1 t (realToCoordOne K) (fun _ => x) := by
    funext x
    have hOU :
        ornsteinUhlenbeck' 1 t (realToCoordOne K) (fun _ => x)
          =
          ∫ w, K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
            ∂ProbabilityTheory.gaussianReal 0 1 := by
      calc
        ornsteinUhlenbeck' 1 t (realToCoordOne K) (fun _ => x)
            = Gaussian.gaussianMean 1
                (fun z : Fin 1 → ℝ =>
                  realToCoordOne K
                    (fun i => Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)) := by
                rfl
        _ = ∫ w, K (Real.exp (-t) * x + Real.sqrt (1 - Real.exp (-t) ^ 2) * w)
              ∂ProbabilityTheory.gaussianReal 0 1 := by
                rw [gaussianMean_coord_one_eval_eq_real]
                rfl
    simp [rhsFun, hOU]
  have hrhs_eq :
      ∫ x, rhsFun x ∂ProbabilityTheory.gaussianReal 0 1 =
        Real.exp (-2 * t) * gaussianFisherReal h := by
    calc
      ∫ x, rhsFun x ∂ProbabilityTheory.gaussianReal 0 1
          = Real.exp (-2 * t) *
              ∫ x,
                ornsteinUhlenbeck' 1 t (realToCoordOne K) (fun _ => x)
                  ∂ProbabilityTheory.gaussianReal 0 1 := by
              calc
                ∫ x, rhsFun x ∂ProbabilityTheory.gaussianReal 0 1
                    =
                    ∫ x, Real.exp (-2 * t) * ornsteinUhlenbeck' 1 t (realToCoordOne K) (fun _ => x)
                      ∂ProbabilityTheory.gaussianReal 0 1 := by
                        refine MeasureTheory.integral_congr_ae ?_
                        exact Filter.Eventually.of_forall (fun x => by
                          simpa using congrFun hrhs_pt x)
                _ = Real.exp (-2 * t) *
                      ∫ x, ornsteinUhlenbeck' 1 t (realToCoordOne K) (fun _ => x)
                        ∂ProbabilityTheory.gaussianReal 0 1 := by
                          rw [integral_const_mul]
      _ = Real.exp (-2 * t) * Gaussian.gaussianMean 1 (ornsteinUhlenbeck' 1 t (realToCoordOne K)) := by
            rw [gaussianMean_coord_one_eval_eq_real]
      _ = Real.exp (-2 * t) * Gaussian.gaussianMean 1 (realToCoordOne K) := by
            exact congrArg (fun s => Real.exp (-2 * t) * s)
              (Gaussian.ornsteinUhlenbeck'_preserves_mean (realToCoordOne K) hK_coord_int t ht.le)
      _ = Real.exp (-2 * t) * gaussianFisherReal h := by
            rw [gaussianMean_coord_one_eq_real]
            rfl
  calc
    gaussianFisherReal (fun x => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x))
        = ∫ x, lhsFun x ∂ProbabilityTheory.gaussianReal 0 1 := by
            rfl
    _ ≤ ∫ x, rhsFun x ∂ProbabilityTheory.gaussianReal 0 1 := hmono
    _ = Real.exp (-2 * t) * gaussianFisherReal h := hrhs_eq

/-- `Ent(P_t h) → 0` as `t → ∞`, for a smooth input `h ≥ c > 0`. -/
lemma gaussianEntropyReal_tendsto_zero_atTop_of_smoothInput
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) :
    Filter.Tendsto
      (fun t => gaussianEntropyReal (fun x => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)))
      Filter.atTop (nhds 0) := by
  let Pt : ℝ → ℝ → ℝ := fun t x => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)
  let psi : ℝ → ℝ := fun u => u * Real.log u
  let m : ℝ := ∫ x, h x ∂ProbabilityTheory.gaussianReal 0 1
  have hh_cont : Continuous h := hh.smooth.continuous
  have h_int : Integrable h (ProbabilityTheory.gaussianReal 0 1) := by
    refine integrable_of_bounded_prob (M := 1) hh_cont.measurable ?_
    intro x
    have hx := hh.range x
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hcoord_int : Integrable (realToCoordOne h) (Gaussian.coordinateGaussian 1) :=
    (integrable_realToCoordOne_iff).2 h_int
  have hcoord_meas : Measurable (realToCoordOne h) := by
    exact (realToCoordOne_continuous hh_cont).measurable
  have hcoord_bdd : ∃ M : ℝ, ∀ y : Fin 1 → ℝ, |realToCoordOne h y| ≤ M := by
    refine ⟨1, ?_⟩
    intro y
    have hy := hh.range (y 0)
    rw [realToCoordOne, abs_of_nonneg hy.1]
    exact hy.2
  have hF_meas :
      ∀ᶠ t in Filter.atTop,
        AEStronglyMeasurable (fun x => psi (Pt t x)) (ProbabilityTheory.gaussianReal 0 1) := by
    refine Filter.Eventually.of_forall ?_
    intro t
    have hconst_meas : Measurable (fun x : ℝ => (fun _ : Fin 1 => x)) := by
      refine Measurable.of_eval ?_
      intro i
      exact measurable_id
    have hPt_meas : Measurable (Pt t) := by
      change Measurable (fun x : ℝ =>
        gaussianNoiseOp 1 (Real.exp (-t)) (realToCoordOne h) (fun _ : Fin 1 => x))
      simpa [Function.comp_def] using
        ((stronglyMeasurable_gaussianNoiseOp 1 (Real.exp (-t)) (realToCoordOne h) hcoord_meas).measurable.comp
          hconst_meas)
    apply Measurable.aestronglyMeasurable
    exact hPt_meas.mul (Real.measurable_log.comp hPt_meas)
  have hF_bound :
      ∃ C, ∀ᶠ t in Filter.atTop, ∀ᵐ x ∂ProbabilityTheory.gaussianReal 0 1, ‖psi (Pt t x)‖ ≤ C := by
    refine ⟨1 + |Real.log c|, Filter.Eventually.of_forall ?_⟩
    intro t
    refine Filter.Eventually.of_forall ?_
    intro x
    have htx := ornsteinUhlenbeckReal_mem_Icc_of_smoothInput hh hc hlower (t := t) (x := x)
    simpa [psi, Pt, Real.norm_eq_abs] using abs_mul_log_le_of_bounds_real hc htx.1 htx.2
  have hF_lim :
      ∀ᵐ x ∂ProbabilityTheory.gaussianReal 0 1,
        Filter.Tendsto (fun t => psi (Pt t x)) Filter.atTop (nhds (psi m)) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have hpt :
        Filter.Tendsto (fun t => Pt t x) Filter.atTop (nhds m) := by
      have hbase :=
        Gaussian.ornsteinUhlenbeck'_tendsto_mean (realToCoordOne h) (fun _ => x)
          hcoord_int hcoord_meas hcoord_bdd (realToCoordOne_continuous hh_cont)
      have hmean : Gaussian.gaussianMean 1 (realToCoordOne h) = m := by
        simpa [m] using gaussianMean_coord_one_eq_real h
      simpa [Pt, hmean] using hbase
    have hm_lower : c ≤ m := by
      have hmono := integral_mono (integrable_const c) h_int (fun y => hlower y)
      simpa [m] using hmono
    have hm_pos : 0 < m := lt_of_lt_of_le hc hm_lower
    have hpsi_cont : ContinuousAt psi m := by
      have hlog : ContinuousAt Real.log m := Real.continuousAt_log hm_pos.ne'
      exact ContinuousAt.mul continuousAt_id hlog
    exact hpsi_cont.tendsto.comp hpt
  have hInt :=
    MeasureTheory.tendsto_integral_filter_of_norm_le_const
      (μ := ProbabilityTheory.gaussianReal 0 1) (l := Filter.atTop)
      (F := fun t x => psi (Pt t x)) (f := fun _ => psi m)
      hF_meas hF_bound hF_lim
  have hmean_event :
      ∀ᶠ t in Filter.atTop, ∫ x, Pt t x ∂ProbabilityTheory.gaussianReal 0 1 = m := by
    filter_upwards [Filter.eventually_atTop.2 ⟨0, fun t ht => ht⟩] with t ht
    simpa [Pt, m] using ornsteinUhlenbeckReal_preserves_integral h_int ht
  have hmean_tend :
      Filter.Tendsto
        (fun t => (∫ x, Pt t x ∂ProbabilityTheory.gaussianReal 0 1) *
          Real.log (∫ x, Pt t x ∂ProbabilityTheory.gaussianReal 0 1))
        Filter.atTop (nhds (m * Real.log m)) := by
    have hmean_const :
        (fun t => (∫ x, Pt t x ∂ProbabilityTheory.gaussianReal 0 1) *
          Real.log (∫ x, Pt t x ∂ProbabilityTheory.gaussianReal 0 1)) =ᶠ[Filter.atTop]
          fun _ => m * Real.log m := by
      filter_upwards [hmean_event] with t ht
      simp [ht]
    exact tendsto_const_nhds.congr' hmean_const.symm
  have hent_eq :
      (fun t => gaussianEntropyReal (fun x => Pt t x)) =ᶠ[Filter.atTop]
        (fun t => (∫ x, psi (Pt t x) ∂ProbabilityTheory.gaussianReal 0 1) - m * Real.log m) := by
    filter_upwards [hmean_event] with t ht
    simp [gaussianEntropyReal, Pt, psi, m, ht]
  have hsub :
      Filter.Tendsto
        (fun t => (∫ x, psi (Pt t x) ∂ProbabilityTheory.gaussianReal 0 1) - m * Real.log m)
        Filter.atTop (nhds (psi m - m * Real.log m)) := by
    simpa using hInt.sub tendsto_const_nhds
  have hfinal :
      Filter.Tendsto
        (fun t => gaussianEntropyReal (fun x => Pt t x))
        Filter.atTop (nhds (psi m - m * Real.log m)) := hsub.congr' hent_eq.symm
  simpa [psi] using hfinal

/-- `Ent(P_t h) → Ent(h)` as `t → 0⁺`, for a smooth input `h ≥ c > 0`. -/
lemma gaussianEntropyReal_tendsto_at_zero_right_of_smoothInput
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) :
    Filter.Tendsto
      (fun t => gaussianEntropyReal (fun x => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (gaussianEntropyReal h)) := by
  let Pt : ℝ → ℝ → ℝ := fun t x => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)
  let psi : ℝ → ℝ := fun u => u * Real.log u
  let m : ℝ := ∫ x, h x ∂ProbabilityTheory.gaussianReal 0 1
  have hh_cont : Continuous h := hh.smooth.continuous
  have hcoord_meas : Measurable (realToCoordOne h) := by
    exact (realToCoordOne_continuous hh_cont).measurable
  have hcoord_bdd : ∃ M : ℝ, ∀ y : Fin 1 → ℝ, |realToCoordOne h y| ≤ M := by
    refine ⟨1, ?_⟩
    intro y
    have hy := hh.range (y 0)
    rw [realToCoordOne, abs_of_nonneg hy.1]
    exact hy.2
  have h_int : Integrable h (ProbabilityTheory.gaussianReal 0 1) := by
    refine integrable_of_bounded_prob (M := 1) hh_cont.measurable ?_
    intro x
    have hx := hh.range x
    rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
    exact hx.2
  have hF_meas :
      ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        AEStronglyMeasurable (fun x => psi (Pt t x)) (ProbabilityTheory.gaussianReal 0 1) := by
    refine Filter.Eventually.of_forall ?_
    intro t
    have hconst_meas : Measurable (fun x : ℝ => (fun _ : Fin 1 => x)) := by
      refine Measurable.of_eval ?_
      intro i
      exact measurable_id
    have hPt_meas : Measurable (Pt t) := by
      change Measurable (fun x : ℝ =>
        gaussianNoiseOp 1 (Real.exp (-t)) (realToCoordOne h) (fun _ : Fin 1 => x))
      simpa [Function.comp_def] using
        ((stronglyMeasurable_gaussianNoiseOp 1 (Real.exp (-t)) (realToCoordOne h) hcoord_meas).measurable.comp
          hconst_meas)
    apply Measurable.aestronglyMeasurable
    exact hPt_meas.mul (Real.measurable_log.comp hPt_meas)
  have hF_bound :
      ∃ C, ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        ∀ᵐ x ∂ProbabilityTheory.gaussianReal 0 1, ‖psi (Pt t x)‖ ≤ C := by
    refine ⟨1 + |Real.log c|, Filter.Eventually.of_forall ?_⟩
    intro t
    refine Filter.Eventually.of_forall ?_
    intro x
    have htx := ornsteinUhlenbeckReal_mem_Icc_of_smoothInput hh hc hlower (t := t) (x := x)
    simpa [psi, Pt, Real.norm_eq_abs] using abs_mul_log_le_of_bounds_real hc htx.1 htx.2
  have hF_lim :
      ∀ᵐ x ∂ProbabilityTheory.gaussianReal 0 1,
        Filter.Tendsto (fun t => psi (Pt t x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (psi (h x))) := by
    refine Filter.Eventually.of_forall ?_
    intro x
    have hpt :=
      Gaussian.ornsteinUhlenbeck'_tendsto_at_zero_of_bdd_cont
        (realToCoordOne h) (realToCoordOne_continuous hh_cont) hcoord_bdd (fun _ => x)
    have hx_pos : 0 < h x := lt_of_lt_of_le hc (hlower x)
    have hpsi_cont : ContinuousAt psi (h x) := by
      have hlog : ContinuousAt Real.log (h x) := Real.continuousAt_log hx_pos.ne'
      exact ContinuousAt.mul continuousAt_id hlog
    simpa [Pt, realToCoordOne, Function.comp_def] using hpsi_cont.tendsto.comp hpt
  have hInt :=
    MeasureTheory.tendsto_integral_filter_of_norm_le_const
      (μ := ProbabilityTheory.gaussianReal 0 1) (l := nhdsWithin 0 (Set.Ioi 0))
      (F := fun t x => psi (Pt t x)) (f := fun x => psi (h x))
      hF_meas hF_bound hF_lim
  have hmean_event :
      ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0),
        ∫ x, Pt t x ∂ProbabilityTheory.gaussianReal 0 1 = m := by
    refine Filter.mem_of_superset self_mem_nhdsWithin ?_
    intro t ht
    simpa [Pt, m] using ornsteinUhlenbeckReal_preserves_integral h_int ht.le
  have hent_eq :
      (fun t => gaussianEntropyReal (fun x => Pt t x)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun t => (∫ x, psi (Pt t x) ∂ProbabilityTheory.gaussianReal 0 1) - m * Real.log m) := by
    filter_upwards [hmean_event] with t ht
    simp [gaussianEntropyReal, Pt, psi, m, ht]
  have hsub :
      Filter.Tendsto
        (fun t => (∫ x, psi (Pt t x) ∂ProbabilityTheory.gaussianReal 0 1) - m * Real.log m)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((∫ x, psi (h x) ∂ProbabilityTheory.gaussianReal 0 1) - m * Real.log m)) := by
    exact hInt.sub tendsto_const_nhds
  have hfinal :
      Filter.Tendsto
        (fun t => gaussianEntropyReal (fun x => Pt t x))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((∫ x, psi (h x) ∂ProbabilityTheory.gaussianReal 0 1) - m * Real.log m)) :=
    hsub.congr' hent_eq.symm
  simpa [gaussianEntropyReal, psi, m] using hfinal

/-- **Gaussian log-Sobolev inequality on `ℝ`** for smooth inputs: `Ent(h) ≤ ½ I(h)` for every
`h ∈ MooGaussianRealSmoothInput` with `h ≥ c > 0`. -/
theorem gaussianReal_logSobolev_of_smoothInput
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) :
    gaussianEntropyReal h ≤ (1 / 2 : ℝ) * gaussianFisherReal h := by
  let Pt : ℝ → ℝ → ℝ := fun t x => ornsteinUhlenbeck' 1 t (realToCoordOne h) (fun _ => x)
  let I : ℝ := gaussianFisherReal h
  let K : ℝ → ℝ := fun t =>
    gaussianEntropyReal (fun x => Pt t x) - (1 / 2 : ℝ) * Real.exp (-2 * t) * I
  have hK_deriv :
      ∀ t ∈ Set.Ioi 0,
        HasDerivWithinAt K
          (-gaussianFisherReal (fun x => Pt t x) + Real.exp (-2 * t) * I)
          (Set.Ioi 0) t := by
    intro t ht
    have hEnt :=
      gaussianEntropyReal_hasDerivAt_ornsteinUhlenbeck_of_smoothInput hh hc hlower ht
    have hlin : HasDerivAt (fun s : ℝ => (-2 : ℝ) * s) (-2) t := by
      simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
    have hcomp :
        HasDerivAt
          (fun s : ℝ => (1 / 2 : ℝ) * Real.exp (-2 * s) * I)
          (-Real.exp (-2 * t) * I) t := by
      have hscale := (hlin.exp.const_mul (1 / 2 : ℝ)).mul_const I
      have hcoeff (a : ℝ) : (1 / 2 : ℝ) * (a * -2) * I = -a * I := by ring
      rw [hcoeff] at hscale
      exact hscale
    have hder_raw :
        HasDerivWithinAt K
          ((-∫ x : ℝ,
              ((deriv (fun z : ℝ =>
                ornsteinUhlenbeck' 1 t (fun y : Fin 1 → ℝ => h (y 0))
                  (fun _ : Fin 1 => z)) x) ^ (2 : ℕ)) /
                ornsteinUhlenbeck' 1 t (fun y : Fin 1 → ℝ => h (y 0))
                  (fun _ : Fin 1 => x)
              ∂ProbabilityTheory.gaussianReal 0 1) -
            (-Real.exp (-2 * t) * I))
          (Set.Ioi 0) t := by
      change
        HasDerivWithinAt
          ((fun s : ℝ =>
            gaussianEntropyReal (fun x : ℝ =>
              ornsteinUhlenbeck' 1 s (fun y : Fin 1 → ℝ => h (y 0))
                (fun _ : Fin 1 => x))) -
            fun s : ℝ => (1 / 2 : ℝ) * Real.exp (-2 * s) * I)
          ((-∫ x : ℝ,
              ((deriv (fun z : ℝ =>
                ornsteinUhlenbeck' 1 t (fun y : Fin 1 → ℝ => h (y 0))
                  (fun _ : Fin 1 => z)) x) ^ (2 : ℕ)) /
                ornsteinUhlenbeck' 1 t (fun y : Fin 1 → ℝ => h (y 0))
                  (fun _ : Fin 1 => x)
              ∂ProbabilityTheory.gaussianReal 0 1) -
            (-Real.exp (-2 * t) * I))
          (Set.Ioi 0) t
      exact (hEnt.sub hcomp).hasDerivWithinAt
    have hraw_eq :
        ((-∫ x : ℝ,
            ((deriv (fun z : ℝ =>
              ornsteinUhlenbeck' 1 t (fun y : Fin 1 → ℝ => h (y 0))
                (fun _ : Fin 1 => z)) x) ^ (2 : ℕ)) /
              ornsteinUhlenbeck' 1 t (fun y : Fin 1 → ℝ => h (y 0))
                (fun _ : Fin 1 => x)
            ∂ProbabilityTheory.gaussianReal 0 1) -
          (-Real.exp (-2 * t) * I)) =
          -gaussianFisherReal (fun x => Pt t x) + Real.exp (-2 * t) * I := by
      simp [gaussianFisherReal, Pt, sub_eq_add_neg, mul_comm]
      rw [realToCoordOne_eq h]
    rw [← hraw_eq]
    exact hder_raw
  have hK_cont : ContinuousOn K (Set.Ioi 0) := by
    intro t ht
    exact (hK_deriv t ht).continuousWithinAt
  have hK_nonneg :
      ∀ t ∈ Set.Ioi 0,
        0 ≤ -gaussianFisherReal (fun x => Pt t x) + Real.exp (-2 * t) * I := by
    intro t ht
    have hdec := gaussianFisherReal_ornsteinUhlenbeck_le hh hc hlower ht
    linarith
  have hmono : MonotoneOn K (Set.Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (D := Set.Ioi (0 : ℝ)) (hD := convex_Ioi 0) (f := K)
      (f' := fun t => -gaussianFisherReal (fun x => Pt t x) + Real.exp (-2 * t) * I)
      hK_cont ?_ ?_
    · intro t ht
      simpa [interior_Ioi] using hK_deriv t (by simpa using ht)
    · intro t ht
      exact hK_nonneg t (by simpa using ht)
  have hK_tendsto_zero :
      Filter.Tendsto K Filter.atTop (nhds 0) := by
    have hEnt := gaussianEntropyReal_tendsto_zero_atTop_of_smoothInput hh hc hlower
    have hExp :
        Filter.Tendsto (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-2 * t) * I)
          Filter.atTop (nhds 0) := by
      have hcore :
          Filter.Tendsto (fun t : ℝ => Real.exp (-(2 * t))) Filter.atTop (nhds 0) := by
        have hlin :
            Filter.Tendsto (fun t : ℝ => 2 * t) Filter.atTop Filter.atTop := by
          exact (Filter.tendsto_const_mul_atTop_of_pos (show (0 : ℝ) < 2 by norm_num)).2 Filter.tendsto_id
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
      simpa [neg_mul, mul_assoc, mul_left_comm, mul_comm] using hcore.const_mul ((1 / 2 : ℝ) * I)
    simpa [K] using hEnt.sub hExp
  have hK_nonpos :
      ∀ t ∈ Set.Ioi 0, K t ≤ 0 := by
    intro t ht
    by_contra hpos
    have hε : 0 < K t / 2 := by linarith
    have hlim := (tendsto_order.1 hK_tendsto_zero).2
    rcases Filter.eventually_atTop.1 (hlim (K t / 2) hε) with ⟨T, hT⟩
    let s : ℝ := max t T
    have hsT : T ≤ s := by
      dsimp [s]
      exact le_max_right t T
    have hsge : t ≤ s := by
      dsimp [s]
      exact le_max_left t T
    have hsmall : K s < K t / 2 := hT s hsT
    have hsD : s ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_of_lt_of_le ht hsge)
    have hKs_nonneg : K t ≤ K s := hmono ht hsD hsge
    linarith
  have hK_zero_tendsto :
      Filter.Tendsto K (nhdsWithin 0 (Set.Ioi 0))
        (nhds (gaussianEntropyReal h - (1 / 2 : ℝ) * I)) := by
    have hEnt0 := gaussianEntropyReal_tendsto_at_zero_right_of_smoothInput hh hc hlower
    have hExp0 :
        Filter.Tendsto (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-2 * t) * I)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / 2 : ℝ) * I)) := by
      have hcore : Filter.Tendsto (fun t : ℝ => Real.exp (-2 * t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hlin : Filter.Tendsto (fun t : ℝ => (-2 : ℝ) * t)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hmul0 : Filter.Tendsto (fun t : ℝ => t * (2 : ℝ)) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
            simpa [mul_comm] using
              (Filter.Tendsto.const_mul (2 : ℝ)
                (Filter.tendsto_id : Filter.Tendsto (fun t : ℝ => t) (nhds (0 : ℝ)) (nhds (0 : ℝ))))
          have hneg0 : Filter.Tendsto (fun t : ℝ => -(t * (2 : ℝ))) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
            simpa using hmul0.neg
          simpa [neg_mul, mul_comm, mul_left_comm, mul_assoc] using
            hneg0.mono_left nhdsWithin_le_nhds
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlin
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcore.const_mul ((1 / 2 : ℝ) * I)
    simpa [K] using hEnt0.sub hExp0
  have hmem :
      gaussianEntropyReal h - (1 / 2 : ℝ) * I ∈ Set.Iic (0 : ℝ) := by
    refine isClosed_Iic.mem_of_tendsto hK_zero_tendsto ?_
    refine Filter.mem_of_superset self_mem_nhdsWithin ?_
    intro t ht
    exact hK_nonpos t ht
  simpa [I] using hmem

/-- The real-line log-Sobolev inequality `Ent(h) ≤ ∫ ½ h'²/h dγ₁` in the form of
`GaussianRealLogSobolevEntropyForm`, for a smooth input `h ≥ c > 0`. -/
theorem mooGaussianRealLogSobolevEntropyForm_of_smoothInput
    {h : ℝ → ℝ} (hh : MooGaussianRealSmoothInput h)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ y, c ≤ h y) :
    gaussianEntropyReal h ≤
      ∫ x, (1 / 2 : ℝ) * ((deriv h x) ^ (2 : ℕ) / h x) ∂ProbabilityTheory.gaussianReal 0 1 := by
  calc
    gaussianEntropyReal h ≤ (1 / 2 : ℝ) * gaussianFisherReal h :=
      gaussianReal_logSobolev_of_smoothInput hh hc hlower
    _ = ∫ x, (1 / 2 : ℝ) * ((deriv h x) ^ (2 : ℕ) / h x) ∂ProbabilityTheory.gaussianReal 0 1 := by
      rw [gaussianFisherReal, integral_const_mul]
