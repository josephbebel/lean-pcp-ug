import Gaussian.Borell.RtDeriv.IBPIdentity
import Gaussian.Borell.RtDeriv.DerivConst
import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Borell.RtPath.Norms
import Gaussian.Borell.RtPath.WindowControl
import Gaussian.Borell.RtPath.ConstantControl
import Gaussian.Borell.RtPath.Envelope
import Gaussian.Borell.RtPath.IntegrandBound
import Gaussian.Borell.RtPath.IntegralDeriv

/-!
# The derivative of `R_t`

For `R_t = E_ρ J(P_t f(X), P_t g(Y); ρ)`, where `P_t` is the Ornstein–Uhlenbeck semigroup, `J` is
`borellJ` and `(X, Y)` are `ρ`-correlated standard Gaussian vectors, this file proves Lemma 2.2 of
Mossel–Neeman, *Robust optimality of Gaussian noise stability* (`deriv_R_t_formula`):

  dR_t/dt = ρ/(2π√(1-ρ²)) · E_ρ[exp(-(v_t² + w_t² - 2ρ v_t w_t)/(2(1-ρ²))) |∇v_t - ∇w_t|²],

with `v_t = Φ⁻¹ ∘ P_t f` and `w_t = Φ⁻¹ ∘ P_t g`, and hence `dR_t/dt ≥ 0` for `0 < ρ < 1`
(`deriv_R_t_nonneg`), which is the monotonicity behind Borell's inequality. Both results assume
`t > 0`, that `f` and `g` are `C³` with values in `[ε, 1 - ε]` for some `ε > 0`, and that their
first three derivatives grow at most polynomially. The file also defines `gaussianProbability2`,
the probability of an event under the `ρ`-correlated Gaussian pair.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- The integrated derivative of `J(P_t f, P_t g)` (the computation in the proof of Lemma 2.2 of
Mossel–Neeman): for `0 < ρ < 1` and `t > 0`,
  `∫ ∂/∂t J(P_t f(x), P_t g(y)) dμ_ρ = (ρ/(2π√(1-ρ²))) E_ρ[exp(-Q(v_t, w_t)) |∇v_t - ∇w_t|²]`.

The identity holds after integration, not pointwise. The proof applies the chain rule pointwise,
with `∂J/∂u = Φ((w - ρv)/σ)` and `∂J/∂v = Φ((v - ρw)/σ)` (`borellJ_hasDerivAt_x`,
`borellJ_hasDerivAt_y`) and `∂_t P_t f` from `ornsteinUhlenbeck'_hasDerivAt_t`, and then
`borell_IBP_identity`, which integrates by parts against the Ornstein–Uhlenbeck generator and
combines the two terms into `|∇v_t - ∇w_t|²`. -/
lemma R_t_deriv_integration_by_parts {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1/2)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1/2)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' g · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    ∫ (xy : Fin n → ℝ × ℝ),
      deriv (fun s => borellJ (ornsteinUhlenbeck' n s f (x_coords xy))
                              (ornsteinUhlenbeck' n s g (y_coords xy)) ρ) t ∂μn =
    (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
    ∫ xy, Real.exp (-((v_t t f (x_coords xy))^2 + (v_t t g (y_coords xy))^2 -
             2*ρ*(v_t t f (x_coords xy))*(v_t t g (y_coords xy))) / (2*(1 - ρ^2))) *
          (∑ i, (gradient' (v_t t f) (x_coords xy) i -
                 gradient' (v_t t g) (y_coords xy) i)^2) ∂μn := by

  intro μn x_coords y_coords
  let σ := Real.sqrt (1 - ρ^2)

  have hρ_pos := hρ.1
  have hρ_lt_1 := hρ.2
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ_lt_1⟩
  have hσ_pos : 0 < σ := by
    apply Real.sqrt_pos_of_pos
    have : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ_abs
    linarith
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have h1_sub_ρ2_pos : 0 < 1 - ρ^2 := by nlinarith [hρ_abs, sq_nonneg ρ]
  have hσ_sq : σ^2 = 1 - ρ^2 := Real.sq_sqrt (le_of_lt h1_sub_ρ2_pos)

  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεf (hf_uniform_interior x).1,
     lt_of_le_of_lt (hf_uniform_interior x).2 (by linarith)⟩
  have hg_interior : ∀ x, 0 < g x ∧ g x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεg (hg_uniform_interior x).1,
     lt_of_le_of_lt (hg_uniform_interior x).2 (by linarith)⟩

  -- Step 1: the chain rule writes the derivative as `term1 + term2`

  let v := fun xy => v_t t f (x_coords xy)
  let w := fun xy => v_t t g (y_coords xy)
  let term1 := ∫ xy, stdNormalCDF ((w xy - ρ * v xy) / σ) *
                     deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t ∂μn
  let term2 := ∫ xy, stdNormalCDF ((v xy - ρ * w xy) / σ) *
                     deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t ∂μn

  have h_deriv_eq_sum : ∫ xy, deriv (fun s => borellJ (ornsteinUhlenbeck' n s f (x_coords xy))
                                              (ornsteinUhlenbeck' n s g (y_coords xy)) ρ) t ∂μn
                        = term1 + term2 := by
    -- Pointwise,
    -- `∂_t J(P_t f(x), P_t g(y)) = Φ((w - ρv)/σ) ∂_t P_t f(x) + Φ((v - ρw)/σ) ∂_t P_t g(y)`
    -- with `v = Φ⁻¹(P_t f(x))`, `w = Φ⁻¹(P_t g(y))`

    have hPf_bounds : ∀ xy, 0 < ornsteinUhlenbeck' n t f (x_coords xy) ∧
        ornsteinUhlenbeck' n t f (x_coords xy) < 1 := fun xy =>
      ⟨ornsteinUhlenbeck'_pos (fun y => hf_interior y |>.1) (fun y => (hf y).2) hf_smooth.continuous.measurable,
       ornsteinUhlenbeck'_lt_one (fun y => hf_interior y |>.2) (fun y => (hf y).1) hf_smooth.continuous.measurable⟩
    have hPg_bounds : ∀ xy, 0 < ornsteinUhlenbeck' n t g (y_coords xy) ∧
        ornsteinUhlenbeck' n t g (y_coords xy) < 1 := fun xy =>
      ⟨ornsteinUhlenbeck'_pos (fun y => hg_interior y |>.1) (fun y => (hg y).2) hg_smooth.continuous.measurable,
       ornsteinUhlenbeck'_lt_one (fun y => hg_interior y |>.2) (fun y => (hg y).1) hg_smooth.continuous.measurable⟩

    have h_pointwise : ∀ xy, deriv (fun s => borellJ (ornsteinUhlenbeck' n s f (x_coords xy))
                                                     (ornsteinUhlenbeck' n s g (y_coords xy)) ρ) t =
        stdNormalCDF ((w xy - ρ * v xy) / σ) * deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t +
        stdNormalCDF ((v xy - ρ * w xy) / σ) * deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t := by
      intro xy
      have hPf_s := hPf_bounds xy
      have hPg_s := hPg_bounds xy

      have hJ_x := borellJ_hasDerivAt_x (ornsteinUhlenbeck' n t f (x_coords xy))
          (ornsteinUhlenbeck' n t g (y_coords xy)) ρ hρ_abs hPf_s hPg_s
      have hJ_y := borellJ_hasDerivAt_y (ornsteinUhlenbeck' n t f (x_coords xy))
          (ornsteinUhlenbeck' n t g (y_coords xy)) ρ hρ_abs hPf_s hPg_s

      have hPf_deriv := ornsteinUhlenbeck'_hasDerivAt_t f t (x_coords xy) hf ht hf_smooth hf_grad_growth
      have hPg_deriv := ornsteinUhlenbeck'_hasDerivAt_t g t (y_coords xy) hg ht hg_smooth hg_grad_growth

      let u₀ := ornsteinUhlenbeck' n t f (x_coords xy)
      let v₀ := ornsteinUhlenbeck' n t g (y_coords xy)
      let dx := deriv (fun u => borellJ u v₀ ρ) u₀
      let dy := deriv (fun v' => borellJ u₀ v' ρ) v₀
      let du := deriv (fun s' => ornsteinUhlenbeck' n s' f (x_coords xy)) t
      let dv := deriv (fun s' => ornsteinUhlenbeck' n s' g (y_coords xy)) t

      have h_pair : HasDerivAt (fun s' => (ornsteinUhlenbeck' n s' f (x_coords xy),
                                           ornsteinUhlenbeck' n s' g (y_coords xy)))
                               (du, dv) t := by
        have h_du_eq : du = deriv (fun s' => ornsteinUhlenbeck' n s' f (x_coords xy)) t := rfl
        have h_dv_eq : dv = deriv (fun s' => ornsteinUhlenbeck' n s' g (y_coords xy)) t := rfl
        simp only [h_du_eq, h_dv_eq]
        convert HasDerivAt.prodMk hPf_deriv hPg_deriv using 2
        · exact hPf_deriv.deriv
        · exact hPg_deriv.deriv

      let L : ℝ × ℝ →L[ℝ] ℝ := dx • ContinuousLinearMap.fst ℝ ℝ ℝ +
                                dy • ContinuousLinearMap.snd ℝ ℝ ℝ

      have h_J_fderiv : HasFDerivAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) L (u₀, v₀) := by
        have hdx : dx = stdNormalCDF ((stdNormalQuantile v₀ - ρ * stdNormalQuantile u₀) /
                                       Real.sqrt (1 - ρ^2)) := by
          simpa [dx] using (borellJ_partial_x u₀ v₀ ρ hρ_abs hPf_s hPg_s)
        have hdy : dy = stdNormalCDF ((stdNormalQuantile u₀ - ρ * stdNormalQuantile v₀) /
                                       Real.sqrt (1 - ρ^2)) := by
          simpa [dy] using (borellJ_partial_y u₀ v₀ ρ hρ_abs hPf_s hPg_s)
        simpa [L, hdx, hdy] using (borellJ_hasFDerivAt u₀ v₀ ρ hρ_abs hPf_s hPg_s)

      have h_L_apply : L (du, dv) = dx * du + dy * dv := by
        simp only [L, add_apply, smul_apply,
                   ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]

      have h_full : HasDerivAt (fun s' => borellJ (ornsteinUhlenbeck' n s' f (x_coords xy))
                                                  (ornsteinUhlenbeck' n s' g (y_coords xy)) ρ)
                               (dx * du + dy * dv) t := by
        rw [← h_L_apply]
        exact h_J_fderiv.comp_hasDerivAt t h_pair

      simp only [u₀, v₀, dx, dy, du, dv] at h_full
      rw [h_full.deriv]

      have hv_eq : v xy = stdNormalQuantile (ornsteinUhlenbeck' n t f (x_coords xy)) := rfl
      have hw_eq : w xy = stdNormalQuantile (ornsteinUhlenbeck' n t g (y_coords xy)) := rfl
      simp only [σ]
      rw [borellJ_partial_x _ _ ρ hρ_abs hPf_s hPg_s, borellJ_partial_y _ _ ρ hρ_abs hPf_s hPg_s]
      simp only [hv_eq, hw_eq, mul_comm]

    conv_lhs => rw [MeasureTheory.integral_congr_ae (ae_of_all μn h_pointwise)]

    -- Split the integral; both terms are integrable since `0 ≤ Φ ≤ 1` and `∂_t P_t f`
    -- grows polynomially (`ornsteinUhlenbeck'_deriv_bound`)
    obtain ⟨Cf, mf, hCf_pos, hmf_nonneg, hf_grad_bound⟩ := hf_grad_growth
    obtain ⟨Cg, mg, hCg_pos, hmg_nonneg, hg_grad_bound⟩ := hg_grad_growth

    have h_int1 : Integrable (fun xy => stdNormalCDF ((w xy - ρ * v xy) / σ) *
        deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t) μn := by
      have hmf'_nonneg : 0 ≤ mf + 1 := by linarith
      have h_deriv_bound : ∀ xy, |deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t| ≤
          ornsteinUhlenbeck'_deriv_const n t Cf mf * (1 + ‖x_coords xy‖^(mf + 1)) := fun xy =>
        ornsteinUhlenbeck'_deriv_bound f t (x_coords xy) Cf mf hf ht hf_smooth
          hCf_pos hmf_nonneg hf_grad_bound
      let C' := ornsteinUhlenbeck'_deriv_const n t Cf mf
      have hC'_pos : 0 < C' := ornsteinUhlenbeck'_deriv_const_pos n t Cf mf hCf_pos
      have h_poly := integrable_polynomial_bivariateGaussian (n := n) ρ hρ C' (mf + 1) hmf'_nonneg
      apply MeasureTheory.Integrable.mono' h_poly
      · have hw_cont : Continuous w := (v_t_continuous g t hg hg_interior
          (hg_smooth.of_le (by norm_num)) hg_smooth.continuous.measurable).comp
          (continuous_pi (fun i => (continuous_apply i).snd))
        have hv_cont : Continuous v := (v_t_continuous f t hf hf_interior
          (hf_smooth.of_le (by norm_num)) hf_smooth.continuous.measurable).comp
          (continuous_pi (fun i => (continuous_apply i).fst))
        have harg_cont : Continuous (fun xy => (w xy - ρ * v xy) / σ) :=
          (hw_cont.sub (continuous_const.mul hv_cont)).div_const σ
        have hcdf_cont : Continuous (fun xy => stdNormalCDF ((w xy - ρ * v xy) / σ)) :=
          stdNormalCDF_continuous.comp harg_cont
        have hderiv_meas := aestronglymeasurable_ornsteinUhlenbeck'_deriv f t hf hf_smooth μn
        exact hcdf_cont.aestronglyMeasurable.mul hderiv_meas
      · filter_upwards with xy
        rw [Real.norm_eq_abs, abs_mul]
        have h_cdf_bound : |stdNormalCDF ((w xy - ρ * v xy) / σ)| ≤ 1 := by
          rw [abs_le]
          constructor
          · have h := stdNormalCDF_nonneg ((w xy - ρ * v xy) / σ)
            linarith
          · exact le_of_lt (stdNormalCDF_lt_one _)
        have h_step1 : |stdNormalCDF ((w xy - ρ * v xy) / σ)| *
            |deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t| ≤
            |deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t| := by
          calc |stdNormalCDF ((w xy - ρ * v xy) / σ)| *
              |deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t|
              ≤ 1 * |deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t| :=
                mul_le_mul_of_nonneg_right h_cdf_bound (abs_nonneg _)
            _ = |deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t| := one_mul _
        have h_step2 : |deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t| ≤
            C' * (1 + ‖x_coords xy‖^(mf + 1)) := h_deriv_bound xy
        have h_step3 : C' * (1 + ‖x_coords xy‖^(mf + 1)) ≤
            C' * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(mf + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC'_pos)
          have h_rpow_le := Real.rpow_le_rpow (norm_nonneg _) (x_coords_norm_le_sum xy) hmf'_nonneg
          linarith
        calc |stdNormalCDF ((w xy - ρ * v xy) / σ)| *
            |deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t|
            ≤ |deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t| := h_step1
          _ ≤ C' * (1 + ‖x_coords xy‖^(mf + 1)) := h_step2
          _ ≤ C' * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(mf + 1)) := h_step3

    have h_int2 : Integrable (fun xy => stdNormalCDF ((v xy - ρ * w xy) / σ) *
        deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t) μn := by
      have hmg'_nonneg : 0 ≤ mg + 1 := by linarith
      have h_deriv_bound : ∀ xy, |deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t| ≤
          ornsteinUhlenbeck'_deriv_const n t Cg mg * (1 + ‖y_coords xy‖^(mg + 1)) := fun xy =>
        ornsteinUhlenbeck'_deriv_bound g t (y_coords xy) Cg mg hg ht hg_smooth
          hCg_pos hmg_nonneg hg_grad_bound
      let C' := ornsteinUhlenbeck'_deriv_const n t Cg mg
      have hC'_pos : 0 < C' := ornsteinUhlenbeck'_deriv_const_pos n t Cg mg hCg_pos
      have h_poly := integrable_polynomial_bivariateGaussian (n := n) ρ hρ C' (mg + 1) hmg'_nonneg
      apply MeasureTheory.Integrable.mono' h_poly
      · have hv_cont : Continuous v := (v_t_continuous f t hf hf_interior
          (hf_smooth.of_le (by norm_num)) hf_smooth.continuous.measurable).comp
          (continuous_pi (fun i => (continuous_apply i).fst))
        have hw_cont : Continuous w := (v_t_continuous g t hg hg_interior
          (hg_smooth.of_le (by norm_num)) hg_smooth.continuous.measurable).comp
          (continuous_pi (fun i => (continuous_apply i).snd))
        have harg_cont : Continuous (fun xy => (v xy - ρ * w xy) / σ) :=
          (hv_cont.sub (continuous_const.mul hw_cont)).div_const σ
        have hcdf_cont : Continuous (fun xy => stdNormalCDF ((v xy - ρ * w xy) / σ)) :=
          stdNormalCDF_continuous.comp harg_cont
        have hderiv_meas := aestronglymeasurable_ornsteinUhlenbeck'_deriv_snd g t hg hg_smooth μn
        exact hcdf_cont.aestronglyMeasurable.mul hderiv_meas
      · filter_upwards with xy
        rw [Real.norm_eq_abs, abs_mul]
        have h_cdf_bound : |stdNormalCDF ((v xy - ρ * w xy) / σ)| ≤ 1 := by
          rw [abs_le]
          constructor
          · have h := stdNormalCDF_nonneg ((v xy - ρ * w xy) / σ)
            linarith
          · exact le_of_lt (stdNormalCDF_lt_one _)
        have h_step1 : |stdNormalCDF ((v xy - ρ * w xy) / σ)| *
            |deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t| ≤
            |deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t| := by
          calc |stdNormalCDF ((v xy - ρ * w xy) / σ)| *
              |deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t|
              ≤ 1 * |deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t| :=
                mul_le_mul_of_nonneg_right h_cdf_bound (abs_nonneg _)
            _ = |deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t| := one_mul _
        have h_step2 : |deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t| ≤
            C' * (1 + ‖y_coords xy‖^(mg + 1)) := h_deriv_bound xy
        have h_step3 : C' * (1 + ‖y_coords xy‖^(mg + 1)) ≤
            C' * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(mg + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hC'_pos)
          have h_rpow_le := Real.rpow_le_rpow (norm_nonneg _) (y_coords_norm_le_sum xy) hmg'_nonneg
          linarith
        calc |stdNormalCDF ((v xy - ρ * w xy) / σ)| *
            |deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t|
            ≤ |deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t| := h_step1
          _ ≤ C' * (1 + ‖y_coords xy‖^(mg + 1)) := h_step2
          _ ≤ C' * (1 + (∑ i : Fin n, (‖(xy i).1‖ + ‖(xy i).2‖))^(mg + 1)) := h_step3

    rw [MeasureTheory.integral_add h_int1 h_int2]

  -- Step 2: `borell_IBP_identity` rewrites `term1 + term2`

  have h_IBP := borell_IBP_identity f g t ρ hρ hf hg
    εf hεf hεf_half hf_uniform_interior
    εg hεg hεg_half hg_uniform_interior
    hf_smooth hg_smooth hf_grad_growth hg_grad_growth
    hf_hess_growth hg_hess_growth hf_third_growth hg_third_growth ht


  simp only [μn, x_coords, y_coords] at h_IBP ⊢

  rw [h_deriv_eq_sum]

  exact h_IBP

/-- Lemma 2.2 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*: for `0 < ρ < 1`
and `t > 0`,
$$\frac{dR_t}{dt} = \frac{\rho}{2\pi\sqrt{1-\rho^2}}
  \mathbb{E}_\rho\left[\exp\left(-\frac{v_t^2 + w_t^2 - 2\rho v_t w_t}{2(1-\rho^2)}\right)
  |\nabla v_t - \nabla w_t|^2\right],$$
where `v_t = Φ⁻¹ ∘ P_t f`, `w_t = Φ⁻¹ ∘ P_t g`, and `f`, `g` are measurable, `C³`, with values in
`[ε, 1 - ε]` and polynomially growing derivatives up to order three.

The proof exchanges derivative and integral (`R_t_deriv_eq_integral_deriv`) and then applies
`R_t_deriv_integration_by_parts`.
-/
theorem deriv_R_t_formula {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1/2)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1/2)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' g · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    deriv (fun s => R_t s f g ρ) t =
      (ρ / (2 * Real.pi * Real.sqrt (1 - ρ^2))) *
      ∫ xy, Real.exp (-((v_t t f (x_coords xy))^2 + (v_t t g (y_coords xy))^2 -
               2*ρ*(v_t t f (x_coords xy))*(v_t t g (y_coords xy))) / (2*(1 - ρ^2))) *
            (∑ i, (gradient' (v_t t f) (x_coords xy) i -
                   gradient' (v_t t g) (y_coords xy) i)^2) ∂μn := by

  intro μn x_coords y_coords

  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεf (hf_uniform_interior x).1, lt_of_le_of_lt (hf_uniform_interior x).2 (by linarith)⟩
  have hg_interior : ∀ x, 0 < g x ∧ g x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεg (hg_uniform_interior x).1, lt_of_le_of_lt (hg_uniform_interior x).2 (by linarith)⟩

  -- Exchange derivative and integral
  rw [R_t_deriv_eq_integral_deriv f g t ρ hρ hf hg hf_interior hg_interior
      hf_meas hg_meas hf_smooth hg_smooth hf_grad_growth hg_grad_growth ht]

  -- Chain rule and integration by parts
  exact R_t_deriv_integration_by_parts f g t ρ hρ hf hg
      εf hεf hεf_half hf_uniform_interior εg hεg hεg_half hg_uniform_interior
      hf_smooth hg_smooth hf_grad_growth hg_grad_growth
      hf_hess_growth hg_hess_growth hf_third_growth hg_third_growth ht

/-- `R_t` is nondecreasing in `t`: under the hypotheses of `deriv_R_t_formula`, `dR_t/dt ≥ 0`,
since the right-hand side of that formula is the expectation of a nonnegative function. -/
theorem deriv_R_t_nonneg {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (εf : ℝ) (hεf : 0 < εf) (hεf_half : εf ≤ 1/2)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg) (hεg_half : εg ≤ 1/2)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' g · i) · j) y k‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t) :
    0 ≤ deriv (fun s => R_t s f g ρ) t := by
  rw [deriv_R_t_formula f g t ρ hρ hf hg
      εf hεf hεf_half hf_uniform_interior εg hεg hεg_half hg_uniform_interior
      hf_meas hg_meas hf_smooth hg_smooth hf_grad_growth hg_grad_growth
      hf_hess_growth hg_hess_growth hf_third_growth hg_third_growth ht]
  apply mul_nonneg
  · apply div_nonneg hρ.1.le
    apply mul_nonneg
    · linarith [Real.pi_pos]
    · apply Real.sqrt_nonneg
  · apply MeasureTheory.integral_nonneg
    intro xy
    apply mul_nonneg
    · exact Real.exp_nonneg _
    · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)

/-- The probability `Pr_ρ(pred(X, Y))` for `ρ`-correlated standard Gaussian vectors `X`, `Y`
on `ℝⁿ` (the measure of the event under the `n`-fold product of `bivariateGaussian ρ`).

It is used to state the tail bound for Lipschitz functions, Lemma 6.3 of Mossel–Neeman,
*Robust optimality of Gaussian noise stability*: for `L`-Lipschitz `v`,
`P_ρ(v(X) - v(Y) ≥ L s √(2(1-ρ))) ≤ 1 - Φ(s)`. -/
noncomputable def gaussianProbability2 {n : ℕ} (ρ : ℝ)
    (pred : (Fin n → ℝ) → (Fin n → ℝ) → Prop) : ℝ :=
  let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  (μn {xy | pred (fun i => (xy i).1) (fun i => (xy i).2)}).toReal


end Gaussian
