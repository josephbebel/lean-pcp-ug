import Gaussian.Borell.RtDeriv.ArithmeticBounds
import Gaussian.Borell.RtDeriv.MomentBounds
import Gaussian.Borell.RtDeriv.OUGradientBounds
import Gaussian.Borell.RtDeriv.IntegrandBounds
import Gaussian.OU.Parameters
import Gaussian.Borell.BivariateIBP.Measurability

/-!
# Polynomial growth of the Hessian of `P_t f`

If the Hessian of `f` has polynomial growth, so does the Hessian of the Ornstein–Uhlenbeck
semigroup `P_t f`, via `∂ⱼ∂ᵢ(P_t f)(y) = ρ² ∫ ∂ⱼ∂ᵢ f(ρy + σz) dγ(z)` with `ρ = e^{-t}`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory OUParameterHelpers

variable {n r : ℕ}

open Classical

/-- Polynomial growth of the Hessian of the Ornstein–Uhlenbeck semigroup: for `t > 0` and a
`[0,1]`-valued `C³` function `f` with polynomially growing gradient, if
`|∂ⱼ∂ᵢ f(y)| ≤ C (1 + ‖y‖^m)` for all `i, j, y`, then there is `C' > 0` with
`|∂ⱼ∂ᵢ(P_t f)(y)| ≤ C' (1 + ‖y‖^m)`, with the same exponent `m`.
This is the second-derivative analogue of `gradient_ornsteinUhlenbeck'_polynomial_growth`.

The proof writes `∂ⱼ∂ᵢ(P_t f)(y) = ρ² ∫ ∂ⱼ∂ᵢ f(ρy + σz) dγ(z)` with `ρ = e^{-t}`,
`σ = √(1 - e^{-2t})`, obtained from the gradient formulas `gradient_ornsteinUhlenbeck'` (for `f`)
and `gradient_ornsteinUhlenbeck_poly` (for `∂ᵢ f`), and bounds the integral using
`(a + b)^m ≤ c_m (a^m + b^m)` and a Gaussian moment of order `m`. -/
lemma hessian_ornsteinUhlenbeck'_polynomial_growth {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    -- the gradient bound gives polynomial growth of `∂ᵢ f`
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_hess : ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ C * (1 + ‖y‖^m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i j y,
      ‖gradient' (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) y j‖ ≤ C' * (1 + ‖y‖^m) := by

  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hf_grad_growth

  set ρ := Real.exp (-t) with hρ_def
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_le_one : ρ ≤ 1 := by
    have : -t < 0 := by linarith
    exact le_of_lt (Real.exp_lt_one_iff.mpr this)

  -- `∂ᵢ f` need not be `[0,1]`-valued, so the gradient formula for `P_t(∂ᵢ f)` is the
  -- polynomial-growth version `gradient_ornsteinUhlenbeck_poly`

  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  have hρ_abs : |ρ| ≤ 1 := by rwa [abs_of_pos hρ_pos]
  set σ := Real.sqrt (1 - Real.exp (-2 * t)) with hσ_def
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_le_one : σ ≤ 1 := by
    have h1 : 1 - Real.exp (-2 * t) ≤ 1 := by linarith [Real.exp_pos (-2 * t)]
    calc σ = Real.sqrt (1 - Real.exp (-2 * t)) := hσ_def
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one

  -- Gaussian moment bound
  have h_moment_integrable : Integrable (fun z : Fin n → ℝ => ‖z‖^m) γn := by
    have h := polynomial_times_gaussian_integrable (n := n) 1 m hm
    simp only [one_mul] at h
    refine MeasureTheory.Integrable.mono h ?_ ?_
    · apply (continuous_norm.rpow_const (fun _ => Or.inr hm)).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖z‖^m)]
      exact le_add_of_nonneg_left (by norm_num)

  have h_moment : ∃ K_m : ℝ, 0 ≤ K_m ∧ ∫ z, ‖z‖^m ∂γn ≤ K_m := by
    use ∫ z, ‖z‖^m ∂γn
    exact ⟨MeasureTheory.integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg z) m), le_refl _⟩
  obtain ⟨K_m, hK_m_nn, hK_m_bound⟩ := h_moment

  -- `(a + b)^m ≤ c_m (a^m + b^m)` with `c_m = powerCoeff m`
  let c_m := powerCoeff m
  have hc_m_pos : 0 < c_m := powerCoeff_pos m hm
  have hc_m_ge_one : 1 ≤ c_m := powerCoeff_ge_one m hm

  use C * c_m * (2 + K_m) + 1
  constructor
  · have h1 : 0 < C * c_m * (2 + K_m) := by positivity
    linarith

  intro i j y
  let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z k => ρ * y k + σ * z k
  have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _

  -- `‖ρy + σz‖ ≤ ‖y‖ + ‖z‖`
  have h_norm_Y : ∀ z, ‖Y z‖ ≤ ‖y‖ + ‖z‖ := fun z => by
    calc ‖Y z‖ = ‖fun k => ρ * y k + σ * z k‖ := rfl
      _ ≤ ‖fun k => ρ * y k‖ + ‖fun k => σ * z k‖ := norm_add_le _ _
      _ = |ρ| * ‖y‖ + |σ| * ‖z‖ := by
          have h1 : ‖fun k => ρ * y k‖ = |ρ| * ‖y‖ := by
            change ‖ρ • y‖ = |ρ| * ‖y‖; rw [norm_smul, Real.norm_eq_abs]
          have h2 : ‖fun k => σ * z k‖ = |σ| * ‖z‖ := by
            change ‖σ • z‖ = |σ| * ‖z‖; rw [norm_smul, Real.norm_eq_abs]
          rw [h1, h2]
      _ ≤ 1 * ‖y‖ + 1 * ‖z‖ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hρ_abs (norm_nonneg _)
          · have hσ_abs : |σ| ≤ 1 := by rwa [abs_of_nonneg hσ_nn]
            exact mul_le_mul_of_nonneg_right hσ_abs (norm_nonneg _)
      _ = ‖y‖ + ‖z‖ := by ring

  have h_power_ineq : ∀ z : Fin n → ℝ, (‖y‖ + ‖z‖)^m ≤ c_m * (‖y‖^m + ‖z‖^m) := fun z =>
    rpow_add_le_powerCoeff_mul m hm ‖y‖ ‖z‖ hy_nn (norm_nonneg z)


  have h_integrand_integrable : Integrable (fun z => C * (1 + ‖Y z‖^m)) γn := by
    apply MeasureTheory.Integrable.const_mul
    apply MeasureTheory.Integrable.add (MeasureTheory.integrable_const 1)
    exact polynomial_times_gaussian_integrable_norm_rpow n y m hm ρ σ hρ_le_one

  have h_integrand_bound : ∀ z, C * (1 + ‖Y z‖^m) ≤ C * (1 + c_m * (‖y‖^m + ‖z‖^m)) := fun z => by
    have h1 : ‖Y z‖^m ≤ (‖y‖ + ‖z‖)^m := Real.rpow_le_rpow (norm_nonneg _) (h_norm_Y z) hm
    have h2 : (‖y‖ + ‖z‖)^m ≤ c_m * (‖y‖^m + ‖z‖^m) := h_power_ineq z
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hC); linarith

  have h_second_integrable : Integrable (fun z => C * (1 + c_m * (‖y‖^m + ‖z‖^m))) γn := by
    apply MeasureTheory.Integrable.const_mul
    apply MeasureTheory.Integrable.add (MeasureTheory.integrable_const 1)
    apply MeasureTheory.Integrable.const_mul
    apply MeasureTheory.Integrable.add (MeasureTheory.integrable_const (‖y‖^m))
    exact h_moment_integrable

  have : MeasureTheory.IsProbabilityMeasure γn := MeasureTheory.Measure.pi.instIsProbabilityMeasure _


  -- `∫ C (1 + c_m (‖y‖^m + ‖z‖^m)) dγ = C (1 + c_m ‖y‖^m) + C c_m E‖Z‖^m`
  have h_integral_calc : ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn =
      C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := by
    have h_int1 : Integrable (fun _ : Fin n → ℝ => (1 : ℝ) + c_m * ‖y‖^m) γn :=
      MeasureTheory.integrable_const _
    have h_int2 : Integrable (fun z : Fin n → ℝ => c_m * ‖z‖^m) γn :=
      MeasureTheory.Integrable.const_mul h_moment_integrable c_m
    calc ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn
        = ∫ z, C * (1 + c_m * ‖y‖^m) + C * c_m * ‖z‖^m ∂γn := by congr 1; funext z; ring
      _ = ∫ z, C * (1 + c_m * ‖y‖^m) ∂γn + ∫ z, C * c_m * ‖z‖^m ∂γn := by
          rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _)]
          have h_eq : (fun z : Fin n → ℝ => C * c_m * ‖z‖^m) = (fun z => C * (c_m * ‖z‖^m)) := by
            funext z; ring
          rw [h_eq]; exact MeasureTheory.Integrable.const_mul h_int2 C
      _ = C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := by
          congr 1
          · rw [MeasureTheory.integral_const]; simp only [probReal_univ, smul_eq_mul, one_mul]
          · simpa [mul_assoc] using
              (MeasureTheory.integral_const_mul (μ := γn) (C * c_m) (fun z : Fin n → ℝ => ‖z‖ ^ m))

  have h_final_alg : C * (1 + c_m * ‖y‖^m) + C * c_m * K_m ≤ (C * c_m * (2 + K_m) + 1) * (1 + ‖y‖^m) := by
    have hpoly_nn : 0 ≤ ‖y‖^m := Real.rpow_nonneg (norm_nonneg _) _
    have hpoly_ge_one : 1 ≤ 1 + ‖y‖^m := by linarith
    have h1 : C * (1 + c_m * ‖y‖^m) ≤ C * c_m * (1 + ‖y‖^m) := by
      have h_inner : 1 + c_m * ‖y‖^m ≤ c_m * (1 + ‖y‖^m) := by
        calc 1 + c_m * ‖y‖^m = 1 * 1 + c_m * ‖y‖^m := by ring
          _ ≤ c_m * 1 + c_m * ‖y‖^m := by nlinarith [hc_m_ge_one]
          _ = c_m * (1 + ‖y‖^m) := by ring
      calc C * (1 + c_m * ‖y‖^m) ≤ C * (c_m * (1 + ‖y‖^m)) := by
            apply mul_le_mul_of_nonneg_left h_inner (le_of_lt hC)
        _ = C * c_m * (1 + ‖y‖^m) := by ring
    have h2 : C * c_m * K_m ≤ C * c_m * K_m * (1 + ‖y‖^m) := by
      calc C * c_m * K_m = C * c_m * K_m * 1 := by ring
        _ ≤ C * c_m * K_m * (1 + ‖y‖^m) := mul_le_mul_of_nonneg_left hpoly_ge_one (by positivity)
    calc C * (1 + c_m * ‖y‖^m) + C * c_m * K_m
        ≤ C * c_m * (1 + ‖y‖^m) + C * c_m * K_m * (1 + ‖y‖^m) := by linarith [h1, h2]
      _ = C * c_m * (1 + K_m) * (1 + ‖y‖^m) := by ring
      _ ≤ C * c_m * (2 + K_m) * (1 + ‖y‖^m) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith : 0 ≤ 1 + ‖y‖^m)
          nlinarith [hc_m_pos, hC, hK_m_nn]
      _ ≤ (C * c_m * (2 + K_m) + 1) * (1 + ‖y‖^m) := by
          have h_add : C * c_m * (2 + K_m) ≤ C * c_m * (2 + K_m) + 1 := by linarith
          apply mul_le_mul_of_nonneg_right h_add (by linarith : 0 ≤ 1 + ‖y‖^m)

  -- `∂ⱼ∂ᵢ(P_t f)(y) = ρ² ∫ ∂ⱼ∂ᵢ f(ρy + σz) dγ(z)`, then `ρ² ≤ 1` and the triangle inequality
  -- for integrals
  calc ‖gradient' (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) y j‖
      ≤ ∫ z, ‖gradient' (fun x => gradient' f x i) (Y z) j‖ ∂γn := by
        -- With `g = ∂ᵢ f`: `∂ᵢ(P_t f) = ρ P_t g` and `∂ⱼ(P_t g)(y) = ρ ∫ ∂ⱼ g(ρy + σz) dγ(z)`
        let g : (Fin n → ℝ) → ℝ := fun y => gradient' f y i
        have hg_smooth : ContDiff ℝ 2 g := contDiff_gradient_component i hf_smooth
        have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) :=
          ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, fun y => h_grad_bound i y⟩
        have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
            ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m) :=
          ⟨C, m, hC, hm, fun j y => hf_hess i j y⟩
        have hPtg_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) y :=
          ornsteinUhlenbeck'_differentiable g t y ht hg_smooth hg_growth hg_grad_growth
        have h_grad_Ptf_eq : ∀ y, gradient' (ornsteinUhlenbeck' n t f) y i =
            ρ * ornsteinUhlenbeck' n t g y := by
          intro y
          have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
          have h_grad_formula := gradient_ornsteinUhlenbeck' f t y hf_bounded ht hf_c2
            ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ i
          simp only [hρ_def] at h_grad_formula ⊢
          convert h_grad_formula using 2
          unfold ornsteinUhlenbeck' gaussianNoiseOp
          have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
            rw [sq, ← Real.exp_add]; ring_nf
          simp only [g, h_exp_sq]
        have h_fun_eq : (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) =
            fun y => ρ * ornsteinUhlenbeck' n t g y := by
          ext y; exact h_grad_Ptf_eq y
        have h_grad_prod : gradient' (fun y => ρ * ornsteinUhlenbeck' n t g y) y =
            ρ • gradient' (ornsteinUhlenbeck' n t g) y :=
          gradient_const_smul' ρ hPtg_diff
        have h_grad_Ptg : gradient' (ornsteinUhlenbeck' n t g) y j =
            ρ * ∫ z, gradient' g (Y z) j ∂γn :=
          gradient_ornsteinUhlenbeck_poly g t y ht hg_smooth hg_growth hg_grad_growth j
        have h_hess_eq : gradient' (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) y j =
            ρ^2 * ∫ z, gradient' g (Y z) j ∂γn := by
          calc gradient' (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) y j
              = (gradient' (fun y => ρ * ornsteinUhlenbeck' n t g y) y) j := by
                  rw [h_fun_eq]
            _ = (ρ • gradient' (ornsteinUhlenbeck' n t g) y) j := by
                  rw [h_grad_prod]
            _ = ρ * gradient' (ornsteinUhlenbeck' n t g) y j := by
                  simp [Pi.smul_apply, smul_eq_mul]
            _ = ρ * (ρ * ∫ z, gradient' g (Y z) j ∂γn) := by
                  rw [h_grad_Ptg]
            _ = ρ^2 * ∫ z, gradient' g (Y z) j ∂γn := by ring
        have hρsq_le : |ρ^2| ≤ 1 := by
          have hρ_abs' : |ρ| ≤ 1 := hρ_abs
          have hρ_abs_nn : 0 ≤ |ρ| := abs_nonneg _
          have h_mul : |ρ| * |ρ| ≤ 1 := by nlinarith
          simpa [pow_two, abs_mul] using h_mul
        have h_grad_integrable : Integrable (fun z => gradient' g (Y z) j) γn := by
          refine MeasureTheory.Integrable.mono h_integrand_integrable ?_ ?_
          · apply Measurable.aestronglyMeasurable
            have hY_cont : Continuous Y := by
              apply continuous_pi
              intro k
              have h_const : Continuous (fun _ : Fin n → ℝ => ρ * y k) := continuous_const
              have h_lin : Continuous (fun z : Fin n → ℝ => σ * z k) :=
                continuous_const.mul (continuous_apply k)
              exact h_const.add h_lin
            have hgrad_cont : Continuous (fun y => gradient' g y j) :=
              continuous_gradient' g hg_smooth j
            exact (hgrad_cont.comp hY_cont).measurable
          · refine ae_of_all _ (fun z => ?_)
            have h_nonneg : 0 ≤ C * (1 + ‖Y z‖^m) := by positivity
            simpa [Real.norm_of_nonneg h_nonneg] using (hf_hess i j (Y z))
        calc ‖gradient' (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) y j‖
            = ‖ρ^2 * ∫ z, gradient' g (Y z) j ∂γn‖ := by rw [h_hess_eq]
          _ = |ρ^2| * ‖∫ z, gradient' g (Y z) j ∂γn‖ := by
                rw [norm_mul, Real.norm_eq_abs]
          _ ≤ 1 * ‖∫ z, gradient' g (Y z) j ∂γn‖ := by
                apply mul_le_mul_of_nonneg_right hρsq_le (norm_nonneg _)
          _ = ‖∫ z, gradient' g (Y z) j ∂γn‖ := by ring
          _ ≤ ∫ z, ‖gradient' g (Y z) j‖ ∂γn := by
                exact norm_integral_le_integral_norm (f := fun z => gradient' g (Y z) j)
                  (μ := γn)
    _ ≤ ∫ z, C * (1 + ‖Y z‖^m) ∂γn := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact ae_of_all _ (fun z => norm_nonneg _)
        · exact h_integrand_integrable
        · exact ae_of_all _ (fun z => hf_hess i j (Y z))
    _ ≤ ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn := by
        apply MeasureTheory.integral_mono h_integrand_integrable h_second_integrable
        intro z; exact h_integrand_bound z
    _ = C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := h_integral_calc
    _ ≤ C * (1 + c_m * ‖y‖^m) + C * c_m * K_m := by
        have h_ineq : C * c_m * ∫ z, ‖z‖^m ∂γn ≤ C * c_m * K_m := by
          apply mul_le_mul_of_nonneg_left hK_m_bound; positivity
        linarith
    _ ≤ (C * c_m * (2 + K_m) + 1) * (1 + ‖y‖^m) := h_final_alg


end Gaussian
