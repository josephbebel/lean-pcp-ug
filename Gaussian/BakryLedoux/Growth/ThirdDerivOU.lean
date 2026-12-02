import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.Borell.RtDeriv.ArithmeticBounds
import Gaussian.Borell.RtDeriv.MomentBounds
import Gaussian.Borell.RtDeriv.OUGradientBounds
import Gaussian.Borell.RtDeriv.IntegrandBounds

/-!
# Third derivatives of the Ornstein–Uhlenbeck semigroup

Polynomial growth of the third partial derivatives of `ornsteinUhlenbeck' n t f` at positive
time, for a `[0,1]`-valued `C⁴` function `f` whose derivatives of orders one to three grow
polynomially.
-/

open Finset

namespace Gaussian

open OUParameterHelpers

open BigOperators Real _root_.MeasureTheory

/-- Third derivatives of the Ornstein–Uhlenbeck semigroup on `Fin n → ℝ`: let `t > 0` and let `f`
be `[0,1]`-valued and `C⁴`, with polynomially growing first and second partial derivatives and
`‖∂ₖ∂ⱼ∂ᵢ f(y)‖ ≤ C (1 + ‖y‖^m)`. Then there is `C' > 0` with
`‖∂ₖ∂ⱼ∂ᵢ(P_t f)(y)‖ ≤ C' (1 + ‖y‖^m)` for all `i, j, k, y` (same exponent `m`).

The proof uses `∂ₖ∂ⱼ∂ᵢ(P_t f)(y) = ρ³ ∫ ∂ₖ∂ⱼ∂ᵢ f(ρy + σz) dγ(z)` with `ρ = e^{-t} ≤ 1`, and
Gaussian moment bounds. -/
lemma thirdDeriv_ornsteinUhlenbeck'_polynomial_growth {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 4 f)
    -- The first- and second-derivative bounds give differentiability of the intermediate terms.
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_third : ∀ i j k y, ‖gradient' (fun z => gradient' (fun w => gradient' f w i) z j) y k‖ ≤ C * (1 + ‖y‖^m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i j k y,
      ‖gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) y k‖ ≤
        C' * (1 + ‖y‖^m) := by

  set ρ := Real.exp (-t) with hρ_def
  set σ := Real.sqrt (1 - Real.exp (-2 * t)) with hσ_def
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_le_one : ρ ≤ 1 := by
    have : -t < 0 := by linarith
    exact le_of_lt (Real.exp_lt_one_iff.mpr this)
  have hρ_abs : |ρ| ≤ 1 := by rwa [abs_of_pos hρ_pos]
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

  -- `(a + b)^m ≤ c_m (a^m + b^m)` with `c_m = powerCoeff m`, for `m ≤ 1` and `m > 1` alike.
  let c_m := powerCoeff m
  have hc_m_pos : 0 < c_m := powerCoeff_pos m hm
  have hc_m_ge_one : 1 ≤ c_m := powerCoeff_ge_one m hm

  -- The witness constant
  use C * c_m * (2 + K_m) + 1
  constructor
  · have h1 : 0 < C * c_m * (2 + K_m) := by positivity
    linarith

  intro i j k y
  let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z l => ρ * y l + σ * z l
  have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _

  -- Norm bound: ‖Y z‖ ≤ ‖y‖ + ‖z‖
  have h_norm_Y : ∀ z, ‖Y z‖ ≤ ‖y‖ + ‖z‖ := fun z => by
    calc ‖Y z‖ = ‖fun l => ρ * y l + σ * z l‖ := rfl
      _ ≤ ‖fun l => ρ * y l‖ + ‖fun l => σ * z l‖ := norm_add_le _ _
      _ = |ρ| * ‖y‖ + |σ| * ‖z‖ := by
          have h1 : ‖fun l => ρ * y l‖ = |ρ| * ‖y‖ := by
            change ‖ρ • y‖ = |ρ| * ‖y‖; rw [norm_smul, Real.norm_eq_abs]
          have h2 : ‖fun l => σ * z l‖ = |σ| * ‖z‖ := by
            change ‖σ • z‖ = |σ| * ‖z‖; rw [norm_smul, Real.norm_eq_abs]
          rw [h1, h2]
      _ ≤ 1 * ‖y‖ + 1 * ‖z‖ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hρ_abs (norm_nonneg _)
          · have hσ_abs : |σ| ≤ 1 := by rwa [abs_of_nonneg hσ_nn]
            exact mul_le_mul_of_nonneg_right hσ_abs (norm_nonneg _)
      _ = ‖y‖ + ‖z‖ := by ring

  -- (a + b)^m ≤ c_m (a^m + b^m) (`rpow_add_le_powerCoeff_mul`)
  have h_power_ineq : ∀ z : Fin n → ℝ, (‖y‖ + ‖z‖)^m ≤ c_m * (‖y‖^m + ‖z‖^m) := fun z =>
    rpow_add_le_powerCoeff_mul m hm ‖y‖ ‖z‖ hy_nn (norm_nonneg z)

  -- The third derivative of `P_t f` at `y` is `ρ³` times the integral of the third derivative of
  -- `f` at `ρy + σz`, and `ρ³ ≤ 1`, so
  -- ‖∂³(P_t f)‖ ≤ ∫ ‖∂³f(Y z)‖ dγ ≤ ∫ C (1 + ‖Y z‖^m) dγ ≤ C c_m (2 + K_m) (1 + ‖y‖^m).

  have : MeasureTheory.IsProbabilityMeasure γn := MeasureTheory.Measure.pi.instIsProbabilityMeasure _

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
      have h_prod_nn : 0 ≤ C * c_m * K_m := by
        apply mul_nonneg
        apply mul_nonneg (le_of_lt hC) (le_of_lt hc_m_pos)
        exact hK_m_nn
      calc C * c_m * K_m = C * c_m * K_m * 1 := by ring
        _ ≤ C * c_m * K_m * (1 + ‖y‖^m) := mul_le_mul_of_nonneg_left hpoly_ge_one h_prod_nn
    calc C * (1 + c_m * ‖y‖^m) + C * c_m * K_m
        ≤ C * c_m * (1 + ‖y‖^m) + C * c_m * K_m * (1 + ‖y‖^m) := by linarith
      _ = (C * c_m + C * c_m * K_m) * (1 + ‖y‖^m) := by ring
      _ = C * c_m * (1 + K_m) * (1 + ‖y‖^m) := by ring
      _ ≤ C * c_m * (2 + K_m) * (1 + ‖y‖^m) := by nlinarith [hC, hc_m_pos, hK_m_nn, hpoly_ge_one]
      _ ≤ (C * c_m * (2 + K_m) + 1) * (1 + ‖y‖^m) := by nlinarith [hC, hc_m_pos, hK_m_nn, hpoly_ge_one]

  -- Derive the third-derivative integral representation and apply the growth bound.
  calc ‖gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) y k‖
      ≤ C * c_m * (2 + K_m) * (1 + ‖y‖^m) := by
        -- Apply the gradient formula three times:
        -- Let g₁ := ∇f · i, then ∇(P_t f)_i = ρ * P_t g₁
        -- Let g₂ := ∇g₁ · j = Hess(f)_{ij}, then ∇(∇(P_t f)_i)_j = ρ² * P_t g₂
        -- Finally, ∇(∇(∇(P_t f)_i)_j)_k = ρ³ * ∫ ∇g₂(Y z)_k dγ

        -- Define h = Hess(f)_{ij} (the (i,j) Hessian entry)
        let h : (Fin n → ℝ) → ℝ := fun y => gradient' (fun x => gradient' f x i) y j

        -- h is C² since f is C⁴.
        have hh_smooth : ContDiff ℝ 2 h := by
          -- gradient' f · i is C³ (since f is C⁴), so gradient' (gradient' f · i) is C²
          have hgrad_c3 : ContDiff ℝ 3 (fun y => gradient' f y i) := by
            have hf_diff : Differentiable ℝ f := hf_smooth.differentiable (by decide)
            have h_eq : (fun y => gradient' f y i) = (fun y => fderiv ℝ f y (Pi.single i 1)) := by
              ext y; exact gradient_eq_fderiv i (hf_diff y)
            rw [h_eq]
            have hf_fderiv : ContDiff ℝ 3 (fderiv ℝ f) := hf_smooth.fderiv_right le_rfl
            exact hf_fderiv.clm_apply contDiff_const
          exact contDiff_gradient_component j hgrad_c3

        -- Get gradient' growth bounds for the first derivative
        obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hf_grad_growth

        -- h has polynomial growth (from hf_hess_growth)
        obtain ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, h_hess_bound⟩ := hf_hess_growth
        have hh_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖h y‖ ≤ C * (1 + ‖y‖^m) :=
          ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, fun y => h_hess_bound i j y⟩

        -- ∇h = Third derivative, which has polynomial growth (from hf_third)
        have hh_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ k y, ‖gradient' h y k‖ ≤ C * (1 + ‖y‖^m) :=
          ⟨C, m, hC, hm, fun k y => hf_third i j k y⟩

        -- Integrability of the bound function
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

        -- The gradient' of h is integrable against γn
        have h_grad_integrable : Integrable (fun z => gradient' h (Y z) k) γn := by
          refine MeasureTheory.Integrable.mono h_integrand_integrable ?_ ?_
          · apply Measurable.aestronglyMeasurable
            have hY_cont : Continuous Y := by
              apply continuous_pi; intro l
              exact continuous_const.add (continuous_const.mul (continuous_apply l))
            have hgrad_cont : Continuous (fun y => gradient' h y k) := continuous_gradient' h hh_smooth k
            exact (hgrad_cont.comp hY_cont).measurable
          · refine ae_of_all _ (fun z => ?_)
            have h_nonneg : 0 ≤ C * (1 + ‖Y z‖^m) := by positivity
            simpa [Real.norm_of_nonneg h_nonneg] using (hf_third i j k (Y z))

        -- Gradient formula for the Ornstein–Uhlenbeck semigroup applied to h.
        have h_grad_Pth : gradient' (ornsteinUhlenbeck' n t h) y k = ρ * ∫ z, gradient' h (Y z) k ∂γn := by
          have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
            rw [sq, ← Real.exp_add]; ring_nf
          have h_formula := gradient_ornsteinUhlenbeck_poly h t y ht hh_smooth hh_growth hh_grad_growth k
          simp only [hρ_def] at h_formula ⊢
          convert h_formula using 2

        -- The third derivative of P_t f carries the factor ρ³:
        -- Hess(P_t f)_{ij}(y) = ρ² * P_t h(y) = ρ² * ∫ h(Y z) dγ
        -- ∇(Hess(P_t f)_{ij})_k = ρ² * ∇(P_t h)_k = ρ² * ρ * ∫ ∇h(Y z)_k dγ = ρ³ * ∫ ∇h(Y z)_k dγ
        have h_hess_Ptf_eq : ∀ y, gradient' (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) y j =
            ρ^2 * ornsteinUhlenbeck' n t h y := by
          intro y'
          let Y' : (Fin n → ℝ) → (Fin n → ℝ) := fun z l => ρ * y' l + σ * z l
          let g : (Fin n → ℝ) → ℝ := fun y => gradient' f y i
          have hf_c3 : ContDiff ℝ 3 f := hf_smooth.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)
          have hg_smooth : ContDiff ℝ 2 g := contDiff_gradient_component i hf_c3
          have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) :=
            ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, fun y => h_grad_bound i y⟩
          have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m) :=
            ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, fun j y => h_hess_bound i j y⟩
          -- ∂ᵢ(P_t f) = ρ P_t(∂ᵢ f) (`gradient_ornsteinUhlenbeck'`)
          have h_grad_Ptf_eq : ∀ y, gradient' (ornsteinUhlenbeck' n t f) y i = ρ * ornsteinUhlenbeck' n t g y := by
            intro y
            have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
            have h_grad_formula := gradient_ornsteinUhlenbeck' f t y hf_bounded ht hf_c2
              ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ i
            simp only [hρ_def] at h_grad_formula ⊢
            convert h_grad_formula using 2
            unfold ornsteinUhlenbeck' gaussianNoiseOp
            have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; ring_nf
            apply MeasureTheory.integral_congr_ae
            apply MeasureTheory.ae_of_all
            intro z
            simp only [g]
            congr 2
            funext l
            simp only [h_exp_sq]
          have hPtg_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) y' :=
            ornsteinUhlenbeck'_differentiable g t y' ht hg_smooth hg_growth hg_grad_growth
          have h_grad_prod : gradient' (fun y => ρ * ornsteinUhlenbeck' n t g y) y' = ρ • gradient' (ornsteinUhlenbeck' n t g) y' :=
            gradient_const_smul' ρ hPtg_diff
          have h_grad_Ptg : gradient' (ornsteinUhlenbeck' n t g) y' j = ρ * ∫ z, gradient' g (Y' z) j ∂γn := by
            have h_formula := gradient_ornsteinUhlenbeck_poly g t y' ht hg_smooth hg_growth hg_grad_growth j
            simp only [hρ_def] at h_formula ⊢
            convert h_formula using 2
          calc gradient' (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) y' j
              = (gradient' (fun y => ρ * ornsteinUhlenbeck' n t g y) y') j := by
                  have h_fn : (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) = (fun y => ρ * ornsteinUhlenbeck' n t g y) := by
                    ext y; exact h_grad_Ptf_eq y
                  rw [h_fn]
            _ = (ρ • gradient' (ornsteinUhlenbeck' n t g) y') j := by rw [h_grad_prod]
            _ = ρ * gradient' (ornsteinUhlenbeck' n t g) y' j := by simp only [Pi.smul_apply, smul_eq_mul]
            _ = ρ * (ρ * ∫ z, gradient' g (Y' z) j ∂γn) := by rw [h_grad_Ptg]
            _ = ρ^2 * ∫ z, gradient' g (Y' z) j ∂γn := by ring
            _ = ρ^2 * ∫ z, h (Y' z) ∂γn := rfl
            _ = ρ^2 * ornsteinUhlenbeck' n t h y' := by
                unfold ornsteinUhlenbeck' gaussianNoiseOp
                have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; ring_nf
                simp only [hρ_def, h_exp_sq]
                congr 1

        -- Differentiate `h_hess_Ptf_eq` in direction `k`.
        have hPth_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t h) y :=
          ornsteinUhlenbeck'_differentiable h t y ht hh_smooth hh_growth hh_grad_growth
        have h_fn_eq : (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) =
            fun y => ρ^2 * ornsteinUhlenbeck' n t h y := by ext y; exact h_hess_Ptf_eq y
        have h_third_eq : gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) y k =
            ρ^3 * ∫ z, gradient' h (Y z) k ∂γn := by
          calc gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) y k
              = (gradient' (fun y => ρ^2 * ornsteinUhlenbeck' n t h y) y) k := by rw [h_fn_eq]
            _ = (ρ^2 • gradient' (ornsteinUhlenbeck' n t h) y) k := by
                  rw [gradient_const_smul' (ρ^2) hPth_diff]
            _ = ρ^2 * gradient' (ornsteinUhlenbeck' n t h) y k := by simp only [Pi.smul_apply, smul_eq_mul]
            _ = ρ^2 * (ρ * ∫ z, gradient' h (Y z) k ∂γn) := by rw [h_grad_Pth]
            _ = ρ^3 * ∫ z, gradient' h (Y z) k ∂γn := by ring

        -- Since |ρ^3| ≤ 1, the bound follows from the integral
        have hρcub_le : |ρ^3| ≤ 1 := by
          have hρ_nn : 0 ≤ |ρ| := abs_nonneg _
          rw [abs_pow]
          calc |ρ|^3 = |ρ|^3 * 1 := by ring
            _ ≤ 1^3 * 1 := by
                apply mul_le_mul _ (le_refl 1) (by norm_num) (by norm_num)
                exact pow_le_pow_left₀ hρ_nn hρ_abs 3
            _ = 1 := by ring

        -- Compute the integral bound
        have h_integral_calc : ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn =
            C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := by
          calc ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn
              = ∫ z, C * (1 + c_m * ‖y‖^m) + C * c_m * ‖z‖^m ∂γn := by congr 1; funext z; ring
            _ = ∫ z, C * (1 + c_m * ‖y‖^m) ∂γn + ∫ z, C * c_m * ‖z‖^m ∂γn := by
                rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _)]
                have h_eq : (fun z : Fin n → ℝ => C * c_m * ‖z‖^m) = (fun z => C * (c_m * ‖z‖^m)) := by
                  funext z; ring
                rw [h_eq]; exact MeasureTheory.Integrable.const_mul (MeasureTheory.Integrable.const_mul h_moment_integrable c_m) C
            _ = C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := by
                congr 1
                · rw [MeasureTheory.integral_const]; simp only [MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
                ·
                  simpa [mul_assoc] using
                    (MeasureTheory.integral_const_mul (μ := γn) (C * c_m) (fun z : Fin n → ℝ => ‖z‖ ^ m))

        calc ‖gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) y k‖
            = ‖ρ^3 * ∫ z, gradient' h (Y z) k ∂γn‖ := by rw [h_third_eq]
          _ = |ρ^3| * ‖∫ z, gradient' h (Y z) k ∂γn‖ := by rw [norm_mul, Real.norm_eq_abs]
          _ ≤ 1 * ‖∫ z, gradient' h (Y z) k ∂γn‖ := by apply mul_le_mul_of_nonneg_right hρcub_le (norm_nonneg _)
          _ = ‖∫ z, gradient' h (Y z) k ∂γn‖ := by ring
          _ ≤ ∫ z, ‖gradient' h (Y z) k‖ ∂γn := norm_integral_le_integral_norm (f := fun z => gradient' h (Y z) k) (μ := γn)
          _ ≤ ∫ z, C * (1 + ‖Y z‖^m) ∂γn := by
              apply MeasureTheory.integral_mono_of_nonneg
              · exact ae_of_all _ (fun z => norm_nonneg _)
              · exact h_integrand_integrable
              · exact ae_of_all _ (fun z => hf_third i j k (Y z))
          _ ≤ ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn := by
              apply MeasureTheory.integral_mono h_integrand_integrable h_second_integrable
              intro z; exact h_integrand_bound z
          _ = C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := h_integral_calc
          _ ≤ C * (1 + c_m * ‖y‖^m) + C * c_m * K_m := by
              have h_ineq : C * c_m * ∫ z, ‖z‖^m ∂γn ≤ C * c_m * K_m := by
                apply mul_le_mul_of_nonneg_left hK_m_bound; positivity
              linarith
          _ ≤ C * c_m * (2 + K_m) * (1 + ‖y‖^m) := by
              have hpoly_nn : 0 ≤ ‖y‖^m := Real.rpow_nonneg (norm_nonneg _) _
              have hpoly_ge_one : 1 ≤ 1 + ‖y‖^m := by linarith
              have h1 : C * (1 + c_m * ‖y‖^m) ≤ C * c_m * (1 + ‖y‖^m) := by
                have h_inner : 1 + c_m * ‖y‖^m ≤ c_m * (1 + ‖y‖^m) := by
                  calc 1 + c_m * ‖y‖^m = 1 * 1 + c_m * ‖y‖^m := by ring
                    _ ≤ c_m * 1 + c_m * ‖y‖^m := by nlinarith [hc_m_ge_one]
                    _ = c_m * (1 + ‖y‖^m) := by ring
                calc C * (1 + c_m * ‖y‖^m) ≤ C * (c_m * (1 + ‖y‖^m)) :=
                      mul_le_mul_of_nonneg_left h_inner (le_of_lt hC)
                  _ = C * c_m * (1 + ‖y‖^m) := by ring
              have h2 : C * c_m * K_m ≤ C * c_m * K_m * (1 + ‖y‖^m) := by
                have h_prod_nn : 0 ≤ C * c_m * K_m := by positivity
                calc C * c_m * K_m = C * c_m * K_m * 1 := by ring
                  _ ≤ C * c_m * K_m * (1 + ‖y‖^m) := mul_le_mul_of_nonneg_left hpoly_ge_one h_prod_nn
              calc C * (1 + c_m * ‖y‖^m) + C * c_m * K_m
                  ≤ C * c_m * (1 + ‖y‖^m) + C * c_m * K_m * (1 + ‖y‖^m) := by linarith
                _ = C * c_m * (1 + K_m) * (1 + ‖y‖^m) := by ring
                _ ≤ C * c_m * (2 + K_m) * (1 + ‖y‖^m) := by nlinarith [hC, hc_m_pos, hK_m_nn, hpoly_ge_one]
    _ ≤ (C * c_m * (2 + K_m) + 1) * (1 + ‖y‖^m) := by
        have hpoly_nn : 0 ≤ ‖y‖^m := Real.rpow_nonneg (norm_nonneg _) _
        have h_expand : (C * c_m * (2 + K_m) + 1) * (1 + ‖y‖^m) =
            C * c_m * (2 + K_m) * (1 + ‖y‖^m) + (1 + ‖y‖^m) := by ring
        linarith

end Gaussian
