import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.Borell.RtDeriv.ArithmeticBounds
import Gaussian.Borell.RtDeriv.MomentBounds
import Gaussian.Borell.RtDeriv.OUGradientBounds
import Gaussian.Borell.RtDeriv.IntegrandBounds

/-!
# Polynomial growth of fourth derivatives of the Ornstein–Uhlenbeck semigroup (coordinates)

For a `[0,1]`-valued `C⁵` function whose derivatives of orders one to four have polynomial growth,
the fourth derivatives of `ornsteinUhlenbeck' n t f` have polynomial growth at every positive time
(`fourthDeriv_ornsteinUhlenbeck'_polynomial_growth`).
-/

open Finset

namespace Gaussian

open OUParameterHelpers

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- **Fourth-derivative polynomial growth for the Ornstein–Uhlenbeck semigroup** (coordinate
model). Let `f` be `[0,1]`-valued and `C⁵`, with partial derivatives of orders 1, 2, 3 of
polynomial growth and fourth partial derivatives bounded by `C(1 + ‖y‖^m)`. Then for `t > 0` there
is `C' > 0` with `|∂ₗ∂ₖ∂ⱼ∂ᵢ P_t f(y)| ≤ C'(1 + ‖y‖^m)`, where `P_t f = ornsteinUhlenbeck' n t f`.

The proof uses the representation `∂ₗ∂ₖ∂ⱼ∂ᵢ P_t f(y) = ρ⁴ ∫ ∂ₗ∂ₖ∂ⱼ∂ᵢ f(ρy + σz) dγ(z)` with
`ρ = e^{-t} ≤ 1` and `σ = √(1 - e^{-2t})`, and Gaussian moment bounds. -/
lemma fourthDeriv_ornsteinUhlenbeck'_polynomial_growth {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 5 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (fun z => gradient' (fun w => gradient' f w i) z j) y k‖ ≤ C * (1 + ‖y‖^m))
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_fourth : ∀ i j k l y, ‖gradient' (fun s => gradient' (fun z => gradient' (fun w => gradient' f w i) z j) s k) y l‖ ≤ C * (1 + ‖y‖^m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i j k l y,
      ‖gradient' (fun s => gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) s k) y l‖ ≤
        C' * (1 + ‖y‖^m) := by
  -- As in `thirdDeriv_ornsteinUhlenbeck'_polynomial_growth`, with one more derivative and a
  -- factor `ρ⁴`.

  set ρ := Real.exp (-t) with hρ_def
  set σ := Real.sqrt (1 - Real.exp (-2 * t)) with hσ_def
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_le_one : ρ ≤ 1 := by
    have : -t < 0 := by linarith
    exact le_of_lt (Real.exp_lt_one_iff.mpr this)
  have hρ_abs : |ρ| ≤ 1 := by rwa [abs_of_pos hρ_pos]
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _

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

  -- `(a + b)^m ≤ c_m (a^m + b^m)` with `c_m = powerCoeff m`.
  let c_m := powerCoeff m
  have hc_m_pos : 0 < c_m := powerCoeff_pos m hm
  have hc_m_ge_one : 1 ≤ c_m := powerCoeff_ge_one m hm

  use C * c_m * (2 + K_m) + 1
  constructor
  · have h1 : 0 < C * c_m * (2 + K_m) := by positivity
    linarith

  intro i j k l y
  let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z m => ρ * y m + σ * z m
  have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _

  have h_norm_Y : ∀ z, ‖Y z‖ ≤ ‖y‖ + ‖z‖ := fun z => by
    calc ‖Y z‖ = ‖fun m => ρ * y m + σ * z m‖ := rfl
      _ ≤ ‖fun m => ρ * y m‖ + ‖fun m => σ * z m‖ := norm_add_le _ _
      _ = |ρ| * ‖y‖ + |σ| * ‖z‖ := by
          have h1 : ‖fun m => ρ * y m‖ = |ρ| * ‖y‖ := by
            change ‖ρ • y‖ = |ρ| * ‖y‖; rw [norm_smul, Real.norm_eq_abs]
          have h2 : ‖fun m => σ * z m‖ = |σ| * ‖z‖ := by
            change ‖σ • z‖ = |σ| * ‖z‖; rw [norm_smul, Real.norm_eq_abs]
          rw [h1, h2]
      _ ≤ 1 * ‖y‖ + 1 * ‖z‖ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hρ_abs (norm_nonneg _)
          · have hσ_abs : |σ| ≤ 1 := by rw [abs_of_nonneg hσ_nn]; exact Real.sqrt_le_one.mpr (by linarith [Real.exp_pos (-2*t)])
            exact mul_le_mul_of_nonneg_right hσ_abs (norm_nonneg _)
      _ = ‖y‖ + ‖z‖ := by ring

  have h_power_ineq : ∀ z : Fin n → ℝ, (‖y‖ + ‖z‖)^m ≤ c_m * (‖y‖^m + ‖z‖^m) := fun z =>
    rpow_add_le_powerCoeff_mul m hm ‖y‖ ‖z‖ hy_nn (norm_nonneg z)

  have : MeasureTheory.IsProbabilityMeasure γn := MeasureTheory.Measure.pi.instIsProbabilityMeasure _

  have hρ_fourth_le : |ρ^4| ≤ 1 := by
    have hρ_nn : 0 ≤ |ρ| := abs_nonneg _
    rw [abs_pow]
    calc |ρ|^4 ≤ 1^4 := pow_le_pow_left₀ hρ_nn hρ_abs 4
      _ = 1 := by ring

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
      have h_prod_nn : 0 ≤ C * c_m * K_m := by positivity
      calc C * c_m * K_m = C * c_m * K_m * 1 := by ring
        _ ≤ C * c_m * K_m * (1 + ‖y‖^m) := mul_le_mul_of_nonneg_left hpoly_ge_one h_prod_nn
    calc C * (1 + c_m * ‖y‖^m) + C * c_m * K_m
        ≤ C * c_m * (1 + ‖y‖^m) + C * c_m * K_m * (1 + ‖y‖^m) := by linarith
      _ = (C * c_m + C * c_m * K_m) * (1 + ‖y‖^m) := by ring
      _ = C * c_m * (1 + K_m) * (1 + ‖y‖^m) := by ring
      _ ≤ C * c_m * (2 + K_m) * (1 + ‖y‖^m) := by nlinarith [hC, hc_m_pos, hK_m_nn, hpoly_ge_one]
      _ ≤ (C * c_m * (2 + K_m) + 1) * (1 + ‖y‖^m) := by nlinarith [hC, hc_m_pos, hK_m_nn, hpoly_ge_one]

  -- `h = ∂ₖ∂ⱼ∂ᵢf`.
  let h : (Fin n → ℝ) → ℝ := fun y => gradient' (fun z => gradient' (fun w => gradient' f w i) z j) y k

  obtain ⟨C_third, m_third, hC_third_pos, hm_third_nn, h_third_bound⟩ := hf_third_growth
  have hh_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖h y‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C_third, m_third, hC_third_pos, hm_third_nn, fun y => h_third_bound i j k y⟩

  have hh_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ l y, ‖gradient' h y l‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C, m, hC, hm, fun l y => hf_fourth i j k l y⟩

  have hh_smooth : ContDiff ℝ 2 h := by
    have hf_c5 : ContDiff ℝ 5 f := hf_smooth
    have hf_c4 : ContDiff ℝ 4 f := hf_smooth.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5)
    have hf_fderiv_c4 : ContDiff ℝ 4 (fderiv ℝ f) := hf_c5.fderiv_right le_rfl
    have hgrad_c4 : ContDiff ℝ 4 (fun y => gradient' f y i) := by
      have h_eq : (fun y => gradient' f y i) = (fun y => fderiv ℝ f y (Pi.single i 1)) := by
        ext y; exact gradient_eq_fderiv i (hf_c5.differentiable (by decide) y)
      rw [h_eq]
      exact hf_fderiv_c4.clm_apply contDiff_const
    have hgrad_fderiv_c3 : ContDiff ℝ 3 (fderiv ℝ (fun y => gradient' f y i)) :=
      hgrad_c4.fderiv_right le_rfl
    have hhess_c3 : ContDiff ℝ 3 (fun y => gradient' (fun z => gradient' f z i) y j) := by
      have hgrad_diff : Differentiable ℝ (fun y => gradient' f y i) :=
        hgrad_c4.differentiable (by decide)
      have h_eq : (fun y => gradient' (fun z => gradient' f z i) y j) =
          (fun y => fderiv ℝ (fun z => gradient' f z i) y (Pi.single j 1)) := by
        ext y; exact gradient_eq_fderiv j (hgrad_diff y)
      rw [h_eq]
      exact hgrad_fderiv_c3.clm_apply contDiff_const
    exact contDiff_gradient_component k hhess_c3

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

  have h_grad_integrable : Integrable (fun z => gradient' h (Y z) l) γn := by
    refine MeasureTheory.Integrable.mono h_integrand_integrable ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have hY_cont : Continuous Y := by
        apply continuous_pi; intro m'
        exact continuous_const.add (continuous_const.mul (continuous_apply m'))
      have hgrad_cont : Continuous (fun y => gradient' h y l) := continuous_gradient' h hh_smooth l
      exact (hgrad_cont.comp hY_cont).measurable
    · refine ae_of_all _ (fun z => ?_)
      have h_nonneg : 0 ≤ C * (1 + ‖Y z‖^m) := by positivity
      simpa [Real.norm_of_nonneg h_nonneg] using (hf_fourth i j k l (Y z))

  have h_integral_calc : ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn =
      C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := by
    calc ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn
        = ∫ z, C * (1 + c_m * ‖y‖^m) + C * c_m * ‖z‖^m ∂γn := by congr 1; funext z; ring
      _ = ∫ z, C * (1 + c_m * ‖y‖^m) ∂γn + ∫ z, C * c_m * ‖z‖^m ∂γn := by
          rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _)]
          have h_eq : (fun z : Fin n → ℝ => C * c_m * ‖z‖^m) = (fun z => C * (c_m * ‖z‖^m)) := by
            funext z; ring
          rw [h_eq]
          exact MeasureTheory.Integrable.const_mul (MeasureTheory.Integrable.const_mul h_moment_integrable c_m) C
      _ = C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := by
          congr 1
          · rw [MeasureTheory.integral_const]; simp only [MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
          ·
            simpa [mul_assoc] using
              (MeasureTheory.integral_const_mul (μ := γn) (C * c_m) (fun z : Fin n → ℝ => ‖z‖ ^ m))

  -- the integral representation of the fourth derivative, and `|ρ⁴| ≤ 1`
  calc ‖gradient' (fun s => gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) s k) y l‖
      ≤ ∫ z, ‖gradient' h (Y z) l‖ ∂γn := by
        have h_bound : ‖∫ z, gradient' h (Y z) l ∂γn‖ ≤ ∫ z, ‖gradient' h (Y z) l‖ ∂γn :=
          MeasureTheory.norm_integral_le_integral_norm (fun z => gradient' h (Y z) l)
        -- `g₁ = ∂ᵢf`, `g₂ = ∂ⱼg₁`, `h = ∂ₖg₂`; the fourth derivative is `∂ₗh`.
        let g₁ : (Fin n → ℝ) → ℝ := fun y => gradient' f y i
        let g₂ : (Fin n → ℝ) → ℝ := fun y => gradient' g₁ y j

        obtain ⟨Cg, mg, hCg_pos, hmg_nn, hg₁_bound⟩ := hf_grad_growth
        obtain ⟨Ch, mh, hCh_pos, hmh_nn, hg₂_bound⟩ := hf_hess_growth

        have hf_c4 : ContDiff ℝ 4 f := hf_smooth.of_le (by norm_num : (4 : WithTop ℕ∞) ≤ 5)
        have hf_c3 : ContDiff ℝ 3 f := hf_smooth.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 5)
        have hg₁_smooth : ContDiff ℝ 4 g₁ := by
          have hf_fderiv_c4 : ContDiff ℝ 4 (fderiv ℝ f) := hf_smooth.fderiv_right le_rfl
          have h_eq : g₁ = (fun y => fderiv ℝ f y (Pi.single i 1)) := by
            ext y; exact gradient_eq_fderiv i (hf_smooth.differentiable (by decide) y)
          rw [h_eq]; exact hf_fderiv_c4.clm_apply contDiff_const
        have hg₁_c3 : ContDiff ℝ 3 g₁ := hg₁_smooth.of_le (by norm_num)
        have hg₁_c2 : ContDiff ℝ 2 g₁ := hg₁_smooth.of_le (by norm_num)
        have hg₂_smooth : ContDiff ℝ 2 g₂ := contDiff_gradient_component j hg₁_c3
        have hg₂_c2 : ContDiff ℝ 2 g₂ := hg₂_smooth

        have hg₁_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g₁ y‖ ≤ C * (1 + ‖y‖^m) :=
          ⟨Cg, mg, hCg_pos, hmg_nn, fun y => hg₁_bound i y⟩
        have hg₁_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ l y, ‖gradient' g₁ y l‖ ≤ C * (1 + ‖y‖^m) :=
          ⟨Ch, mh, hCh_pos, hmh_nn, fun l y => hg₂_bound i l y⟩
        have hg₂_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g₂ y‖ ≤ C * (1 + ‖y‖^m) :=
          ⟨Ch, mh, hCh_pos, hmh_nn, fun y => hg₂_bound i j y⟩
        have hg₂_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ l y, ‖gradient' g₂ y l‖ ≤ C * (1 + ‖y‖^m) :=
          ⟨C_third, m_third, hC_third_pos, hm_third_nn, fun l y => h_third_bound i j l y⟩

        -- Each derivative of `P_t` brings out a factor `ρ`: `∂(P_t g) = ρ P_t(∂g)`.

        have h_grad_Pth : gradient' (ornsteinUhlenbeck' n t h) y l = ρ * ∫ z, gradient' h (Y z) l ∂γn := by
          have h_formula := gradient_ornsteinUhlenbeck_poly h t y ht hh_smooth hh_growth hh_grad_growth l
          simp only [hρ_def] at h_formula ⊢
          convert h_formula using 2

        -- `∂ᵢ(P_t f) = ρ P_t g₁`
        have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
        have h_grad_Ptf_eq : ∀ y', gradient' (ornsteinUhlenbeck' n t f) y' i = ρ * ornsteinUhlenbeck' n t g₁ y' := by
          intro y'
          have h_formula := gradient_ornsteinUhlenbeck' f t y' hf_bounded ht hf_c2
            ⟨Cg, mg, hCg_pos, hmg_nn, hg₁_bound⟩ i
          simp only [hρ_def] at h_formula ⊢
          convert h_formula using 2
          unfold ornsteinUhlenbeck' gaussianNoiseOp
          have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; ring_nf
          apply MeasureTheory.integral_congr_ae; apply MeasureTheory.ae_of_all; intro z
          simp only [g₁, h_exp_sq]
        -- `∂ⱼ∂ᵢ(P_t f) = ρ² P_t g₂`
        have hPtg₁_diff : ∀ y', DifferentiableAt ℝ (ornsteinUhlenbeck' n t g₁) y' :=
          fun y' => ornsteinUhlenbeck'_differentiable g₁ t y' ht hg₁_c2 hg₁_growth hg₁_grad_growth
        have h_grad_Ptg₁ : ∀ y', gradient' (ornsteinUhlenbeck' n t g₁) y' j = ρ * ornsteinUhlenbeck' n t g₂ y' := by
          intro y'
          have h_formula := gradient_ornsteinUhlenbeck_poly g₁ t y' ht hg₁_c2 hg₁_growth hg₁_grad_growth j
          simp only [hρ_def] at h_formula ⊢
          convert h_formula using 2
          unfold ornsteinUhlenbeck' gaussianNoiseOp
          have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; ring_nf
          apply MeasureTheory.integral_congr_ae; apply MeasureTheory.ae_of_all; intro z
          simp only [g₂, h_exp_sq]
        have h_hess_Ptf_eq : ∀ y', gradient' (fun z => gradient' (ornsteinUhlenbeck' n t f) z i) y' j =
            ρ^2 * ornsteinUhlenbeck' n t g₂ y' := by
          intro y'
          calc gradient' (fun z => gradient' (ornsteinUhlenbeck' n t f) z i) y' j
              = (gradient' (fun z => ρ * ornsteinUhlenbeck' n t g₁ z) y') j := by
                  congr 2; ext z; exact h_grad_Ptf_eq z
            _ = (ρ • gradient' (ornsteinUhlenbeck' n t g₁) y') j := by
                  rw [gradient_const_smul' ρ (hPtg₁_diff y')]
            _ = ρ * gradient' (ornsteinUhlenbeck' n t g₁) y' j := by simp only [Pi.smul_apply, smul_eq_mul]
            _ = ρ * (ρ * ornsteinUhlenbeck' n t g₂ y') := by rw [h_grad_Ptg₁ y']
            _ = ρ^2 * ornsteinUhlenbeck' n t g₂ y' := by ring
        -- `∂ₖ∂ⱼ∂ᵢ(P_t f) = ρ³ P_t h`
        have hPtg₂_diff : ∀ s', DifferentiableAt ℝ (ornsteinUhlenbeck' n t g₂) s' :=
          fun s' => ornsteinUhlenbeck'_differentiable g₂ t s' ht hg₂_c2 hg₂_growth hg₂_grad_growth
        have h_grad_Ptg₂ : ∀ s', gradient' (ornsteinUhlenbeck' n t g₂) s' k = ρ * ornsteinUhlenbeck' n t h s' := by
          intro s'
          have h_formula := gradient_ornsteinUhlenbeck_poly g₂ t s' ht hg₂_c2 hg₂_growth hg₂_grad_growth k
          simp only [hρ_def] at h_formula ⊢
          convert h_formula using 2
          unfold ornsteinUhlenbeck' gaussianNoiseOp
          have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; ring_nf
          apply MeasureTheory.integral_congr_ae; apply MeasureTheory.ae_of_all; intro z'
          simp only [h_exp_sq]
          rfl
        have h_third_Ptf_eq : ∀ s', gradient' (fun s => gradient' (fun z => gradient' (ornsteinUhlenbeck' n t f) z i) s j) s' k =
            ρ^3 * ornsteinUhlenbeck' n t h s' := by
          intro s'
          calc gradient' (fun s => gradient' (fun z => gradient' (ornsteinUhlenbeck' n t f) z i) s j) s' k
              = (gradient' (fun s => ρ^2 * ornsteinUhlenbeck' n t g₂ s) s') k := by
                  congr 2; ext s; exact h_hess_Ptf_eq s
            _ = (ρ^2 • gradient' (ornsteinUhlenbeck' n t g₂) s') k := by
                  rw [gradient_const_smul' (ρ^2) (hPtg₂_diff s')]
            _ = ρ^2 * gradient' (ornsteinUhlenbeck' n t g₂) s' k := by simp only [Pi.smul_apply, smul_eq_mul]
            _ = ρ^2 * (ρ * ornsteinUhlenbeck' n t h s') := by rw [h_grad_Ptg₂ s']
            _ = ρ^3 * ornsteinUhlenbeck' n t h s' := by ring

        -- `∂ₗ∂ₖ∂ⱼ∂ᵢ(P_t f) = ρ⁴ ∫ ∂ₗh(Y z) dγ(z)`
        have hPth_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t h) y :=
          ornsteinUhlenbeck'_differentiable h t y ht hh_smooth hh_growth hh_grad_growth
        have h_fourth_eq : gradient' (fun s => gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) s k) y l =
            ρ^4 * ∫ z, gradient' h (Y z) l ∂γn := by
          calc gradient' (fun s => gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) s k) y l
              = (gradient' (fun s => ρ^3 * ornsteinUhlenbeck' n t h s) y) l := by
                  congr 2; ext s; exact h_third_Ptf_eq s
            _ = (ρ^3 • gradient' (ornsteinUhlenbeck' n t h) y) l := by
                  rw [gradient_const_smul' (ρ^3) hPth_diff]
            _ = ρ^3 * gradient' (ornsteinUhlenbeck' n t h) y l := by simp only [Pi.smul_apply, smul_eq_mul]
            _ = ρ^3 * (ρ * ∫ z, gradient' h (Y z) l ∂γn) := by rw [h_grad_Pth]
            _ = ρ^4 * ∫ z, gradient' h (Y z) l ∂γn := by ring

        calc ‖gradient' (fun s => gradient' (fun z => gradient' (fun w => gradient' (ornsteinUhlenbeck' n t f) w i) z j) s k) y l‖
            = ‖ρ^4 * ∫ z, gradient' h (Y z) l ∂γn‖ := by rw [h_fourth_eq]
          _ = |ρ^4| * ‖∫ z, gradient' h (Y z) l ∂γn‖ := by rw [norm_mul, Real.norm_eq_abs]
          _ ≤ 1 * ‖∫ z, gradient' h (Y z) l ∂γn‖ := by
              apply mul_le_mul_of_nonneg_right hρ_fourth_le (norm_nonneg _)
          _ = ‖∫ z, gradient' h (Y z) l ∂γn‖ := by ring
          _ ≤ ∫ z, ‖gradient' h (Y z) l‖ ∂γn := h_bound
    _ ≤ ∫ z, C * (1 + ‖Y z‖^m) ∂γn := by
        apply MeasureTheory.integral_mono_of_nonneg
        · exact ae_of_all _ (fun z => norm_nonneg _)
        · exact h_integrand_integrable
        · exact ae_of_all _ (fun z => hf_fourth i j k l (Y z))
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
