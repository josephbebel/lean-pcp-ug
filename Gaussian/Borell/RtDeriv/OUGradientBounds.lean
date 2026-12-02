import Gaussian.Borell.RtDeriv.MomentBounds

/-!
# Gradient bounds for `P_t f` and `v_t`

Polynomial growth of the gradient of the Ornstein–Uhlenbeck semigroup `P_t f`
(`gradient_ornsteinUhlenbeck'_polynomial_growth`, with an explicit constant in the `_explicit`
version), a uniform bound on `1/φ(v_t)` when `ε ≤ f ≤ 1 - ε`
(`ornsteinUhlenbeck'_invPDF_bound`), and the resulting polynomial gradient bound for
`v_t = Φ⁻¹ ∘ P_t f` (`gradient_v_t_polynomial_bound`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory OUParameterHelpers

variable {n r : ℕ}

open Classical

/-- Polynomial growth of the gradient of the Ornstein–Uhlenbeck semigroup: for `t > 0` and a
`[0,1]`-valued `C²` function `f` with `|∂ᵢf(y)| ≤ C (1 + ‖y‖^m)`, there is `C' > 1` with
`|∂ᵢ(P_t f)(y)| ≤ C' (1 + ‖y‖^m)` for all `i`, `y`, with the same exponent `m`. -/
lemma gradient_ornsteinUhlenbeck'_polynomial_growth {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 2 f)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_grad : ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    ∃ C' : ℝ, 1 < C' ∧ ∀ i y, ‖gradient' (ornsteinUhlenbeck' n t f) y i‖ ≤ C' * (1 + ‖y‖^m) := by
  -- `∂ᵢ(P_t f)(y) = ρ ∫ ∂ᵢf(ρy + σz) dγ(z)` with `ρ = e^{-t}`, `σ = √(1 - ρ²)`
  -- (`gradient_ornsteinUhlenbeck'`). With `‖ρy + σz‖ ≤ ‖y‖ + ‖z‖` and
  -- `(a + b)^m ≤ c_m (a^m + b^m)` the integral is at most `C (1 + c_m ‖y‖^m + c_m E‖Z‖^m)`.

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
    constructor
    · exact MeasureTheory.integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg z) m)
    · exact le_refl _
  obtain ⟨K_m, hK_m_nn, hK_m_bound⟩ := h_moment

  -- `c_m = powerCoeff m`
  let c_m := powerCoeff m
  have hc_m_pos : 0 < c_m := powerCoeff_pos m hm

  -- the witness `C' = C c_m (2 + K_m) + 2 > 1`
  use C * c_m * (2 + K_m) + 2
  constructor
  · have h1 : 0 < C * c_m * (2 + K_m) := by positivity
    linarith
  · intro i y
    let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z j => ρ * y j + σ * z j
    have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _
    have hpoly_nn : 0 ≤ 1 + ‖y‖^m := by positivity

    -- `‖ρy + σz‖ ≤ ‖y‖ + ‖z‖`
    have h_norm_Y : ∀ z, ‖Y z‖ ≤ ‖y‖ + ‖z‖ := fun z => by
      calc ‖Y z‖ = ‖fun j => ρ * y j + σ * z j‖ := rfl
        _ ≤ ‖fun j => ρ * y j‖ + ‖fun j => σ * z j‖ := norm_add_le _ _
        _ = |ρ| * ‖y‖ + |σ| * ‖z‖ := by
            have h1 : ‖fun j => ρ * y j‖ = |ρ| * ‖y‖ := by
              change ‖ρ • y‖ = |ρ| * ‖y‖; rw [norm_smul, Real.norm_eq_abs]
            have h2 : ‖fun j => σ * z j‖ = |σ| * ‖z‖ := by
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

    have h_grad_formula := gradient_ornsteinUhlenbeck' f t y hf_bounded ht hf_smooth
      ⟨C, m, hC, hm, hf_grad⟩ i
    rw [h_grad_formula]

    -- `‖ρ ∫ ∂ᵢf(Y z) dγ‖ ≤ ∫ |∂ᵢf(Y z)| dγ`
    have step1 : ‖ρ * ∫ z, gradient' f (Y z) i ∂γn‖ ≤ ∫ z, ‖gradient' f (Y z) i‖ ∂γn := by
      calc ‖ρ * ∫ z, gradient' f (Y z) i ∂γn‖
          = |ρ| * ‖∫ z, gradient' f (Y z) i ∂γn‖ := by rw [norm_mul, Real.norm_eq_abs]
        _ ≤ 1 * ‖∫ z, gradient' f (Y z) i ∂γn‖ := by
            apply mul_le_mul_of_nonneg_right hρ_abs (norm_nonneg _)
        _ = ‖∫ z, gradient' f (Y z) i ∂γn‖ := by ring
        _ ≤ ∫ z, ‖gradient' f (Y z) i‖ ∂γn := norm_integral_le_integral_norm _

    -- `≤ ∫ C (1 + ‖Y z‖^m) dγ`
    have step2 : ∫ z, ‖gradient' f (Y z) i‖ ∂γn ≤ ∫ z, C * (1 + ‖Y z‖^m) ∂γn := by
      apply MeasureTheory.integral_mono_of_nonneg
      · exact ae_of_all _ (fun z => norm_nonneg _)
      · exact h_integrand_integrable
      · exact ae_of_all _ (fun z => hf_grad i (Y z))

    -- `≤ C (1 + c_m ‖y‖^m + c_m K_m)`
    have h_integrand_bound : ∀ z, C * (1 + ‖Y z‖^m) ≤ C * (1 + c_m * (‖y‖^m + ‖z‖^m)) := fun z => by
      have h1 : ‖Y z‖^m ≤ (‖y‖ + ‖z‖)^m := Real.rpow_le_rpow (norm_nonneg _) (h_norm_Y z) hm
      have h2 : (‖y‖ + ‖z‖)^m ≤ c_m * (‖y‖^m + ‖z‖^m) := h_power_ineq z
      have h3 : ‖Y z‖^m ≤ c_m * (‖y‖^m + ‖z‖^m) := le_trans h1 h2
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
      linarith

    have h_second_integrable : Integrable (fun z => C * (1 + c_m * (‖y‖^m + ‖z‖^m))) γn := by
      apply MeasureTheory.Integrable.const_mul
      apply MeasureTheory.Integrable.add (MeasureTheory.integrable_const 1)
      apply MeasureTheory.Integrable.const_mul
      apply MeasureTheory.Integrable.add (MeasureTheory.integrable_const (‖y‖^m))
      exact h_moment_integrable

    have step3_ineq : ∫ z, C * (1 + ‖Y z‖^m) ∂γn ≤ ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn := by
      apply MeasureTheory.integral_mono h_integrand_integrable h_second_integrable
      intro z; exact h_integrand_bound z

    have : MeasureTheory.IsProbabilityMeasure γn :=
      MeasureTheory.Measure.pi.instIsProbabilityMeasure _
    have h_integral_eq : ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn =
        C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := by
      have h_const_int : ∫ _ : Fin n → ℝ, (1 : ℝ) ∂γn = 1 := by
        simp [MeasureTheory.integral_const]
      have h_const_y_int : ∫ _ : Fin n → ℝ, ‖y‖^m ∂γn = ‖y‖^m := by
        simp [MeasureTheory.integral_const]
      have h_int1 : Integrable (fun _ : Fin n → ℝ => (1 : ℝ) + c_m * ‖y‖^m) γn :=
        MeasureTheory.integrable_const _
      have h_int2 : Integrable (fun z : Fin n → ℝ => c_m * ‖z‖^m) γn :=
        MeasureTheory.Integrable.const_mul h_moment_integrable c_m
      calc ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn
          = ∫ z, C * (1 + c_m * ‖y‖^m + c_m * ‖z‖^m) ∂γn := by
            congr 1; funext z; ring
        _ = ∫ z, C * (1 + c_m * ‖y‖^m) + C * c_m * ‖z‖^m ∂γn := by
            congr 1; funext z; ring
        _ = ∫ z, C * (1 + c_m * ‖y‖^m) ∂γn + ∫ z, C * c_m * ‖z‖^m ∂γn := by
            rw [MeasureTheory.integral_add]
            · exact MeasureTheory.integrable_const (C * (1 + c_m * ‖y‖^m))
            · have h_eq : (fun z : Fin n → ℝ => C * c_m * ‖z‖^m) = (fun z => C * (c_m * ‖z‖^m)) := by
                funext z; ring
              rw [h_eq]
              exact MeasureTheory.Integrable.const_mul h_int2 C
        _ = C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := by
            congr 1
            · rw [MeasureTheory.integral_const]
              simp only [probReal_univ, smul_eq_mul, one_mul]
            · have hconst :
                  (∫ z, C * c_m * ‖z‖^m ∂γn) = (C * c_m) * ∫ z, ‖z‖^m ∂γn := by
                simpa [mul_assoc] using
                  (MeasureTheory.integral_const_mul (μ := γn) (r := C * c_m)
                    (f := fun z : Fin n → ℝ => ‖z‖^m))
              simpa [mul_assoc] using hconst

    have step3 : ∫ z, C * (1 + ‖Y z‖^m) ∂γn ≤ C * (1 + c_m * ‖y‖^m) + C * c_m * K_m := by
      calc ∫ z, C * (1 + ‖Y z‖^m) ∂γn
          ≤ ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn := step3_ineq
        _ = C * (1 + c_m * ‖y‖^m) + C * c_m * ∫ z, ‖z‖^m ∂γn := h_integral_eq
        _ ≤ C * (1 + c_m * ‖y‖^m) + C * c_m * K_m := by
            have h_ineq : C * c_m * ∫ z, ‖z‖^m ∂γn ≤ C * c_m * K_m := by
              apply mul_le_mul_of_nonneg_left hK_m_bound
              positivity
            linarith

    -- `≤ C' (1 + ‖y‖^m)`
    have hc_m_ge_one : 1 ≤ c_m := powerCoeff_ge_one m hm

    have step4 : C * (1 + c_m * ‖y‖^m) + C * c_m * K_m ≤ (C * c_m * (2 + K_m) + 2) * (1 + ‖y‖^m) := by
      have h1 : C * (1 + c_m * ‖y‖^m) ≤ C * c_m * (1 + ‖y‖^m) := by
        have h1a : 1 + c_m * ‖y‖^m ≤ c_m * (1 + ‖y‖^m) := by
          calc 1 + c_m * ‖y‖^m ≤ c_m * 1 + c_m * ‖y‖^m := by linarith
            _ = c_m * (1 + ‖y‖^m) := by ring
        calc C * (1 + c_m * ‖y‖^m) ≤ C * (c_m * (1 + ‖y‖^m)) := by
              apply mul_le_mul_of_nonneg_left h1a (le_of_lt hC)
          _ = C * c_m * (1 + ‖y‖^m) := by ring
      have h2 : C * c_m * K_m ≤ C * c_m * K_m * (1 + ‖y‖^m) := by
        have h2a : 0 ≤ C * c_m * K_m * ‖y‖^m := by positivity
        linarith
      calc C * (1 + c_m * ‖y‖^m) + C * c_m * K_m
          ≤ C * c_m * (1 + ‖y‖^m) + C * c_m * K_m * (1 + ‖y‖^m) := by linarith
        _ = C * c_m * (1 + K_m) * (1 + ‖y‖^m) := by ring
        _ ≤ C * c_m * (2 + K_m) * (1 + ‖y‖^m) := by
            apply mul_le_mul_of_nonneg_right _ hpoly_nn
            have h3a : 1 + K_m ≤ 2 + K_m := by linarith
            nlinarith [hC, hc_m_pos]
        _ ≤ (C * c_m * (2 + K_m) + 2) * (1 + ‖y‖^m) := by
            have h4a : 0 ≤ 2 * (1 + ‖y‖^m) := by positivity
            linarith

    calc ‖ρ * ∫ z, gradient' f (Y z) i ∂γn‖
        ≤ ∫ z, ‖gradient' f (Y z) i‖ ∂γn := step1
      _ ≤ ∫ z, C * (1 + ‖Y z‖^m) ∂γn := step2
      _ ≤ C * (1 + c_m * ‖y‖^m) + C * c_m * K_m := step3
      _ ≤ (C * c_m * (2 + K_m) + 2) * (1 + ‖y‖^m) := step4

/-- `gradient_ornsteinUhlenbeck'_polynomial_growth` with an explicit constant: under the same
hypotheses, `|∂ᵢ(P_t f)(y)| ≤ (C c_m (2 + E‖Z‖^m) + 2)(1 + ‖y‖^m)` with `c_m = powerCoeff m` and
`Z` standard Gaussian in `ℝⁿ`.

The constant does not depend on `t`, so this gives a single polynomial bound on the gradients of
`P_t f` for all `t > 0`. -/
lemma gradient_ornsteinUhlenbeck'_polynomial_growth_explicit {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 2 f)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_grad : ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    let γn : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∀ i y,
      ‖gradient' (ornsteinUhlenbeck' n t f) y i‖ ≤
        (C * powerCoeff m * (2 + (∫ z, ‖z‖^m ∂γn)) + 2) * (1 + ‖y‖^m) := by
  classical
  intro γn i y
  set ρ := Real.exp (-t) with hρ_def
  set σ := Real.sqrt (1 - Real.exp (-2 * t)) with hσ_def

  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_le_one : ρ ≤ 1 := by
    have : -t < 0 := by linarith
    exact le_of_lt (Real.exp_lt_one_iff.mpr this)
  have hρ_abs : |ρ| ≤ 1 := by rwa [abs_of_pos hρ_pos]
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_le_one : σ ≤ 1 := by
    have h1 : 1 - Real.exp (-2 * t) ≤ 1 := by linarith [Real.exp_pos (-2 * t)]
    calc
      σ = Real.sqrt (1 - Real.exp (-2 * t)) := hσ_def
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt h1
      _ = 1 := Real.sqrt_one

  have h_moment_integrable : Integrable (fun z : Fin n → ℝ => ‖z‖^m) γn := by
    have h := polynomial_times_gaussian_integrable (n := n) 1 m hm
    simp only [one_mul] at h
    refine MeasureTheory.Integrable.mono h ?_ ?_
    · apply (continuous_norm.rpow_const (fun _ => Or.inr hm)).aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖z‖^m)]
      exact le_add_of_nonneg_left (by norm_num)

  let K_m : ℝ := ∫ z : Fin n → ℝ, ‖z‖^m ∂γn
  have hK_m_nn : 0 ≤ K_m := by
    exact MeasureTheory.integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg z) m)

  let c_m : ℝ := powerCoeff m
  have hc_m_pos : 0 < c_m := powerCoeff_pos m hm
  have hpoly_nn : 0 ≤ 1 + ‖y‖^m := by positivity

  let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z j => ρ * y j + σ * z j

  -- `‖ρy + σz‖ ≤ ‖y‖ + ‖z‖`
  have h_norm_Y : ∀ z, ‖Y z‖ ≤ ‖y‖ + ‖z‖ := fun z => by
    calc ‖Y z‖ = ‖fun j => ρ * y j + σ * z j‖ := rfl
      _ ≤ ‖fun j => ρ * y j‖ + ‖fun j => σ * z j‖ := norm_add_le _ _
      _ = |ρ| * ‖y‖ + |σ| * ‖z‖ := by
          have h1 : ‖fun j => ρ * y j‖ = |ρ| * ‖y‖ := by
            change ‖ρ • y‖ = |ρ| * ‖y‖; rw [norm_smul, Real.norm_eq_abs]
          have h2 : ‖fun j => σ * z j‖ = |σ| * ‖z‖ := by
            change ‖σ • z‖ = |σ| * ‖z‖; rw [norm_smul, Real.norm_eq_abs]
          rw [h1, h2]
      _ ≤ 1 * ‖y‖ + 1 * ‖z‖ := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right hρ_abs (norm_nonneg _)
          · have hσ_abs : |σ| ≤ 1 := by
              simpa [abs_of_nonneg hσ_nn] using hσ_le_one
            exact mul_le_mul_of_nonneg_right hσ_abs (norm_nonneg _)
      _ = ‖y‖ + ‖z‖ := by ring

  have h_power_ineq : ∀ z : Fin n → ℝ, (‖y‖ + ‖z‖)^m ≤ c_m * (‖y‖^m + ‖z‖^m) := fun z =>
    rpow_add_le_powerCoeff_mul m hm ‖y‖ ‖z‖ (norm_nonneg _) (norm_nonneg z)

  have h_integrand_integrable : Integrable (fun z => C * (1 + ‖Y z‖^m)) γn := by
    apply MeasureTheory.Integrable.const_mul
    apply MeasureTheory.Integrable.add (MeasureTheory.integrable_const 1)
    exact polynomial_times_gaussian_integrable_norm_rpow n y m hm ρ σ hρ_le_one

  have h_grad_formula := gradient_ornsteinUhlenbeck' f t y hf_bounded ht hf_smooth
    ⟨C, m, hC, hm, hf_grad⟩ i
  rw [h_grad_formula]

  -- `‖ρ ∫ ∂ᵢf(Y z) dγ‖ ≤ ∫ |∂ᵢf(Y z)| dγ`
  have step1 : ‖ρ * ∫ z, gradient' f (Y z) i ∂γn‖ ≤ ∫ z, ‖gradient' f (Y z) i‖ ∂γn := by
    calc ‖ρ * ∫ z, gradient' f (Y z) i ∂γn‖
        = |ρ| * ‖∫ z, gradient' f (Y z) i ∂γn‖ := by rw [norm_mul, Real.norm_eq_abs]
      _ ≤ 1 * ‖∫ z, gradient' f (Y z) i ∂γn‖ := by
          apply mul_le_mul_of_nonneg_right hρ_abs (norm_nonneg _)
      _ = ‖∫ z, gradient' f (Y z) i ∂γn‖ := by ring
      _ ≤ ∫ z, ‖gradient' f (Y z) i‖ ∂γn := norm_integral_le_integral_norm _

  -- `≤ ∫ C (1 + ‖Y z‖^m) dγ`
  have step2 : ∫ z, ‖gradient' f (Y z) i‖ ∂γn ≤ ∫ z, C * (1 + ‖Y z‖^m) ∂γn := by
    apply MeasureTheory.integral_mono_of_nonneg
    · exact ae_of_all _ (fun z => norm_nonneg _)
    · exact h_integrand_integrable
    · exact ae_of_all _ (fun z => hf_grad i (Y z))

  -- bound the polynomial integral using `‖Y z‖ ≤ ‖y‖ + ‖z‖`
  have h_integrand_bound :
      ∀ z, C * (1 + ‖Y z‖^m) ≤ C * (1 + c_m * (‖y‖^m + ‖z‖^m)) := fun z => by
    have h1 : ‖Y z‖^m ≤ (‖y‖ + ‖z‖)^m := Real.rpow_le_rpow (norm_nonneg _) (h_norm_Y z) hm
    have h2 : (‖y‖ + ‖z‖)^m ≤ c_m * (‖y‖^m + ‖z‖^m) := h_power_ineq z
    have h3 : ‖Y z‖^m ≤ c_m * (‖y‖^m + ‖z‖^m) := le_trans h1 h2
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
    linarith

  have h_second_integrable : Integrable (fun z => C * (1 + c_m * (‖y‖^m + ‖z‖^m))) γn := by
    apply MeasureTheory.Integrable.const_mul
    apply MeasureTheory.Integrable.add (MeasureTheory.integrable_const 1)
    apply MeasureTheory.Integrable.const_mul
    apply MeasureTheory.Integrable.add (MeasureTheory.integrable_const (‖y‖^m))
    exact h_moment_integrable

  have step3_ineq :
      ∫ z, C * (1 + ‖Y z‖^m) ∂γn ≤ ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn := by
    apply MeasureTheory.integral_mono h_integrand_integrable h_second_integrable
    intro z; exact h_integrand_bound z

  have : MeasureTheory.IsProbabilityMeasure γn :=
    MeasureTheory.Measure.pi.instIsProbabilityMeasure _
  have h_integral_eq :
      ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn =
        C * (1 + c_m * ‖y‖^m) + C * c_m * K_m := by
    have h_int2 : Integrable (fun z : Fin n → ℝ => c_m * ‖z‖^m) γn :=
      MeasureTheory.Integrable.const_mul h_moment_integrable c_m
    calc ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn
        = ∫ z, C * (1 + c_m * ‖y‖^m + c_m * ‖z‖^m) ∂γn := by
            congr 1; funext z; ring
      _ = ∫ z, C * (1 + c_m * ‖y‖^m) + C * c_m * ‖z‖^m ∂γn := by
            congr 1; funext z; ring
      _ = ∫ z, C * (1 + c_m * ‖y‖^m) ∂γn + ∫ z, C * c_m * ‖z‖^m ∂γn := by
            rw [MeasureTheory.integral_add]
            · exact MeasureTheory.integrable_const (C * (1 + c_m * ‖y‖^m))
            · have h_eq : (fun z : Fin n → ℝ => C * c_m * ‖z‖^m) = (fun z => C * (c_m * ‖z‖^m)) := by
                funext z; ring
              rw [h_eq]
              exact MeasureTheory.Integrable.const_mul h_int2 C
      _ = C * (1 + c_m * ‖y‖^m) + C * c_m * K_m := by
            congr 1
            · rw [MeasureTheory.integral_const]
              simp only [probReal_univ, smul_eq_mul, one_mul]
            · calc
                ∫ z : Fin n → ℝ, C * c_m * ‖z‖ ^ m ∂γn
                    = C * ∫ z : Fin n → ℝ, c_m * ‖z‖ ^ m ∂γn := by
                        simpa [mul_assoc] using
                          (MeasureTheory.integral_const_mul (μ := γn) C (fun z : Fin n → ℝ => c_m * ‖z‖ ^ m))
                _ = C * (c_m * ∫ z : Fin n → ℝ, ‖z‖ ^ m ∂γn) := by
                        congr 1
                        simpa using
                          (MeasureTheory.integral_const_mul (μ := γn) c_m (fun z : Fin n → ℝ => ‖z‖ ^ m))
                _ = C * c_m * K_m := by
                        simp [K_m, mul_assoc]

  have step3 : ∫ z, C * (1 + ‖Y z‖^m) ∂γn ≤ C * (1 + c_m * ‖y‖^m) + C * c_m * K_m := by
    calc ∫ z, C * (1 + ‖Y z‖^m) ∂γn
        ≤ ∫ z, C * (1 + c_m * (‖y‖^m + ‖z‖^m)) ∂γn := step3_ineq
      _ = C * (1 + c_m * ‖y‖^m) + C * c_m * K_m := h_integral_eq

  -- rearrange into the form `(C c_m (2 + E‖Z‖^m) + 2)(1 + ‖y‖^m)`
  have step4 :
      C * (1 + c_m * ‖y‖^m) + C * c_m * K_m ≤ (C * c_m * (2 + K_m) + 2) * (1 + ‖y‖^m) := by
    have h1 : C * (1 + c_m * ‖y‖^m) ≤ C * c_m * (1 + ‖y‖^m) := by
      have h1a : 1 + c_m * ‖y‖^m ≤ c_m * (1 + ‖y‖^m) := by
        calc 1 + c_m * ‖y‖^m ≤ c_m * 1 + c_m * ‖y‖^m := by
              have hc_m_ge_one : 1 ≤ c_m := powerCoeff_ge_one m hm
              linarith
          _ = c_m * (1 + ‖y‖^m) := by ring
      calc C * (1 + c_m * ‖y‖^m) ≤ C * (c_m * (1 + ‖y‖^m)) := by
            apply mul_le_mul_of_nonneg_left h1a (le_of_lt hC)
        _ = C * c_m * (1 + ‖y‖^m) := by ring
    have h2 : C * c_m * K_m ≤ C * c_m * K_m * (1 + ‖y‖^m) := by
      have h2a : 0 ≤ C * c_m * K_m * ‖y‖^m := by positivity
      linarith
    calc C * (1 + c_m * ‖y‖^m) + C * c_m * K_m
        ≤ C * c_m * (1 + ‖y‖^m) + C * c_m * K_m * (1 + ‖y‖^m) := by linarith
      _ = C * c_m * (1 + K_m) * (1 + ‖y‖^m) := by ring
      _ ≤ C * c_m * (2 + K_m) * (1 + ‖y‖^m) := by
          apply mul_le_mul_of_nonneg_right _ hpoly_nn
          have h3a : 1 + K_m ≤ 2 + K_m := by linarith
          nlinarith [hC, hc_m_pos]
      _ ≤ (C * c_m * (2 + K_m) + 2) * (1 + ‖y‖^m) := by
          have h4a : 0 ≤ 2 * (1 + ‖y‖^m) := by positivity
          linarith

  have :
      ‖ρ * ∫ z, gradient' f (Y z) i ∂γn‖ ≤ (C * c_m * (2 + K_m) + 2) * (1 + ‖y‖^m) :=
    (step1.trans (step2.trans (step3.trans step4)))
  have hneg2 : (-2 * t) = -(2 * t) := by ring
  simpa [γn, K_m, c_m, abs_of_pos hρ_pos, hρ_def, hσ_def, hneg2, Y] using this

/-- For `f` with values in `[ε, 1 - ε]` (`0 < ε ≤ 1/2`), the factor `1/φ(v_t)` with
`v_t = Φ⁻¹ ∘ P_t f` is bounded uniformly in `y`.

The semigroup `P_t f` is an average of values of `f`, so it also takes values in `[ε, 1 - ε]`;
hence `|v_t| ≤ |Φ⁻¹(ε)|` and `1/φ(v_t) = √(2π) exp(v_t²/2) ≤ √(2π) exp(Φ⁻¹(ε)²/2)`. A pointwise
bound `0 < f < 1` would not suffice. -/
lemma ornsteinUhlenbeck'_invPDF_bound {n : ℕ} (t : ℝ) (_ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (hf_meas : Measurable f) :
    ∃ B : ℝ, 0 < B ∧ ∀ y, (stdNormalPDF (v_t t f y))⁻¹ ≤ B := by

  -- `P_t f` takes values in `[ε, 1 - ε]`
  have hPt_bounds : ∀ y, ε ≤ ornsteinUhlenbeck' n t f y ∧ ornsteinUhlenbeck' n t f y ≤ 1 - ε := by
    intro y
    unfold ornsteinUhlenbeck' gaussianNoiseOp
    set γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    set g : (Fin n → ℝ) → ℝ := fun z => f (fun i => Real.exp (-t) * y i + Real.sqrt (1 - Real.exp (-t)^2) * z i)
    constructor
    · have hg_ge : ∀ z : Fin n → ℝ, ε ≤ g z := fun z => (hf_uniform_interior _).1
      have hg_nn : ∀ z : Fin n → ℝ, 0 ≤ g z := fun z => by
        have h := (hf_uniform_interior (fun i => Real.exp (-t) * y i + Real.sqrt (1 - Real.exp (-t)^2) * z i)).1
        linarith
      have hg_int : MeasureTheory.Integrable g γn := by
        apply MeasureTheory.Integrable.of_bound (C := 1)
        · apply Measurable.aestronglyMeasurable
          apply hf_meas.comp
          apply Measurable.of_eval (fun i => ?_)
          exact measurable_const.add (measurable_const.mul (measurable_pi_apply i))
        · apply Filter.Eventually.of_forall; intro z
          have hfz := hf_uniform_interior (fun i => Real.exp (-t) * y i + Real.sqrt (1 - Real.exp (-t)^2) * z i)
          rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hfz.1])]
          linarith [hfz.2]
      calc ∫ z, g z ∂γn
        ≥ ∫ _z, ε ∂γn := MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall (fun _ => le_of_lt hε))
            hg_int (Filter.Eventually.of_forall hg_ge)
        _ = ε := by simp [MeasureTheory.probReal_univ]
    · have hg_le : ∀ z : Fin n → ℝ, g z ≤ 1 - ε := fun z => (hf_uniform_interior _).2
      have hg_nn : ∀ z : Fin n → ℝ, 0 ≤ g z := fun z => by
        have h := (hf_uniform_interior (fun i => Real.exp (-t) * y i + Real.sqrt (1 - Real.exp (-t)^2) * z i)).1
        linarith
      calc ∫ z, g z ∂γn
        ≤ ∫ _z, (1 - ε) ∂γn := MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall hg_nn)
            (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall hg_le)
        _ = 1 - ε := by simp [MeasureTheory.probReal_univ]

  -- `|v_t| ≤ |Φ⁻¹(ε)|` by monotonicity of `Φ⁻¹` and `Φ⁻¹(1 - ε) = -Φ⁻¹(ε)`
  have hv_bound : ∀ y, |v_t t f y| ≤ |stdNormalQuantile ε| := by
    intro y
    unfold v_t v_t'
    have hPt := hPt_bounds y
    have hε_in : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε, by linarith⟩
    have hPt_in : ornsteinUhlenbeck' n t f y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hPt.1], by linarith [hPt.2]⟩
    have h1mε_in : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h_mono := stdNormalQuantile_strictMono_on
    have h_lower : stdNormalQuantile ε ≤ stdNormalQuantile (ornsteinUhlenbeck' n t f y) :=
      h_mono.monotoneOn hε_in hPt_in hPt.1
    have h_upper : stdNormalQuantile (ornsteinUhlenbeck' n t f y) ≤ stdNormalQuantile (1 - ε) :=
      h_mono.monotoneOn hPt_in h1mε_in hPt.2
    have h_sym : stdNormalQuantile (1 - ε) = -stdNormalQuantile ε :=
      stdNormalQuantile_one_sub ε hε (by linarith)
    rw [h_sym] at h_upper
    rw [abs_le]
    constructor
    · calc -|stdNormalQuantile ε| ≤ stdNormalQuantile ε := neg_abs_le _
        _ ≤ stdNormalQuantile (ornsteinUhlenbeck' n t f y) := h_lower
    · calc stdNormalQuantile (ornsteinUhlenbeck' n t f y) ≤ -stdNormalQuantile ε := h_upper
        _ ≤ |stdNormalQuantile ε| := by rw [abs_eq_max_neg]; exact le_max_right _ _

  -- `1/φ(z) = √(2π) exp(z²/2)` is increasing in `|z|`
  set Φ_ε := stdNormalQuantile ε
  use Real.sqrt (2 * Real.pi) * Real.exp (Φ_ε^2 / 2)
  constructor
  · positivity
  · intro y
    have hv := hv_bound y
    have h_inv_formula : ∀ z, (stdNormalPDF z)⁻¹ = Real.sqrt (2 * Real.pi) * Real.exp (z^2 / 2) := by
      intro z
      rw [stdNormalPDF]
      simp only [mul_inv_rev, inv_inv]
      have h_neg : -z^2 / 2 = -(z^2 / 2) := by ring
      rw [h_neg, Real.exp_neg, inv_inv]
      ring
    rw [h_inv_formula]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.sqrt_pos.mpr (by positivity)))
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    calc (v_t t f y)^2 = |v_t t f y|^2 := (sq_abs _).symm
      _ ≤ |Φ_ε|^2 := sq_le_sq' (by linarith [abs_nonneg (v_t t f y)]) hv
      _ = Φ_ε^2 := sq_abs _

/-- Polynomial gradient bound for `v_t = Φ⁻¹ ∘ P_t f`: for `t > 0` and a `C²` function `f` with
values in `[ε, 1 - ε]` and `|∂ᵢf(y)| ≤ C (1 + ‖y‖^m)`, there is `C' > 0` with
`|∂ᵢv_t(y)| ≤ C' (1 + ‖y‖^(m+1))`.

By the chain rule `∂ᵢv_t = ∂ᵢ(P_t f) / φ(v_t)` (`gradient_v_t`); the numerator is bounded by
`gradient_ornsteinUhlenbeck'_polynomial_growth` and `1/φ(v_t)` by
`ornsteinUhlenbeck'_invPDF_bound`. -/
lemma gradient_v_t_polynomial_bound {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (hf_smooth : ContDiff ℝ 2 f)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_grad : ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i y, ‖gradient' (v_t t f) y i‖ ≤ C' * (1 + ‖y‖^(m + 1)) := by

  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := fun x =>
    ⟨lt_of_lt_of_le hε (hf_uniform_interior x).1, lt_of_le_of_lt (hf_uniform_interior x).2 (by linarith)⟩

  -- polynomial growth of `∇(P_t f)`
  have hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1 := fun y =>
    ⟨le_of_lt (hf_interior y).1, le_of_lt (hf_interior y).2⟩
  obtain ⟨C_Pt, hC_Pt_pos, hC_Pt_bound⟩ :=
    gradient_ornsteinUhlenbeck'_polynomial_growth t ht f hf_bounded hf_smooth C m hC hm hf_grad

  -- uniform bound `1/φ(v_t) ≤ B`
  have hf_meas : Measurable f := hf_smooth.continuous.measurable
  obtain ⟨B, hB_pos, hB_bound⟩ := ornsteinUhlenbeck'_invPDF_bound t ht f ε hε hε_half hf_uniform_interior hf_meas

  -- the witness `C' = (C_Pt + 1)² max 1 B`
  use (C_Pt + 1)^2 * max 1 B
  constructor
  · have hmax_pos : 0 < max 1 B := lt_of_lt_of_le one_pos (le_max_left 1 B)
    have : 0 < C_Pt + 1 := by linarith
    positivity
  · intro i y
    have hy_nn : 0 ≤ ‖y‖ := norm_nonneg _
    have hpoly_nn : 0 ≤ 1 + ‖y‖^m := by positivity
    have hpoly1_nn : 0 ≤ 1 + ‖y‖^(m + 1) := by positivity
    have hC_Pt1_pos : 0 < C_Pt + 1 := by linarith


    -- `1 + ‖y‖^m ≤ 2 (1 + ‖y‖^(m+1))`
    have h_poly_upgrade : 1 + ‖y‖^m ≤ 2 * (1 + ‖y‖^(m + 1)) := by
      have h1 : ‖y‖^m ≤ 1 + ‖y‖^(m + 1) := by
        by_cases hy1 : ‖y‖ ≤ 1
        · calc ‖y‖^m ≤ 1 := Real.rpow_le_one hy_nn hy1 hm
            _ ≤ 1 + ‖y‖^(m + 1) := le_add_of_nonneg_right (Real.rpow_nonneg hy_nn _)
        · push Not at hy1
          calc ‖y‖^m ≤ ‖y‖^(m + 1) :=
                Real.rpow_le_rpow_of_exponent_le (le_of_lt hy1) (by linarith)
            _ ≤ 1 + ‖y‖^(m + 1) := le_add_of_nonneg_left (by norm_num)
      have h_pow_nn : 0 ≤ ‖y‖^(m + 1) := Real.rpow_nonneg hy_nn _
      linarith

    have h_grad_Pt := hC_Pt_bound i y
    have hf_meas : Measurable f := hf_smooth.continuous.measurable
    have h_chain := gradient_v_t f t y hf_bounded hf_interior ht hf_smooth
      ⟨C, m, hC, hm, hf_grad⟩ hf_meas
    have h_chain_i := congr_fun h_chain i
    have hφ_pos : 0 < stdNormalPDF (v_t t f y) := stdNormalPDF_pos (v_t t f y)
    have hφ_nn : 0 ≤ stdNormalPDF (v_t t f y) := le_of_lt hφ_pos
    have hsq_pos : 0 < (C_Pt + 1)^2 := by positivity
    have hmax_pos : 0 < max 1 B := lt_of_lt_of_le one_pos (le_max_left 1 B)
    have hpoly_le : 1 + ‖y‖^m ≤ 2 * (1 + ‖y‖^(m + 1)) := h_poly_upgrade

    -- chain rule: `∂ᵢv_t = ∂ᵢ(P_t f) / φ(v_t)`
    rw [h_chain_i, norm_mul, norm_div, norm_one]
    simp only [one_div]
    have h_norm_inv : ‖stdNormalPDF (v_t t f y)‖⁻¹ = (stdNormalPDF (v_t t f y))⁻¹ := by
      rw [Real.norm_of_nonneg hφ_nn]
    rw [h_norm_inv]

    have h_bound1 : (stdNormalPDF (v_t t f y))⁻¹ * ‖gradient' (ornsteinUhlenbeck' n t f) y i‖ ≤
        (stdNormalPDF (v_t t f y))⁻¹ * (C_Pt * (1 + ‖y‖^m)) := by
      apply mul_le_mul_of_nonneg_left h_grad_Pt (inv_nonneg.mpr hφ_nn)

    have h_upper : (stdNormalPDF (v_t t f y))⁻¹ ≤ B := hB_bound y
    have h_2Cpt_le : 2 * C_Pt ≤ (C_Pt + 1)^2 := by nlinarith [sq_nonneg C_Pt]
    have h_B_le : B ≤ max 1 B := le_max_right 1 B
    have hCpt_nn : 0 ≤ C_Pt := le_of_lt (lt_trans zero_lt_one hC_Pt_pos)

    calc (stdNormalPDF (v_t t f y))⁻¹ * ‖gradient' (ornsteinUhlenbeck' n t f) y i‖
        ≤ (stdNormalPDF (v_t t f y))⁻¹ * (C_Pt * (1 + ‖y‖^m)) := h_bound1
      _ ≤ (stdNormalPDF (v_t t f y))⁻¹ * (C_Pt * (2 * (1 + ‖y‖^(m + 1)))) := by
          apply mul_le_mul_of_nonneg_left
          · apply mul_le_mul_of_nonneg_left hpoly_le hCpt_nn
          · exact inv_nonneg.mpr hφ_nn
      _ = (2 * C_Pt * (stdNormalPDF (v_t t f y))⁻¹) * (1 + ‖y‖^(m + 1)) := by ring
      _ ≤ (2 * C_Pt * B) * (1 + ‖y‖^(m + 1)) := by
          apply mul_le_mul_of_nonneg_right _ hpoly1_nn
          apply mul_le_mul_of_nonneg_left h_upper (by linarith : 0 ≤ 2 * C_Pt)
      _ ≤ ((C_Pt + 1)^2 * B) * (1 + ‖y‖^(m + 1)) := by
          apply mul_le_mul_of_nonneg_right _ hpoly1_nn
          apply mul_le_mul_of_nonneg_right h_2Cpt_le (le_of_lt hB_pos)
      _ ≤ ((C_Pt + 1)^2 * max 1 B) * (1 + ‖y‖^(m + 1)) := by
          apply mul_le_mul_of_nonneg_right _ hpoly1_nn
          apply mul_le_mul_of_nonneg_left h_B_le (le_of_lt hsq_pos)

/-- Polynomial domination: `(Cf + Cg + 2)² (2 + S^(mf+1) + S^(mg+1))² ≤ C(1 + S^m)` for
`S ≥ 0`, with `C = 16 (Cf + Cg + 2)² + 1` and `m = 2 (max mf mg + 1)`. -/
lemma polynomial_square_domination (Cf Cg mf mg : ℝ)
    (hCf : 0 < Cf) (hCg : 0 < Cg) (hmf : 0 ≤ mf) (hmg : 0 ≤ mg) :
    let C := 16 * (Cf + Cg + 2)^2 + 1
    let m := 2 * (max mf mg + 1)
    ∀ S : ℝ, 0 ≤ S →
      (Cf + Cg + 2)^2 * (2 + S^(mf + 1) + S^(mg + 1))^2 ≤ C * (1 + S^m) := by
  intro C m S hS
  by_cases hS1 : 1 ≤ S
  · -- for `S ≥ 1` the highest power dominates
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
    -- `(2 + S^a + S^b)² ≤ (4 S^max(a,b))² = 16 S^(2 max(a,b))`
    have h_pow_bound : (2 + S^(mf + 1) + S^(mg + 1))^2 ≤ 16 * S^(2 * (max mf mg + 1)) := by
      have h1 : 2 ≤ 2 * S^(max mf mg + 1) := by
        have hS_ge : 1 ≤ S^(max mf mg + 1) := by
          calc 1 = S^(0 : ℝ) := (Real.rpow_zero S).symm
            _ ≤ S^(max mf mg + 1) := Real.rpow_le_rpow_of_exponent_le hS1 (by linarith [le_max_left mf mg, hmf])
        linarith
      have h2 : S^(mf + 1) ≤ S^(max mf mg + 1) :=
        Real.rpow_le_rpow_of_exponent_le hS1 (by linarith [le_max_left mf mg])
      have h3 : S^(mg + 1) ≤ S^(max mf mg + 1) :=
        Real.rpow_le_rpow_of_exponent_le hS1 (by linarith [le_max_right mf mg])
      have h_sum : 2 + S^(mf + 1) + S^(mg + 1) ≤ 4 * S^(max mf mg + 1) := by linarith
      have h_sq : (2 + S^(mf + 1) + S^(mg + 1))^2 ≤ (4 * S^(max mf mg + 1))^2 := by
        apply sq_le_sq'
        · have h_nn : 0 ≤ 2 + S^(mf + 1) + S^(mg + 1) := by positivity
          have h_rhs_nn : 0 ≤ 4 * S^(max mf mg + 1) := by positivity
          linarith
        · exact h_sum
      have h_rpow_sq : (S^(max mf mg + 1))^2 = S^(2 * (max mf mg + 1)) := by
        rw [(Real.rpow_mul_natCast (le_of_lt hS_pos) _ 2).symm]
        ring_nf
      calc (2 + S^(mf + 1) + S^(mg + 1))^2 ≤ (4 * S^(max mf mg + 1))^2 := h_sq
        _ = 16 * (S^(max mf mg + 1))^2 := by ring
        _ = 16 * S^(2 * (max mf mg + 1)) := by rw [h_rpow_sq]
    have h_exp_le : 2 * (max mf mg + 1) ≤ m := le_refl _
    have h_pow_dom : S^(2 * (max mf mg + 1)) ≤ S^m :=
      Real.rpow_le_rpow_of_exponent_le hS1 h_exp_le
    have h_coef : (Cf + Cg + 2)^2 * 16 ≤ C := by
      simp only [C]; linarith [sq_nonneg (Cf + Cg + 2)]
    calc (Cf + Cg + 2)^2 * (2 + S^(mf + 1) + S^(mg + 1))^2
        ≤ (Cf + Cg + 2)^2 * (16 * S^(2 * (max mf mg + 1))) := by
            apply mul_le_mul_of_nonneg_left h_pow_bound (sq_nonneg _)
      _ = (Cf + Cg + 2)^2 * 16 * S^(2 * (max mf mg + 1)) := by ring
      _ ≤ C * S^(2 * (max mf mg + 1)) := by
            apply mul_le_mul_of_nonneg_right h_coef (Real.rpow_nonneg (le_of_lt hS_pos) _)
      _ ≤ C * S^m := by
            apply mul_le_mul_of_nonneg_left h_pow_dom (by simp only [C]; positivity)
      _ ≤ C * (1 + S^m) := by
            apply mul_le_mul_of_nonneg_left _ (by simp only [C]; positivity)
            linarith [Real.rpow_nonneg (le_of_lt hS_pos) m]
  · -- for `S < 1` every power is at most `1`
    push Not at hS1
    have h_pow_le_1 : ∀ e : ℝ, 0 < e → S^e ≤ 1 := fun e he => by
      by_cases hSz : S = 0
      · simp [hSz, Real.zero_rpow (ne_of_gt he)]
      · have hS_pos : 0 < S := lt_of_le_of_ne hS (Ne.symm hSz)
        calc S^e ≤ S^(0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hS_pos (le_of_lt hS1) (le_of_lt he)
          _ = 1 := Real.rpow_zero S
    have h_sum_le : 2 + S^(mf + 1) + S^(mg + 1) ≤ 4 := by
      have h1 : S^(mf + 1) ≤ 1 := h_pow_le_1 _ (by linarith)
      have h2 : S^(mg + 1) ≤ 1 := h_pow_le_1 _ (by linarith)
      linarith
    have h_lhs : (Cf + Cg + 2)^2 * (2 + S^(mf + 1) + S^(mg + 1))^2 ≤ 16 * (Cf + Cg + 2)^2 := by
      have h_sq : (2 + S^(mf + 1) + S^(mg + 1))^2 ≤ 16 := by
        have h_nn : 0 ≤ 2 + S^(mf + 1) + S^(mg + 1) := by positivity
        calc (2 + S^(mf + 1) + S^(mg + 1))^2 ≤ 4^2 := by
              apply sq_le_sq' <;> linarith
          _ = 16 := by norm_num
      calc (Cf + Cg + 2)^2 * (2 + S^(mf + 1) + S^(mg + 1))^2
          ≤ (Cf + Cg + 2)^2 * 16 := by apply mul_le_mul_of_nonneg_left h_sq (sq_nonneg _)
        _ = 16 * (Cf + Cg + 2)^2 := by ring
    have h_C_dom : 16 * (Cf + Cg + 2)^2 ≤ C := by
      simp only [C]; linarith [sq_nonneg (Cf + Cg + 2)]
    calc (Cf + Cg + 2)^2 * (2 + S^(mf + 1) + S^(mg + 1))^2
        ≤ 16 * (Cf + Cg + 2)^2 := h_lhs
      _ ≤ C := h_C_dom
      _ = C * 1 := by ring
      _ ≤ C * (1 + S^m) := by
          apply mul_le_mul_of_nonneg_left _ (by simp only [C]; positivity)
          linarith [Real.rpow_nonneg hS m]

end Gaussian
