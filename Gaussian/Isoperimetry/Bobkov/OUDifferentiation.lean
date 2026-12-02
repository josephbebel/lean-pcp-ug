import Gaussian.Isoperimetry.Bobkov.TimeParameters
open Finset

/-!
# Differentiation of the Ornstein–Uhlenbeck semigroup under the Gaussian integral

Time derivatives of `P_t f(x) = ∫ f(e^{-t} x + √(1 - e^{-2t}) z) dγ(z)`, the Ornstein–Uhlenbeck
(O-U) semigroup, for functions whose derivatives grow at most polynomially, as used in the
Bakry–Ledoux semigroup proof of Bobkov's inequality. Write `ρ = e^{-t}`, `σ = √(1 - e^{-2t})` and
`Y z = ρ x + σ z`.

## Main results

* `gradient_integral_relation`, `ibp_gradient_ou_path`, `hessian_integral_relation`: the
  integrals of `∂ᵢf(Y z)`, `zᵢ ∂ᵢf(Y z)` and `∂ᵢᵢf(Y z)` in terms of derivatives of `P_t f`.
* `ornsteinUhlenbeck'_differentiableAt`: `s ↦ P_s f(x)` is differentiable at `t > 0`.
* `eGrad_ornsteinUhlenbeckEuc_differentiableAt`: `s ↦ ∂ᵢ(P_s f)(x)` is differentiable at `t > 0`.
* `hasDerivAt_ou_integral`: differentiation under the integral (Leibniz rule) for `P_s f(x)`.
* `ornsteinUhlenbeck_deriv_poly`: `d/dt P_t f(x) = L(P_t f)(x)`, with `L = Δ - x·∇`.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics
open BobkovHelpers

variable {n r : ℕ}

open Classical

/-! ## Steps of the time-derivative formula

The lemmas below are the steps of `ornsteinUhlenbeck_deriv_poly`, the polynomial-growth version of
`ornsteinUhlenbeck_deriv`:

1. `gradient_ou_path_integrable` - Integrability of `gradient' f (Y z) i` against Gaussian
2. `grad_mul_z_ou_path_integrable` - Integrability of `z_i * gradient' f (Y z) i`
3. `gradient_integral_relation` - `∫ gradient' f (Y z) i dγ = (1/ρ) * gradient' (P_t f) x i`
4. `ibp_gradient_ou_path` - IBP: `∫ z_i * gradient' f (Y z) i = σ * ∫ gradient² f (Y z) i`
5. `hessian_integral_relation` - `∫ gradient² f (Y z) i dγ = (1/ρ²) * gradient² (P_t f) x i`
6. `ou_integrand_hasDerivAt` - Chain rule for `d/dt f(Y_t z)` (used by `hasDerivAt_ou_integral`)

The coefficient identities `ou_coeff_*` (`-ρ/ρ = -1`, `σσ'/ρ² = 1`) state the two cancellations
of the formula; the proof of `ornsteinUhlenbeck_deriv_poly` computes these coefficients inline.
-/

/-- Coefficient identity: σ·σ'/ρ² = 1 where ρ = e^{-t}, σ = √(1-e^{-2t}), σ' = e^{-2t}/σ.

This identity simplifies the z-term in the O-U derivative formula. -/
lemma ou_coeff_sigma_sigma'_div_rho_sq (t : ℝ) (ht : 0 < t) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let σ' := Real.exp (-2 * t) / σ
    (σ' / σ) * σ^2 / ρ^2 = 1 := by
  intro ρ σ σ'
  have hρ_ne : ρ ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hσ_sq_pos : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_t_pos t ht
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have hρ_sq : ρ^2 = Real.exp (-2 * t) := by simp only [ρ, sq, ← Real.exp_add]; ring_nf
  have hσ_sq : σ^2 = 1 - Real.exp (-2 * t) := Real.sq_sqrt (le_of_lt hσ_sq_pos)
  -- (σ'/σ) * σ² / ρ² = (e^{-2t}/σ)/σ * (1 - e^{-2t}) / e^{-2t}
  --                   = e^{-2t}/σ² * (1 - e^{-2t}) / e^{-2t}
  --                   = (1 - e^{-2t})/σ² = 1
  calc (σ' / σ) * σ^2 / ρ^2
      = (Real.exp (-2 * t) / σ / σ) * σ^2 / ρ^2 := rfl
    _ = (Real.exp (-2 * t) / σ^2) * σ^2 / ρ^2 := by
        congr 2; field_simp [hσ_ne]
    _ = Real.exp (-2 * t) / ρ^2 := by field_simp [hσ_ne]
    _ = Real.exp (-2 * t) / Real.exp (-2 * t) := by rw [hρ_sq]
    _ = 1 := div_self (ne_of_gt (Real.exp_pos _))

/-- Coefficient identity: -ρ · (1/ρ) = -1 where ρ = e^{-t}.

This identity simplifies the x-term in the O-U derivative formula. -/
lemma ou_coeff_neg_rho_div_rho (t : ℝ) :
    let ρ := Real.exp (-t); -ρ * (1 / ρ) = -1 := by
  intro ρ
  have hρ_ne : ρ ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp [hρ_ne]

/-- Coefficient identity: (e^{-2t}/σ) · σ · (1/ρ²) = 1 where ρ = e^{-t}, σ = √(1-e^{-2t}).

This is the full coefficient simplification for the z-term (IBP + Hessian relation). -/
lemma ou_coeff_full_z_term (t : ℝ) (ht : 0 < t) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    (Real.exp (-2 * t) / σ) * σ * (1 / ρ^2) = 1 := by
  intro ρ σ
  have hρ_ne : ρ ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hρ_sq_ne : ρ^2 ≠ 0 := pow_ne_zero 2 hρ_ne
  have hσ_sq_pos : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_t_pos t ht
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have hρ_sq : ρ^2 = Real.exp (-2 * t) := by simp only [ρ, sq, ← Real.exp_add]; ring_nf
  calc (Real.exp (-2 * t) / σ) * σ * (1 / ρ^2)
      = Real.exp (-2 * t) / ρ^2 := by field_simp [hσ_ne, hρ_sq_ne]
    _ = Real.exp (-2 * t) / Real.exp (-2 * t) := by rw [hρ_sq]
    _ = 1 := div_self (ne_of_gt (Real.exp_pos _))

/-- Polynomial growth of `gradient' f` along the O-U path.

If `‖gradient' f y i‖ ≤ C_grad * (1 + ‖y‖^m_grad)`, then some `K' > 0` satisfies
`‖gradient' f (Y z) i‖ ≤ K' * (1 + ‖z‖^m_grad)`, where `Y z = ρ·x + σ·z` is the O-U path with
`ρ = exp(-t)`, `σ = √(1 - exp(-2t))`, and `K'` depends on `C_grad, m_grad, ρ, σ, x`. -/
lemma gradient_ou_path_poly_bound {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (C_grad m_grad : ℝ) (hC_grad : 0 < C_grad) (hm_grad : 0 ≤ m_grad)
    (h_grad_bound : ∀ i y, ‖gradient' f y i‖ ≤ C_grad * (1 + ‖y‖^m_grad)) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let Y := fun z : Fin n → ℝ => fun j => ρ * x j + σ * z j
    ∃ K' : ℝ, 0 < K' ∧ ∀ i z, ‖gradient' f (Y z) i‖ ≤ K' * (1 + ‖z‖^m_grad) := by
  intro ρ σ Y
  let K := ou_growth_constant ρ σ x
  -- ‖Y z‖ ≤ K * (1 + ‖z‖) by ou_path_norm_bound
  -- So ‖gradient' f (Y z) i‖ ≤ C_grad * (1 + ‖Y z‖^m_grad) ≤ C_grad * (1 + (K(1+‖z‖))^m_grad)
  -- ≤ C' * (1 + ‖z‖^m_grad) for suitable C'
  have hK_pos : 0 < K := ou_growth_constant_pos ρ σ x
  have hK_ge_one : 1 ≤ K := ou_growth_constant_ge_one ρ σ x
  have hY_bound : ∀ z, ‖Y z‖ ≤ K * (1 + ‖z‖) := fun z => by
    change ‖ρ • x + σ • z‖ ≤ K * (1 + ‖z‖)
    exact ou_path_norm_bound ρ σ x z
  have h2K_pow_pos : 0 < (2 * K)^m_grad := Real.rpow_pos_of_pos (by linarith) m_grad
  have hK' : 0 < 2 * C_grad * (2 * K)^m_grad := by positivity
  refine ⟨2 * C_grad * (2 * K)^m_grad, hK', fun i z => ?_⟩
  have h1z_pos : 0 < 1 + ‖z‖ := one_plus_norm_pos z
  have h1z_split : (1 + ‖z‖)^m_grad ≤ (2:ℝ)^m_grad * (1 + ‖z‖^m_grad) :=
    one_plus_norm_rpow_split z m_grad hm_grad
  calc ‖gradient' f (Y z) i‖ ≤ C_grad * (1 + ‖Y z‖^m_grad) := h_grad_bound i (Y z)
    _ ≤ C_grad * (1 + (K * (1 + ‖z‖))^m_grad) := by
        have := hY_bound z
        have hm := Real.rpow_le_rpow (norm_nonneg _) this hm_grad
        nlinarith [norm_rpow_nonneg (Y z) m_grad, hm]
    _ = C_grad * (1 + K^m_grad * (1 + ‖z‖)^m_grad) := by
        rw [mul_rpow (le_of_lt hK_pos) (le_of_lt h1z_pos)]
    _ ≤ C_grad * (1 + K^m_grad * (2:ℝ)^m_grad * (1 + ‖z‖^m_grad)) := by
        have hK_nn : 0 ≤ K^m_grad := Real.rpow_nonneg (le_of_lt hK_pos) m_grad
        have h_scaled : K^m_grad * (1 + ‖z‖)^m_grad ≤ K^m_grad * (2:ℝ)^m_grad * (1 + ‖z‖^m_grad) := by
          calc K^m_grad * (1 + ‖z‖)^m_grad
              ≤ K^m_grad * ((2:ℝ)^m_grad * (1 + ‖z‖^m_grad)) := mul_le_mul_of_nonneg_left h1z_split hK_nn
            _ = K^m_grad * (2:ℝ)^m_grad * (1 + ‖z‖^m_grad) := by ring
        have h1 : 1 + K^m_grad * (1 + ‖z‖)^m_grad ≤ 1 + K^m_grad * (2:ℝ)^m_grad * (1 + ‖z‖^m_grad) := by linarith
        exact mul_le_mul_of_nonneg_left h1 (le_of_lt hC_grad)
    _ = C_grad * (1 + (2 * K)^m_grad * (1 + ‖z‖^m_grad)) := by
        rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (le_of_lt hK_pos)]; ring
    _ ≤ 2 * C_grad * (2 * K)^m_grad * (1 + ‖z‖^m_grad) := by
        have h2K_pow_ge_one : 1 ≤ (2 * K)^m_grad := Real.one_le_rpow (by linarith) hm_grad
        have h1z_pow_ge_one : 1 ≤ (1 + ‖z‖^m_grad) := one_le_one_plus_norm_rpow z m_grad
        have hprod_ge_one : 1 ≤ (2 * K)^m_grad * (1 + ‖z‖^m_grad) :=
          one_le_mul_of_one_le_of_one_le h2K_pow_ge_one h1z_pow_ge_one
        nlinarith [hprod_ge_one, le_of_lt hC_grad]

/-- Integrability of gradient' after O-U path composition.

If `gradient' f` has polynomial growth, then `gradient' f (ρ·x + σ·z) i` is integrable
against the n-dimensional standard Gaussian measure. -/
lemma gradient_ou_path_integrable {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m)) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y := fun z : Fin n → ℝ => fun j => ρ * x j + σ * z j
    Integrable (fun z => gradient' f (Y z) i) γn := by
  intro ρ σ γn Y
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, h_grad_bound⟩ := hf_grad_growth
  obtain ⟨K', hK'_pos, h_poly_bound⟩ := gradient_ou_path_poly_bound f t x C_grad m_grad
    hC_grad hm_grad h_grad_bound
  have hdom : Integrable (fun z => K' * (1 + ‖z‖^m_grad)) γn :=
    polynomial_times_gaussian_integrable K' m_grad hm_grad
  have hmeas : AEStronglyMeasurable (fun z => gradient' f (Y z) i) γn := by
    have h_fderiv_meas : Measurable (fun y : Fin n → ℝ => fderiv ℝ f y (Pi.single i 1)) := by
      exact measurable_fderiv_apply_const (𝕜 := ℝ) (f := f) (Pi.single i 1)
    have hY_meas : Measurable Y := by
      have hY_cont : Continuous Y := by
        have h1 : Continuous fun z : Fin n → ℝ => ρ • x := continuous_const
        have h2 : Continuous fun z : Fin n → ℝ => σ • z := by
          change Continuous ((fun _ : Fin n → ℝ => σ) • fun z : Fin n → ℝ => z)
          exact continuous_const.smul continuous_id
        exact (h1.add h2).congr (by
          intro z
          ext j
          simp [Y])
      exact hY_cont.measurable
    have hmeas' : Measurable (fun z : Fin n → ℝ => fderiv ℝ f (Y z) (Pi.single i 1)) :=
      h_fderiv_meas.comp hY_meas
    have h_ae : (fun z : Fin n → ℝ => gradient' f (Y z) i) =ᵐ[γn]
        fun z => fderiv ℝ f (Y z) (Pi.single i 1) := by
      refine ae_of_all _ fun z => ?_
      have hf_diff : DifferentiableAt ℝ f (Y z) :=
        hf_smooth.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) |>.differentiableAt
      exact gradient_eq_fderiv i hf_diff
    exact hmeas'.aestronglyMeasurable.congr h_ae.symm
  exact Integrable.mono' hdom hmeas (ae_of_all _ (h_poly_bound i))

/-- Integrability of z_i * gradient' f (Y z) i against Gaussian.

This extends `gradient_ou_path_integrable` by one polynomial degree for the z_i factor. -/
lemma grad_mul_z_ou_path_integrable {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ) (i : Fin n)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m)) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y := fun z : Fin n → ℝ => fun j => ρ * x j + σ * z j
    Integrable (fun z => z i * gradient' f (Y z) i) γn := by
  intro ρ σ γn Y
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, h_grad_bound⟩ := hf_grad_growth
  obtain ⟨K', hK'_pos, h_poly_bound⟩ := gradient_ou_path_poly_bound f t x C_grad m_grad
    hC_grad hm_grad h_grad_bound
  -- The bound is ‖z_i * gradient' f (Y z) i‖ ≤ ‖z‖ * K' * (1 + ‖z‖^m_grad) ≤ 2*K' * (1 + ‖z‖^{m+1})
  let m' := m_grad + 1
  have hm'_nn : 0 ≤ m' := by linarith
  have h_bound : ∀ z, ‖z i * gradient' f (Y z) i‖ ≤ 2 * K' * (1 + ‖z‖^m') := fun z => by
    have hz_i : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
    have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
    have hgrad : ‖gradient' f (Y z) i‖ ≤ K' * (1 + ‖z‖^m_grad) := h_poly_bound i z
    have hmul : ‖z‖ * (‖z‖^m_grad) = ‖z‖^m' := by
      have h_pos : 0 ≤ ‖z‖ := norm_nonneg z
      by_cases hz0 : ‖z‖ = 0
      · -- When ‖z‖ = 0: LHS = 0 * (anything) = 0, RHS = 0^(m_grad+1) = 0
        simp only [hz0, zero_mul]
        exact (Real.zero_rpow (by linarith : m_grad + 1 ≠ 0)).symm
      · have h_pos' : 0 < ‖z‖ := lt_of_le_of_ne h_pos (Ne.symm hz0)
        have h1 : ‖z‖ * ‖z‖^m_grad = ‖z‖^(1:ℝ) * ‖z‖^m_grad := by rw [Real.rpow_one]
        have h2 : ‖z‖^(1:ℝ) * ‖z‖^m_grad = ‖z‖^(1 + m_grad) := (Real.rpow_add h_pos' 1 m_grad).symm
        have h3 : (1 : ℝ) + m_grad = m' := by simp only [m']; ring
        rw [h1, h2, h3]
    have h_norm_le : ‖z‖ ≤ 1 + ‖z‖^m' := by
      by_cases hz1 : ‖z‖ ≤ 1
      · linarith [Real.rpow_nonneg hz_nn m']
      · push Not at hz1
        have h1 : (1:ℝ) ≤ m' := by linarith
        calc ‖z‖ = ‖z‖^(1:ℝ) := (Real.rpow_one ‖z‖).symm
          _ ≤ ‖z‖^m' := Real.rpow_le_rpow_of_exponent_le (le_of_lt hz1) h1
          _ ≤ 1 + ‖z‖^m' := by linarith
    have hK'_nn : 0 ≤ K' := le_of_lt hK'_pos
    have hzi_nn : 0 ≤ ‖z i‖ := norm_nonneg _
    have hgrad_nn : 0 ≤ ‖gradient' f (Y z) i‖ := norm_nonneg _
    have h1m_nn : 0 ≤ 1 + ‖z‖^m_grad := one_plus_norm_rpow_nonneg z m_grad
    have h1m'_nn : 0 ≤ 1 + ‖z‖^m' := one_plus_norm_rpow_nonneg z m'
    calc ‖z i * gradient' f (Y z) i‖
        ≤ ‖z i‖ * ‖gradient' f (Y z) i‖ := norm_mul_le _ _
      _ ≤ ‖z‖ * ‖gradient' f (Y z) i‖ := by apply mul_le_mul_of_nonneg_right hz_i hgrad_nn
      _ ≤ ‖z‖ * (K' * (1 + ‖z‖^m_grad)) := by
          apply mul_le_mul_of_nonneg_left hgrad hz_nn
      _ = K' * ‖z‖ * (1 + ‖z‖^m_grad) := by ring
      _ = K' * (‖z‖ + ‖z‖ * ‖z‖^m_grad) := by ring
      _ = K' * (‖z‖ + ‖z‖^m') := by rw [hmul]
      _ ≤ K' * ((1 + ‖z‖^m') + ‖z‖^m') := by
          have hp : 0 ≤ ‖z‖^m' := Real.rpow_nonneg hz_nn m'
          nlinarith [h_norm_le, hp, hK'_nn]
      _ ≤ K' * (2 * (1 + ‖z‖^m')) := by
          have hp : 0 ≤ ‖z‖^m' := Real.rpow_nonneg hz_nn m'
          nlinarith [hp, hK'_nn]
      _ = 2 * K' * (1 + ‖z‖^m') := by ring
  have hdom : Integrable (fun z => 2 * K' * (1 + ‖z‖^m')) γn :=
    polynomial_times_gaussian_integrable (2 * K') m' hm'_nn
  have hmeas : AEStronglyMeasurable (fun z => z i * gradient' f (Y z) i) γn := by
    have h1 : AEStronglyMeasurable (fun z : Fin n → ℝ => z i) γn :=
      (measurable_pi_apply i).aestronglyMeasurable
    have hf_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m) :=
      ⟨C_grad, m_grad, hC_grad, hm_grad, h_grad_bound⟩
    have h2 : AEStronglyMeasurable (fun z => gradient' f (Y z) i) γn :=
      gradient_ou_path_integrable f t x i hf_smooth hf_grad_growth' |>.aestronglyMeasurable
    exact h1.mul h2
  exact Integrable.mono' hdom hmeas (ae_of_all _ h_bound)

/-- Gradient integral relation: `∫ ∂ᵢf(ρx + σz) dγ = (1/ρ) ∂ᵢ(P_t f)(x)`, a rearrangement of the
gradient formula `gradient_ornsteinUhlenbeck_poly`. -/
lemma gradient_integral_relation {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let Y := fun z : Fin n → ℝ => fun j => ρ * x j + σ * z j
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ z, gradient' f (Y z) i ∂γn = (1/ρ) * gradient' (ornsteinUhlenbeck' n t f) x i := by
  intro ρ σ Y γn
  have hρ_ne : ρ ≠ 0 := Real.exp_ne_zero (-t)
  -- The gradient formula: gradient' (P_t f) x i = ρ * ∫ gradient' f (Y z) i dγⁿ(z)
  have h_key : gradient' (ornsteinUhlenbeck' n t f) x i = ρ * ∫ z, gradient' f (Y z) i ∂γn := by
    convert gradient_ornsteinUhlenbeck_poly f t x ht hf_smooth hf_growth hf_grad_growth i using 2
  calc ∫ z, gradient' f (Y z) i ∂γn
      = (1/ρ) * (ρ * ∫ z, gradient' f (Y z) i ∂γn) := by field_simp [hρ_ne]
    _ = (1/ρ) * gradient' (ornsteinUhlenbeck' n t f) x i := by rw [h_key]

/-- Gaussian integration by parts along the O-U path:
`∫ zᵢ ∂ᵢf(Y z) dγ = σ ∫ ∂ᵢ∂ᵢf(Y z) dγ`, for `C³` functions `f` whose first and second derivatives
grow at most polynomially. It applies `E[zᵢ g(z)] = E[∂ᵢg(z)]` (`gaussianIBP_poly`) to
`g(z) = ∂ᵢf(Y z)`. -/
lemma ibp_gradient_ou_path {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let Y := fun z : Fin n → ℝ => fun j => ρ * x j + σ * z j
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ z, z i * gradient' f (Y z) i ∂γn = σ * ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn := by
  intro ρ σ Y γn
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, h_grad_bound⟩ := hf_grad_growth
  obtain ⟨C_hess, m_hess, hC_hess, hm_hess, h_hess_bound⟩ := hf_hess_growth
  have hσ_pos : 0 < σ := σ_pos_of_pos t ht
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  let g : (Fin n → ℝ) → ℝ := fun z => gradient' f (Y z) i
  have hg_diff : Differentiable ℝ g := by
    have hY_diff : Differentiable ℝ Y := by
      intro z; simp only [Y]
      apply DifferentiableAt.add
      · exact differentiableAt_const _
      · exact DifferentiableAt.mul (differentiableAt_const _) differentiableAt_id
    exact (differentiable_gradient' f (hf_smooth.of_le (by norm_num)) i).comp hY_diff
  have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖^m) := by
    obtain ⟨K', hK'_pos, h_poly_bound⟩ := gradient_ou_path_poly_bound f t x C_grad m_grad
      hC_grad hm_grad h_grad_bound
    exact ⟨K', m_grad, hK'_pos, hm_grad, fun z => h_poly_bound i z⟩
  -- Growth bounds on fderiv g (from Hessian bounds)
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ z, ‖fderiv ℝ g z‖ ≤ C * (1 + ‖z‖^m) := by
    -- fderiv g z = fderiv(gradient' f · i)(Y z) ∘ (σ • id)
    -- ‖fderiv g z‖ ≤ |σ| * ‖fderiv(gradient' f · i)(Y z)‖
    -- ≤ |σ| * n * C_hess * (1 + ‖Y z‖^m_hess) (crude bound using operator norm ≤ n * max coord)
    -- ≤ C' * (1 + ‖z‖^m_hess) for appropriate C'
    by_cases hn : n = 0
    · subst hn; exact Fin.elim0 i
    · -- Case `n ≠ 0`
      have hgi_grad_bound : ∀ j y, ‖gradient' (fun w => gradient' f w i) y j‖ ≤ C_hess * (1 + ‖y‖^m_hess) :=
        fun j y => h_hess_bound i j y
      obtain ⟨K', hK'_pos, h_poly_bound⟩ := gradient_ou_path_poly_bound (fun w => gradient' f w i)
        t x C_hess m_hess hC_hess hm_hess hgi_grad_bound
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      refine ⟨|σ| * n * K', m_hess, by positivity, hm_hess, fun z => ?_⟩
      have hY_diff : DifferentiableAt ℝ Y z := by
        simp only [Y]
        apply DifferentiableAt.add (differentiableAt_const _)
        exact (differentiableAt_const _).mul differentiableAt_id
      have hgi_diff : DifferentiableAt ℝ (fun w => gradient' f w i) (Y z) :=
        (differentiable_gradient' f (hf_smooth.of_le (by norm_num)) i).differentiableAt
      have h_chain : fderiv ℝ g z = (fderiv ℝ (fun w => gradient' f w i) (Y z)).comp (fderiv ℝ Y z) :=
        fderiv_comp z hgi_diff hY_diff
      have hfderiv_Y_norm : ‖fderiv ℝ Y z‖ = |σ| := by
        have hY_diff_j : ∀ j, DifferentiableAt ℝ (fun z : Fin n → ℝ => ρ * x j + σ * z j) z := fun j =>
          (differentiableAt_const _).add ((differentiableAt_const _).mul
            (differentiable_apply j).differentiableAt)
        have h_fderiv_eq : fderiv ℝ Y z = σ • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
          rw [fderiv_pi hY_diff_j]
          ext v j
          simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
            Pi.smul_apply, ContinuousLinearMap.coe_pi']
          have heq : (fun z : Fin n → ℝ => ρ * x j + σ * z j) = (fun z => σ * z j + ρ * x j) := by
            ext z; ring
          have h1 : fderiv ℝ (fun z : Fin n → ℝ => σ * z j + ρ * x j) z =
              fderiv ℝ (fun z : Fin n → ℝ => σ * z j) z := fderiv_add_const (ρ * x j)
          have h2 : fderiv ℝ (fun z : Fin n → ℝ => σ * z j) z =
              σ • fderiv ℝ (fun z : Fin n → ℝ => z j) z :=
            fderiv_const_mul (differentiable_apply j).differentiableAt σ
          have h3 : fderiv ℝ (fun z : Fin n → ℝ => z j) z = ContinuousLinearMap.proj j :=
            (hasFDerivAt_apply j z).fderiv
          simp only [heq, h1, h2, h3, smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [h_fderiv_eq]
        -- ‖σ • id‖ = |σ| * ‖id‖ = |σ| * 1 = |σ|
        have hFin_nonempty : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        have hnt : Nontrivial (Fin n → ℝ) := @Pi.nontrivial_at _ _ hFin_nonempty.some
          (fun _ => inferInstance) inferInstance
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
      -- Crude bound: `‖L‖ ≤ n · max_j ‖L(e_j)‖` for `L : (Fin n → ℝ) →L[ℝ] ℝ`
      have h_fderiv_bound : ‖fderiv ℝ (fun w => gradient' f w i) (Y z)‖ ≤ n * K' * (1 + ‖z‖^m_hess) := by
        let h : (Fin n → ℝ) → ℝ := fun w => gradient' f w i
        let L := fderiv ℝ h (Y z)
        have hh_diff : DifferentiableAt ℝ h (Y z) := (differentiable_gradient' f (hf_smooth.of_le (by norm_num)) i).differentiableAt
        have h_bound : 0 ≤ n * K' * (1 + ‖z‖^m_hess) := by
          have : 0 ≤ 1 + ‖z‖^m_hess := one_plus_norm_rpow_nonneg z m_hess
          positivity
        apply ContinuousLinearMap.opNorm_le_bound _ h_bound
        intro v
        let e : Fin n → (Fin n → ℝ) := fun j k => if j = k then 1 else 0
        -- L v = ∑ j, v j * L (e j) = ∑ j, v j * gradient' h (Y z) j
        have h_decomp : L v = ∑ j : Fin n, v j * L (e j) := by
          have h_v_eq : v = ∑ j : Fin n, v j • e j := by
            ext k
            simp only [e, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single k]
            · simp only [ite_true, mul_one]
            · intro j _ hjk; simp only [hjk, ite_false, mul_zero]
            · intro hk; exact (hk (Finset.mem_univ k)).elim
          conv_lhs => rw [h_v_eq]
          rw [map_sum]
          congr 1; ext j
          rw [map_smul, smul_eq_mul]
        have h_e_eq_single : ∀ j, e j = Pi.single j (1 : ℝ) := fun j => by
          ext k; simp only [e, Pi.single_apply]
          by_cases hjk : j = k <;> simp [hjk, eq_comm]
        have h_basis_eq : ∀ j, L (e j) = gradient' h (Y z) j := fun j => by
          rw [h_e_eq_single]
          exact (gradient_eq_fderiv j hh_diff).symm
        rw [h_decomp]
        calc |∑ j : Fin n, v j * L (e j)|
            ≤ ∑ j : Fin n, |v j * L (e j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |v j| * |L (e j)| := by congr 1; ext j; rw [abs_mul]
          _ = ∑ j : Fin n, |v j| * |gradient' h (Y z) j| := by congr 1; ext j; rw [h_basis_eq]
          _ ≤ ∑ j : Fin n, |v j| * (K' * (1 + ‖z‖^m_hess)) := by
              apply Finset.sum_le_sum; intro j _
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              have hbd := h_poly_bound j z
              have h_norm_eq : ‖gradient' h (Y z) j‖ = |gradient' h (Y z) j| := Real.norm_eq_abs _
              rw [← h_norm_eq]; exact hbd
          _ = (∑ j : Fin n, |v j|) * (K' * (1 + ‖z‖^m_hess)) := by rw [Finset.sum_mul]
          _ ≤ (n * ‖v‖) * (K' * (1 + ‖z‖^m_hess)) := by
              apply mul_le_mul_of_nonneg_right
              · -- ∑ |v_j| ≤ n * ‖v‖ since |v_j| ≤ ‖v‖
                calc ∑ j : Fin n, |v j|
                    ≤ ∑ j : Fin n, ‖v‖ := by
                        apply Finset.sum_le_sum; intro j _
                        exact norm_le_pi_norm v j
                  _ = n * ‖v‖ := by simp
              · exact mul_nonneg (le_of_lt hK'_pos) (one_plus_norm_rpow_nonneg z m_hess)
          _ = n * K' * (1 + ‖z‖^m_hess) * ‖v‖ := by ring
      calc ‖fderiv ℝ g z‖ = ‖(fderiv ℝ (fun w => gradient' f w i) (Y z)).comp (fderiv ℝ Y z)‖ := by rw [h_chain]
        _ ≤ ‖fderiv ℝ (fun w => gradient' f w i) (Y z)‖ * ‖fderiv ℝ Y z‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (n * K' * (1 + ‖z‖^m_hess)) * |σ| := by
            have h1 := h_fderiv_bound
            have h2 : ‖fderiv ℝ Y z‖ ≤ |σ| := by rw [hfderiv_Y_norm]
            have hK'_nn : 0 ≤ K' := le_of_lt hK'_pos
            have h_nn : 0 ≤ n * K' * (1 + ‖z‖^m_hess) := by
              have : 0 ≤ 1 + ‖z‖^m_hess := one_plus_norm_rpow_nonneg z m_hess
              positivity
            exact mul_le_mul h1 h2 (norm_nonneg _) h_nn
        _ = |σ| * n * K' * (1 + ‖z‖^m_hess) := by ring
  -- Gaussian integration by parts: `E[zᵢ g(z)] = E[∂ᵢg(z)]`
  have h_ibp_applied : ∫ z, z i * g z ∂γn = ∫ z, gradient' g z i ∂γn :=
    gaussianIBP_poly g i hg_diff hg_growth hg_grad_growth
  have h_grad_g : ∀ z, gradient' g z i = σ * gradient' (gradient' f · i) (Y z) i := fun z => by
    -- g = h ∘ Y where h y = gradient' f y i
    let h : (Fin n → ℝ) → ℝ := fun y => gradient' f y i
    have hh_diff : Differentiable ℝ h := differentiable_gradient' f (hf_smooth.of_le (by norm_num)) i
    have hY_diff : Differentiable ℝ Y := by
      intro w; simp only [Y]
      apply DifferentiableAt.add
      · exact differentiableAt_const _
      · exact DifferentiableAt.mul (differentiableAt_const _) differentiableAt_id
    -- fderiv Y z = σ • id (affine map)
    have hY_fderiv : fderiv ℝ Y z = σ • ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
      have hY_diff_j : ∀ j, DifferentiableAt ℝ (fun z : Fin n → ℝ => ρ * x j + σ * z j) z := fun j =>
        (differentiableAt_const _).add ((differentiableAt_const _).mul
          (differentiable_apply j).differentiableAt)
      rw [fderiv_pi hY_diff_j]
      ext v j
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Pi.smul_apply, ContinuousLinearMap.coe_pi']
      have heq : (fun z : Fin n → ℝ => ρ * x j + σ * z j) = (fun z => σ * z j + ρ * x j) := by
        ext z; ring
      have h1 : fderiv ℝ (fun z : Fin n → ℝ => σ * z j + ρ * x j) z =
          fderiv ℝ (fun z : Fin n → ℝ => σ * z j) z := fderiv_add_const (ρ * x j)
      have h2 : fderiv ℝ (fun z : Fin n → ℝ => σ * z j) z =
          σ • fderiv ℝ (fun z : Fin n → ℝ => z j) z :=
        fderiv_const_mul (differentiable_apply j).differentiableAt σ
      have h3 : fderiv ℝ (fun z : Fin n → ℝ => z j) z = ContinuousLinearMap.proj j :=
        (hasFDerivAt_apply j z).fderiv
      simp only [heq, h1, h2, h3, smul_apply, ContinuousLinearMap.proj_apply,
        smul_eq_mul]
    -- Chain rule: fderiv g = fderiv h ∘ fderiv Y = fderiv h ∘ (σ • id)
    have h_chain : fderiv ℝ g z = (fderiv ℝ h (Y z)).comp (fderiv ℝ Y z) :=
      fderiv_comp z (hh_diff (Y z)) (hY_diff z)
    have h_apply : fderiv ℝ g z (Pi.single i 1) = σ * fderiv ℝ h (Y z) (Pi.single i 1) := by
      rw [h_chain, hY_fderiv]
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul, smul_eq_mul]
    have hg_grad : gradient' g z i = fderiv ℝ g z (Pi.single i 1) :=
      gradient_eq_fderiv i (hg_diff z)
    have hh_grad : gradient' h (Y z) i = fderiv ℝ h (Y z) (Pi.single i 1) :=
      gradient_eq_fderiv i (hh_diff (Y z))
    calc gradient' g z i = fderiv ℝ g z (Pi.single i 1) := hg_grad
      _ = σ * fderiv ℝ h (Y z) (Pi.single i 1) := h_apply
      _ = σ * gradient' h (Y z) i := by rw [hh_grad]
      _ = σ * gradient' (gradient' f · i) (Y z) i := rfl
  calc ∫ z, z i * gradient' f (Y z) i ∂γn
      = ∫ z, z i * g z ∂γn := rfl
    _ = ∫ z, gradient' g z i ∂γn := h_ibp_applied
    _ = ∫ z, σ * gradient' (gradient' f · i) (Y z) i ∂γn := by
        congr 1; ext z; exact h_grad_g z
    _ = σ * ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn := integral_const_mul _ _

/-- Hessian integral relation: ∫ ∂ᵢᵢf (ρx + σz) dγ = (1/ρ²) * ∂ᵢᵢ(P_t f)(x).

This expresses the integral of the Hessian diagonal after the O-U path in terms of
the Hessian of the O-U semigroup applied to f. -/
lemma hessian_integral_relation {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let Y := fun z : Fin n → ℝ => fun j => ρ * x j + σ * z j
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn =
      (1/ρ^2) * gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := by
  intro ρ σ Y γn
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, h_grad_bound⟩ := hf_grad_growth
  obtain ⟨C_hess, m_hess, hC_hess, hm_hess, h_hess_bound⟩ := hf_hess_growth
  have hρ_ne : ρ ≠ 0 := Real.exp_ne_zero (-t)
  have hρsq_ne : ρ^2 ≠ 0 := pow_ne_zero 2 hρ_ne
  let g : (Fin n → ℝ) → ℝ := fun y => gradient' f y i
  have hg_smooth : ContDiff ℝ 2 g := by
    have hf_c3 : ContDiff ℝ 3 f := hf_smooth
    have hfderiv_c2 : ContDiff ℝ 2 (fderiv ℝ f) := hf_c3.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have h_apply_c2 : ContDiff ℝ 2 (fun y => fderiv ℝ f y (Pi.single i 1)) :=
      hfderiv_c2.clm_apply contDiff_const
    have hf_diff : Differentiable ℝ f := hf_c3.differentiable (by decide)
    have hg_eq : g = fun y => fderiv ℝ f y (Pi.single i 1) := by
      ext y; exact gradient_eq_fderiv i (hf_diff y)
    rw [hg_eq]; exact h_apply_c2
  have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C_grad, m_grad, hC_grad, hm_grad, fun y => h_grad_bound i y⟩
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C_hess, m_hess, hC_hess, hm_hess, fun j y => h_hess_bound i j y⟩
  have h_grad_Ptg : gradient' (ornsteinUhlenbeck' n t g) x i =
                    ρ * ∫ z, gradient' g (Y z) i ∂γn := by
    convert gradient_ornsteinUhlenbeck_poly g t x ht hg_smooth hg_growth hg_grad_growth i using 2
  -- The gradient formula `∂ᵢ(P_t f) = ρ · P_t(∂ᵢf)`
  have h_grad_Ptf_eq : ∀ y, gradient' (ornsteinUhlenbeck' n t f) y i = ρ * ornsteinUhlenbeck' n t g y := fun y => by
    have h23 : (2 : WithTop ℕ∞) ≤ 3 := by
      -- `decide` can get stuck if it picks a noncomputable `Decidable` instance.
      norm_num
    have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le h23
    have hf_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m) :=
      ⟨C_grad, m_grad, hC_grad, hm_grad, h_grad_bound⟩
    have h_key := gradient_ornsteinUhlenbeck_poly f t y ht hf_c2 hf_growth hf_grad_growth' i
    simp only [ρ]
    convert h_key using 2
    unfold ornsteinUhlenbeck' gaussianNoiseOp
    simp only [g]
    congr 1; ext z; congr 1; ext j
    have h_exp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [sq, ← Real.exp_add]; ring_nf
    simp only [h_exp]
  have hPtg_diff_at : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) x :=
    ornsteinUhlenbeck'_differentiable g t x ht hg_smooth hg_growth hg_grad_growth
  have h_grad_prod : gradient' (fun y => ρ * ornsteinUhlenbeck' n t g y) x =
                     ρ • gradient' (ornsteinUhlenbeck' n t g) x :=
    gradient_const_smul' ρ hPtg_diff_at
  have h_key : gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i =
               ρ^2 * ∫ z, gradient' g (Y z) i ∂γn := by
    have h_fun_eq : (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) =
                    fun y => ρ * ornsteinUhlenbeck' n t g y := by
      ext y; exact h_grad_Ptf_eq y
    calc gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i
        = gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x i := rfl
      _ = gradient' (fun y => ρ * ornsteinUhlenbeck' n t g y) x i := by rw [h_fun_eq]
      _ = (ρ • gradient' (ornsteinUhlenbeck' n t g) x) i := by rw [h_grad_prod]
      _ = ρ * gradient' (ornsteinUhlenbeck' n t g) x i := by simp [Pi.smul_apply, smul_eq_mul]
      _ = ρ * (ρ * ∫ z, gradient' g (Y z) i ∂γn) := by rw [h_grad_Ptg]
      _ = ρ^2 * ∫ z, gradient' g (Y z) i ∂γn := by ring
  calc ∫ z, gradient' (gradient' f · i) (Y z) i ∂γn
      = ∫ z, gradient' g (Y z) i ∂γn := rfl
    _ = (1/ρ^2) * (ρ^2 * ∫ z, gradient' g (Y z) i ∂γn) := by field_simp [hρsq_ne]
    _ = (1/ρ^2) * gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := by rw [h_key]

/-- The O-U semigroup is differentiable in time: for `t > 0` and a `C²` function `f` such that
`f` and its gradient grow at most polynomially, `s ↦ P_s f(x)` is differentiable at `t`. -/
lemma ornsteinUhlenbeck'_differentiableAt {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hf_c2 : ContDiff ℝ 2 f)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖^m)) :
    DifferentiableAt ℝ (fun s => ornsteinUhlenbeck' n s f x) t := by
  obtain ⟨C_f, m_f, hC_f, hm_f, hf_bd⟩ := hf_growth
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, hf_grad_bd⟩ := hf_grad_growth
  let ρ : ℝ → ℝ := fun s => Real.exp (-s)
  let σ : ℝ → ℝ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let Y : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun s z j => ρ s * x j + σ s * z j
  let F : ℝ → (Fin n → ℝ) → ℝ := fun s z => f (Y s z)
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun s z =>
    ∑ j : Fin n, gradient' f (Y s z) j * (deriv ρ s * x j + deriv σ s * z j)
  -- Equality: ornsteinUhlenbeck' n s f x = ∫ F s z dγ
  -- `ornsteinUhlenbeck'` uses the noise scale `√(1 - ρ²) = √(1 - e^{-2s}) = σ(s)`
  have h_ou_eq : ∀ s, 0 < s → ornsteinUhlenbeck' n s f x = ∫ z, F s z ∂γn := fun s hs => by
    simp only [ornsteinUhlenbeck', gaussianNoiseOp, F, Y, ρ, σ]
    congr 1
    funext z
    congr 1
    funext j
    congr 2
    -- √(1 - e^{-s}²) = √(1 - e^{-2s}) since e^{-s}² = e^{-2s}
    congr 1
    have : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; ring_nf
    linarith
  have hσ_pos : 0 < σ t := σ_pos_of_pos t ht
  have hσ_half_pos : 0 < σ (t / 2) := σ_pos_of_pos (t / 2) (by linarith)
  -- Differentiate under the integral (`hasDerivAt_gaussianIntegral_of_polynomial_growth`, `ε = t/2`)
  have hε : 0 < t / 2 := by linarith
  have hF_cont : ∀ s, Continuous (fun z => F s z) := fun s => by
    simp only [F, Y]
    apply hf_c2.continuous.comp
    apply continuous_pi fun j => ?_
    exact (continuous_const.add (continuous_const.mul (continuous_apply j)))
  -- Integrability of `F t`, from the polynomial growth bound
  let C_int : ℝ := 2 * C_f * (4:ℝ)^m_f * (1 + ‖x‖)^m_f
  have hF_int : Integrable (fun z => F t z) γn := by
    -- F t z = f (Y t z) has polynomial growth in z since f has polynomial growth
    -- and ‖Y t z‖ ≤ K(1 + ‖z‖) where K ≤ 2(1 + ‖x‖)
    apply MeasureTheory.Integrable.mono' (polynomial_times_gaussian_integrable C_int m_f hm_f)
    · exact (hF_cont t).aestronglyMeasurable
    · filter_upwards with z
      simp only [F, C_int]
      have h1 : ‖f (Y t z)‖ ≤ C_f * (1 + ‖Y t z‖ ^ m_f) := hf_bd (Y t z)
      have hY_eq : Y t z = ρ t • x + σ t • z := by
        funext j; simp only [Y, ρ, σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hY_norm : ‖Y t z‖ ≤ ou_growth_constant (ρ t) (σ t) x * (1 + ‖z‖) := by
        rw [hY_eq]; exact ou_path_norm_bound (ρ t) (σ t) x z
      have hK_ge : 1 ≤ ou_growth_constant (ρ t) (σ t) x := ou_growth_constant_ge_one (ρ t) (σ t) x
      have hK_le : ou_growth_constant (ρ t) (σ t) x ≤ 2 * (1 + ‖x‖) :=
        ou_growth_constant_bound t ht x
      have h2 : 1 + ‖Y t z‖ ^ m_f ≤ 2 * (2 * ou_growth_constant (ρ t) (σ t) x) ^ m_f *
          (1 + ‖z‖ ^ m_f) :=
        one_add_rpow_norm_le_of_norm_le_mul_one_add (Y t z) z _ _ hK_ge hm_f hY_norm
      have h3 : (2 * ou_growth_constant (ρ t) (σ t) x) ^ m_f ≤ (4 * (1 + ‖x‖)) ^ m_f := by
        apply Real.rpow_le_rpow (by positivity) _ hm_f
        calc 2 * ou_growth_constant (ρ t) (σ t) x ≤ 2 * (2 * (1 + ‖x‖)) := by linarith
          _ = 4 * (1 + ‖x‖) := by ring
      have h4 : (4 * (1 + ‖x‖)) ^ m_f = (4 : ℝ) ^ m_f * (1 + ‖x‖) ^ m_f := by
        apply Real.mul_rpow (by norm_num) (by linarith [norm_nonneg x])
      calc ‖f (Y t z)‖ ≤ C_f * (1 + ‖Y t z‖ ^ m_f) := h1
        _ ≤ C_f * (2 * (2 * ou_growth_constant (ρ t) (σ t) x) ^ m_f * (1 + ‖z‖ ^ m_f)) := by
            apply mul_le_mul_of_nonneg_left h2 (le_of_lt hC_f)
        _ ≤ C_f * (2 * ((4 : ℝ) ^ m_f * (1 + ‖x‖) ^ m_f) * (1 + ‖z‖ ^ m_f)) := by
            gcongr; exact h3.trans (le_of_eq h4)
        _ = 2 * C_f * (4 : ℝ) ^ m_f * (1 + ‖x‖) ^ m_f * (1 + ‖z‖ ^ m_f) := by ring
  have hF'_cont : Continuous (fun z => F' t z) := by
    simp only [F']
    apply continuous_finsetSum
    intro j _
    have hY_cont : Continuous (fun z => Y t z) := continuous_pi fun k =>
      (continuous_const.add (continuous_const.mul (continuous_apply k)))
    have hgrad_cont : ∀ k, Continuous (fun y => gradient' f y k) := fun k =>
      continuous_gradient' f hf_c2 k
    have hgradY_cont : Continuous (fun z => gradient' f (Y t z) j) :=
      (hgrad_cont j).comp hY_cont
    have hcoeff_cont : Continuous (fun z : Fin n → ℝ => deriv ρ t * x j + deriv σ t * z j) :=
      continuous_const.add (continuous_const.mul (continuous_apply j))
    exact hgradY_cont.mul hcoeff_cont
  -- Bound on F' - polynomial growth
  -- F' s z = ∑ j gradient' f (Y s z) j * (deriv ρ s * x j + deriv σ s * z j)
  -- Growth: gradient' ~ (1 + ‖Y‖^m) ~ ‖z‖^m, coefficient ~ ‖z‖, so total ~ ‖z‖^{m+1}
  -- For s ∈ ball(t, t/2), deriv σ s is bounded by a constant depending on t
  let D_σ : ℝ := 1 / Real.sqrt (1 - Real.exp (-t))  -- bound on |deriv σ s| for s ≥ t/2
  let C_bound := C_grad * Fintype.card (Fin n) * (1 + D_σ) * (2^(m_grad+1)) *
      (1 + (2 * ‖x‖ + 2)^(m_grad+1))
  have h_bound : ∀ z, ∀ s ∈ Metric.ball t (t / 2), ‖F' s z‖ ≤
      C_bound * (1 + ‖z‖^(m_grad + 1)) := by
    intro z s hs
    simp only [F']
    have hs_pos : 0 < s := by
      simp only [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hs
      have h_abs : |s - t| < t / 2 := hs
      rw [abs_sub_lt_iff] at h_abs; linarith
    have hs_ge_half : t / 2 ≤ s := by
      simp only [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hs
      have h_abs : |s - t| < t / 2 := hs
      rw [abs_sub_lt_iff] at h_abs; linarith
    have h_deriv_σ_bd : |deriv σ s| ≤ D_σ := by
      have h := abs_deriv_sigma_le s (t / 2) (by linarith : 0 < t / 2) hs_ge_half
      simp only [σ, D_σ]
      calc |deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) s|
          ≤ 1 / Real.sqrt (1 - Real.exp (-2 * (t / 2))) := h
        _ = 1 / Real.sqrt (1 - Real.exp (-t)) := by ring_nf
    have h_deriv_ρ_bd : |deriv ρ s| ≤ 1 := abs_deriv_rho_le_one s hs_pos
    have hY_eq : Y s z = ρ s • x + σ s • z := by
      funext j; simp only [Y, ρ, σ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hY_norm : ‖Y s z‖ ≤ ou_growth_constant (ρ s) (σ s) x * (1 + ‖z‖) := by
      rw [hY_eq]; exact ou_path_norm_bound (ρ s) (σ s) x z
    have hK_ge : 1 ≤ ou_growth_constant (ρ s) (σ s) x := ou_growth_constant_ge_one (ρ s) (σ s) x
    have hK_le : ou_growth_constant (ρ s) (σ s) x ≤ 2 * (1 + ‖x‖) :=
      ou_growth_constant_bound s hs_pos x
    have hD_pos : 0 ≤ D_σ := by
      simp only [D_σ]
      apply div_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have h1D_pos : 0 ≤ 1 + D_σ := by linarith
    calc ‖∑ j : Fin n, gradient' f (Y s z) j * (deriv ρ s * x j + deriv σ s * z j)‖
        ≤ ∑ j : Fin n, ‖gradient' f (Y s z) j * (deriv ρ s * x j + deriv σ s * z j)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j : Fin n, |gradient' f (Y s z) j| * |deriv ρ s * x j + deriv σ s * z j| := by
            apply Finset.sum_le_sum; intro j _
            rw [Real.norm_eq_abs, abs_mul]
      _ ≤ ∑ j : Fin n, (C_grad * (1 + ‖Y s z‖^m_grad)) *
              (|deriv ρ s| * |x j| + |deriv σ s| * |z j|) := by
            apply Finset.sum_le_sum; intro j _
            apply mul_le_mul
            · have := hf_grad_bd j (Y s z); rwa [Real.norm_eq_abs] at this
            · calc |deriv ρ s * x j + deriv σ s * z j|
                  ≤ |deriv ρ s * x j| + |deriv σ s * z j| := by
                      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
                      exact norm_add_le _ _
                _ = |deriv ρ s| * |x j| + |deriv σ s| * |z j| := by rw [abs_mul, abs_mul]
            · exact abs_nonneg _
            · apply mul_nonneg (le_of_lt hC_grad)
              apply add_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ ∑ j : Fin n, (C_grad * (1 + ‖Y s z‖^m_grad)) * ((1 + D_σ) * (|x j| + |z j|)) := by
            apply Finset.sum_le_sum; intro j _
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            calc |deriv ρ s| * |x j| + |deriv σ s| * |z j|
                ≤ 1 * |x j| + D_σ * |z j| := by
                    apply add_le_add
                    · exact mul_le_mul_of_nonneg_right h_deriv_ρ_bd (abs_nonneg _)
                    · exact mul_le_mul_of_nonneg_right h_deriv_σ_bd (abs_nonneg _)
              _ ≤ (1 + D_σ) * |x j| + (1 + D_σ) * |z j| := by
                    apply add_le_add
                    · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
                      linarith [hD_pos]
                    · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _); linarith [hD_pos]
              _ = (1 + D_σ) * (|x j| + |z j|) := by ring
      _ ≤ ∑ _j : Fin n, (C_grad * (1 + ‖Y s z‖^m_grad)) * ((1 + D_σ) * (‖x‖ + ‖z‖)) := by
            apply Finset.sum_le_sum; intro j _
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ h1D_pos
            apply add_le_add (norm_le_pi_norm x j) (norm_le_pi_norm z j)
      _ = Fintype.card (Fin n) * C_grad * (1 + D_σ) * (1 + ‖Y s z‖^m_grad) * (‖x‖ + ‖z‖) := by
            rw [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ C_bound * (1 + ‖z‖^(m_grad + 1)) := by
            -- The bound combines:
            -- 1. one_add_rpow_norm_le_of_norm_le_mul_one_add gives (1+‖Y‖^m) ≤ 2*(2K)^m*(1+‖z‖^m)
            -- 2. poly_growth_mul_linear_bound gives (1+‖z‖^m)*(‖x‖+‖z‖) ≤ 2(1+‖x‖)(1+‖z‖^{m+1})
            -- 3. K ≤ 2(1+‖x‖) gives (2K)^m ≤ (4(1+‖x‖))^m = 4^m*(1+‖x‖)^m
            -- 4. Combining: n*C*(1+D)*(1+‖Y‖^m)*(‖x‖+‖z‖) ≤ n*C*(1+D)*4^{m+1}*(1+‖x‖)^{m+1}*(1+‖z‖^{m+1})
            -- 5. Finally 4^{m+1}*(1+‖x‖)^{m+1} ≤ 2^{m+1}*(2‖x‖+2)^{m+1} ≤ 2^{m+1}*(1+(2‖x‖+2)^{m+1})
            simp only [C_bound]
            have h_Y_poly : 1 + ‖Y s z‖^m_grad ≤ 2 * (2 * ou_growth_constant (ρ s) (σ s) x)^m_grad *
                (1 + ‖z‖^m_grad) :=
              one_add_rpow_norm_le_of_norm_le_mul_one_add (Y s z) z _ _ hK_ge hm_grad hY_norm
            have h_linear : (1 + ‖z‖^m_grad) * (‖x‖ + ‖z‖) ≤ 2 * (1 + ‖x‖) * (1 + ‖z‖^(m_grad+1)) :=
              poly_growth_mul_linear_bound ‖x‖ (norm_nonneg _) m_grad hm_grad z
            have h_K_bound : (2 * ou_growth_constant (ρ s) (σ s) x)^m_grad ≤ (4 * (1 + ‖x‖))^m_grad := by
              apply Real.rpow_le_rpow (by positivity) _ hm_grad
              nlinarith [hK_le]
            have h_4_split : (4 * (1 + ‖x‖))^m_grad = 4^m_grad * (1 + ‖x‖)^m_grad :=
              Real.mul_rpow (by norm_num) (by linarith [norm_nonneg x])
            have key : (1 + ‖Y s z‖^m_grad) * (‖x‖ + ‖z‖) ≤
                4 * 4^m_grad * (1 + ‖x‖)^(m_grad+1) * (1 + ‖z‖^(m_grad+1)) := by
              calc (1 + ‖Y s z‖^m_grad) * (‖x‖ + ‖z‖)
                  ≤ (2 * (2 * ou_growth_constant (ρ s) (σ s) x)^m_grad * (1 + ‖z‖^m_grad)) *
                      (‖x‖ + ‖z‖) := by nlinarith [h_Y_poly, norm_nonneg x, norm_nonneg z]
                _ = 2 * (2 * ou_growth_constant (ρ s) (σ s) x)^m_grad *
                      ((1 + ‖z‖^m_grad) * (‖x‖ + ‖z‖)) := by ring
                _ ≤ 2 * (2 * ou_growth_constant (ρ s) (σ s) x)^m_grad *
                      (2 * (1 + ‖x‖) * (1 + ‖z‖^(m_grad+1))) := by
                    have h_2K_pos : 0 ≤ 2 * ou_growth_constant (ρ s) (σ s) x := by positivity
                    have h_rpow_pos := Real.rpow_nonneg h_2K_pos m_grad
                    have h_x_term : 0 ≤ 2 * (1 + ‖x‖) := by linarith [norm_nonneg x]
                    have h_z_term : 0 ≤ 1 + ‖z‖^(m_grad+1) := by
                      linarith [Real.rpow_nonneg (norm_nonneg z) (m_grad+1)]
                    gcongr
                _ ≤ 2 * (4^m_grad * (1 + ‖x‖)^m_grad) *
                      (2 * (1 + ‖x‖) * (1 + ‖z‖^(m_grad+1))) := by
                    have h_bound' : (2 * ou_growth_constant (ρ s) (σ s) x)^m_grad ≤
                        4^m_grad * (1 + ‖x‖)^m_grad := h_K_bound.trans (le_of_eq h_4_split)
                    have h_z_pos : 0 ≤ 1 + ‖z‖^(m_grad+1) := by
                      linarith [Real.rpow_nonneg (norm_nonneg z) (m_grad+1)]
                    have h_x_pos : 0 ≤ 2 * (1 + ‖x‖) := by linarith [norm_nonneg x]
                    have h_combined : 0 ≤ 2 * (1 + ‖x‖) * (1 + ‖z‖^(m_grad+1)) := by positivity
                    gcongr
                _ = 4 * 4^m_grad * (1 + ‖x‖)^(m_grad+1) * (1 + ‖z‖^(m_grad+1)) := by
                    exact ou_poly_growth_calc_step x m_grad _
            have h_coef_pos : 0 ≤ ↑(Fintype.card (Fin n)) * C_grad * (1 + D_σ) := by
              apply mul_nonneg (mul_nonneg _ (le_of_lt hC_grad)) h1D_pos
              exact Nat.cast_nonneg _
            calc ↑(Fintype.card (Fin n)) * C_grad * (1 + D_σ) * (1 + ‖Y s z‖^m_grad) * (‖x‖ + ‖z‖)
                = ↑(Fintype.card (Fin n)) * C_grad * (1 + D_σ) *
                    ((1 + ‖Y s z‖^m_grad) * (‖x‖ + ‖z‖)) := by ring
                _ ≤ ↑(Fintype.card (Fin n)) * C_grad * (1 + D_σ) *
                    (4 * 4^m_grad * (1 + ‖x‖)^(m_grad+1) * (1 + ‖z‖^(m_grad+1))) := by
                  gcongr
                _ ≤ C_grad * ↑(Fintype.card (Fin n)) * (1 + D_σ) * 2^(m_grad+1) *
                    (1 + (2 * ‖x‖ + 2)^(m_grad+1)) * (1 + ‖z‖^(m_grad+1)) := by
                  -- `four_four_pow_norm_eq`: 4 * 4^m * (1+‖x‖)^{m+1} = 2^{m+1} * (2‖x‖+2)^{m+1}
                  have h_4_eq : 4 * 4^m_grad * (1 + ‖x‖)^(m_grad+1) =
                      2^(m_grad+1) * (2 * ‖x‖ + 2)^(m_grad+1) := four_four_pow_norm_eq x m_grad
                  have h_le : 2^(m_grad+1) * (2 * ‖x‖ + 2)^(m_grad+1) ≤
                      2^(m_grad+1) * (1 + (2 * ‖x‖ + 2)^(m_grad+1)) :=
                    two_pow_le_with_one x m_grad hm_grad
                  have h_z_pos : 0 ≤ 1 + ‖z‖^(m_grad+1) := by
                    linarith [Real.rpow_nonneg (norm_nonneg z) (m_grad+1)]
                  have h_nCD_pos : 0 ≤ ↑(Fintype.card (Fin n)) * C_grad * (1 + D_σ) := by
                    apply mul_nonneg (mul_nonneg _ (le_of_lt hC_grad)) h1D_pos
                    exact Nat.cast_nonneg _
                  calc ↑(Fintype.card (Fin n)) * C_grad * (1 + D_σ) *
                        (4 * 4^m_grad * (1 + ‖x‖)^(m_grad+1) * (1 + ‖z‖^(m_grad+1)))
                      = ↑(Fintype.card (Fin n)) * C_grad * (1 + D_σ) *
                        (2^(m_grad+1) * (2 * ‖x‖ + 2)^(m_grad+1) * (1 + ‖z‖^(m_grad+1))) := by
                          rw [h_4_eq]
                    _ ≤ ↑(Fintype.card (Fin n)) * C_grad * (1 + D_σ) *
                        (2^(m_grad+1) * (1 + (2 * ‖x‖ + 2)^(m_grad+1)) * (1 + ‖z‖^(m_grad+1))) := by
                          apply mul_le_mul_of_nonneg_left _ h_nCD_pos
                          apply mul_le_mul_of_nonneg_right h_le h_z_pos
                    _ = C_grad * ↑(Fintype.card (Fin n)) * (1 + D_σ) * 2^(m_grad+1) *
                        (1 + (2 * ‖x‖ + 2)^(m_grad+1)) * (1 + ‖z‖^(m_grad+1)) := by ring
                _ = C_bound * (1 + ‖z‖^(m_grad+1)) := by simp only [C_bound]
  -- The derivative of `s ↦ F s z`
  have h_diff : ∀ z, ∀ s ∈ Metric.ball t (t / 2), HasDerivAt (fun r => F r z) (F' s z) s := by
    intro z s hs
    have hs_pos : 0 < s := by
      simp only [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hs
      have h_abs : |s - t| < t / 2 := hs
      rw [abs_sub_lt_iff] at h_abs
      linarith
    let Path : ℝ → Fin n → ℝ := fun r => Y r z
    -- Derivative of Y s z j with respect to s is (-e^{-s}) * x j + (e^{-2s}/σ(s)) * z j
    have hPath_deriv : HasDerivAt Path
        (fun j => (-Real.exp (-s)) * x j +
          (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * z j) s := by
      rw [hasDerivAt_pi]
      intro j
      have h_rho := hasDerivAt_rho s
      have h_sigma := hasDerivAt_sigma s hs_pos
      have h1 : HasDerivAt (fun r => ρ r * x j) (-Real.exp (-s) * x j) s :=
        h_rho.mul_const (x j)
      have h2 : HasDerivAt (fun r => σ r * z j)
          ((Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * z j) s := by
        have := h_sigma.mul_const (z j)
        simp only [σ] at this ⊢
        convert this using 2
      have h3 := h1.add h2
      simp only [Path, Y, ρ, σ] at h3 ⊢
      convert h3 using 1
    have hf_diff : DifferentiableAt ℝ f (Path s) :=
      hf_c2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) (Path s)
    have h_chain := hf_diff.hasFDerivAt.comp_hasDerivAt s hPath_deriv
    -- The derivative is fderiv ℝ f (Path s) (Path'_s) = ∑ j, gradient' f (Y s z) j * Path'_s j
    have h_deriv_eq : deriv ρ s = -Real.exp (-s) := by
      have := (hasDerivAt_rho s).deriv
      simp only [ρ] at this ⊢; exact this
    have h_deriv_eq' : deriv σ s = Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s)) := by
      have := (hasDerivAt_sigma s hs_pos).deriv
      simp only [σ] at this ⊢; exact this
    -- Decompose v into basis: v = ∑ j, v j • Pi.single j 1
    -- Then fderiv f y v = ∑ j, v j * fderiv f y (Pi.single j 1) = ∑ j, v j * gradient' f y j
    let v : Fin n → ℝ := fun j => (-Real.exp (-s)) * x j +
        (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * z j
    have h_fderiv : fderiv ℝ f (Path s) v =
        ∑ j : Fin n, gradient' f (Y s z) j * v j := by
      have hPath_eq : Path s = Y s z := rfl
      rw [hPath_eq]
      have h_decomp : v = ∑ j : Fin n, v j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
        ext k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single k]
        · simp only [Pi.single_eq_same, mul_one]
        · intro j _ hjk; simp [hjk.symm]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      conv_lhs => rw [h_decomp, map_sum]
      congr 1; ext j
      rw [ContinuousLinearMap.map_smul, smul_eq_mul]
      rw [gradient_eq_fderiv j hf_diff, mul_comm]
    have hF'_eq : F' s z = ∑ j : Fin n, gradient' f (Y s z) j * (deriv ρ s * x j + deriv σ s * z j) :=
      rfl
    simp only [v] at h_fderiv
    have h_chain_v : HasDerivAt (fun r => f (Y r z)) (fderiv ℝ f (Path s) v) s := by
      change HasDerivAt (f ∘ fun r => Y r z) (fderiv ℝ f (Path s) v) s
      exact h_chain
    have h_deriv_target : fderiv ℝ f (Path s) v = F' s z := by
      rw [h_fderiv, hF'_eq, h_deriv_eq, h_deriv_eq']
    change HasDerivAt (fun r => f (Y r z)) (F' s z) s
    exact h_chain_v.congr_deriv h_deriv_target
  -- Leibniz rule: `s ↦ ∫ F s z ∂γn` is differentiable at `t`
  have hm_grad1_nn : 0 ≤ m_grad + 1 := by linarith
  have h_int_diff : DifferentiableAt ℝ (fun s => ∫ z, F s z ∂γn) t :=
    (hasDerivAt_gaussianIntegral_of_polynomial_growth F F' t (t / 2)
      C_bound (m_grad + 1)
      hε hm_grad1_nn hF_cont hF_int hF'_cont
      (fun z s hs => h_bound z s hs) h_diff).differentiableAt
  have h_eq_eventuallyEq : (fun s => ornsteinUhlenbeck' n s f x) =ᶠ[nhds t] (fun s => ∫ z, F s z ∂γn) := by
    filter_upwards [Metric.ball_mem_nhds t hε] with s hs
    have hs_pos : 0 < s := by
      simp only [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hs
      have : |s - t| < t / 2 := hs
      rw [abs_sub_lt_iff] at this
      linarith
    rw [h_ou_eq s hs_pos]
  exact h_int_diff.congr_of_eventuallyEq h_eq_eventuallyEq

/-- The derivative of `σ(s) = √(1 - e^{-2s})` at positive time `t` is `e^{-2t} / σ(t)`. -/
lemma deriv_sqrt_one_minus_exp_neg_two (t : ℝ) (ht : 0 < t) :
    deriv (fun s => Real.sqrt (1 - Real.exp (-2 * s))) t =
    Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)) := by
  have h_pos : 0 < 1 - Real.exp (-2 * t) := by
    have : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)
    linarith
  -- Derivative of inner function: d/ds (1 - e^{-2s}) = 2 e^{-2s}
  have h_inner : HasDerivAt (fun s => 1 - Real.exp (-2 * s)) (2 * Real.exp (-2 * t)) t := by
    have h_exp : HasDerivAt (fun s => Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
      have h_exp_at := Real.hasDerivAt_exp ((-2 : ℝ) * t)
      have h_arg : HasDerivAt (fun s : ℝ => (-2 : ℝ) * s) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2)
      have h_comp := h_exp_at.comp t h_arg
      change HasDerivAt (Real.exp ∘ HMul.hMul (-2 : ℝ)) (-2 * Real.exp (-2 * t)) t
      exact h_comp.congr_deriv (by ring)
    have h_one : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun s => Real.exp (-2 * s))
      (2 * Real.exp (-2 * t)) t
    simpa [sub_eq_add_neg, mul_comm] using h_one.sub h_exp
  -- Chain rule: d/ds √(g(s)) = g'(s) / (2√(g(s)))
  have h_sqrt := Real.hasDerivAt_sqrt (ne_of_gt h_pos)
  have h_chain := h_sqrt.comp t h_inner
  have h_deriv : deriv (fun s => Real.sqrt (1 - Real.exp (-2 * s))) t =
      1 / (2 * Real.sqrt (1 - Real.exp (-2 * t))) * (2 * Real.exp (-2 * t)) :=
    h_chain.deriv
  rw [h_deriv]
  have h_sqrt_ne : Real.sqrt (1 - Real.exp (-2 * t)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr h_pos)
  field_simp

/-- For s in a ball around t > 0, the O-U transform Y_s(z) = ρs·x + σs·z has norm ≤ 2‖x‖ + 2‖z‖. -/
lemma ou_transform_norm_bound {n : ℕ} (t : ℝ) (ht : 0 < t) (xc : Fin n → ℝ) :
    let ρ := fun s => Real.exp (-s)
    let σ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
    let Y := fun s (z : Fin n → ℝ) (j : Fin n) => ρ s * xc j + σ s * z j
    ∀ s (z : Fin n → ℝ), s ∈ Metric.ball t (t/2) → ‖Y s z‖ ≤ 2 * ‖xc‖ + 2 * ‖z‖ := by
  intro ρ σ Y s z hs
  have hs_pos : 0 < s := by
    have : |s - t| < t / 2 := Metric.mem_ball.mp hs
    have : -(t/2) < s - t := neg_lt_of_abs_lt this
    linarith
  have h_ρ_bound : |ρ s| ≤ 1 := by
    simp only [ρ, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)
  have h_σ_bound : |σ s| ≤ 1 := by
    simp only [σ, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - Real.exp (-2 * s)) ≤ Real.sqrt 1 := by
          apply Real.sqrt_le_sqrt
          have : 0 < Real.exp (-2 * s) := Real.exp_pos _
          linarith
      _ = 1 := Real.sqrt_one
  have h_smul_xc : (fun j => ρ s * xc j) = ρ s • xc := rfl
  have h_smul_z : (fun j => σ s * z j) = σ s • z := rfl
  calc ‖Y s z‖ = ‖fun j => ρ s * xc j + σ s * z j‖ := rfl
    _ ≤ ‖fun j => ρ s * xc j‖ + ‖fun j => σ s * z j‖ := norm_add_le _ _
    _ = ‖ρ s • xc‖ + ‖σ s • z‖ := by rw [h_smul_xc, h_smul_z]
    _ = ‖ρ s‖ * ‖xc‖ + ‖σ s‖ * ‖z‖ := by rw [norm_smul, norm_smul]
    _ = |ρ s| * ‖xc‖ + |σ s| * ‖z‖ := by simp only [Real.norm_eq_abs]
    _ ≤ 1 * ‖xc‖ + 1 * ‖z‖ := by gcongr
    _ ≤ 2 * ‖xc‖ + 2 * ‖z‖ := by
        have hxc_nn : 0 ≤ ‖xc‖ := norm_nonneg _
        have hz_nn : 0 ≤ ‖z‖ := norm_nonneg _
        linarith

/-- For `s` in the ball of radius `t/2` around `t > 0`, `|ρ'(s)| ≤ 1` where `ρ s = e^{-s}`. -/
lemma abs_deriv_rho_le_one_in_ball (t : ℝ) (ht : 0 < t) :
    let ρ := fun s => Real.exp (-s)
    ∀ s, s ∈ Metric.ball t (t/2) → |deriv ρ s| ≤ 1 := by
  intro ρ s hs
  have hs_pos : 0 < s := by
    have h := Metric.mem_ball.mp hs
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have h : deriv ρ s = -ρ s := by
    have hd : HasDerivAt ρ (-ρ s) s := by
      simp only [ρ]
      have := Real.hasDerivAt_exp (-s) |>.comp s (hasDerivAt_neg s)
      simp at this; exact this
    exact hd.deriv
  rw [h]
  simp only [ρ, abs_neg, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (by linarith : -s ≤ 0)

/-- For s in a ball around t > 0, |deriv σ s| ≤ 2/σ(t/2). -/
lemma abs_deriv_sigma_le_in_ball (t : ℝ) (ht : 0 < t) :
    let σ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
    ∀ s, s ∈ Metric.ball t (t/2) → |deriv σ s| ≤ 2 / σ (t/2) := by
  intro σ s hs
  have hs_pos : 0 < s := by
    have h := Metric.mem_ball.mp hs
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hs_lower : t / 2 < s := by
    have : |s - t| < t / 2 := Metric.mem_ball.mp hs
    have : -(t/2) < s - t := neg_lt_of_abs_lt this
    linarith
  have hσ_s_pos : 0 < σ s := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -2 * s < 0)
    linarith
  have hσ_half_pos : 0 < σ (t / 2) := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have : Real.exp (-2 * (t/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -2 * (t/2) < 0)
    linarith
  have hσ_mono : σ (t / 2) ≤ σ s := by
    simp only [σ]
    apply Real.sqrt_le_sqrt
    have h1 : Real.exp (-2 * s) ≤ Real.exp (-2 * (t/2)) := by
      apply Real.exp_le_exp_of_le
      linarith
    linarith
  have h_deriv_σ : deriv σ s = Real.exp (-2 * s) / σ s := by
    simp only [σ]
    have h_pos : 0 < 1 - Real.exp (-2 * s) := by
      have : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -2 * s < 0)
      linarith
    have h := Real.hasDerivAt_sqrt (ne_of_gt h_pos)
    have h_inner : HasDerivAt (fun r => 1 - Real.exp (-2 * r)) (Real.exp (-2 * s) * 2) s := by
      have h_exp : HasDerivAt (fun r => Real.exp (-2 * r)) (-2 * Real.exp (-2 * s)) s := by
        have := Real.hasDerivAt_exp (-2 * s)
        have h_lin : HasDerivAt (fun r => -2 * r) (-2) s := by
          simpa using (hasDerivAt_id s).const_mul (-2)
        have h_comp := this.comp s h_lin
        change HasDerivAt (Real.exp ∘ HMul.hMul (-2 : ℝ)) (-2 * Real.exp (-2 * s)) s
        exact h_comp.congr_deriv (by ring)
      have h_const : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s 1
      change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun r => Real.exp (-2 * r))
        (Real.exp (-2 * s) * 2) s
      simpa [sub_eq_add_neg, mul_comm] using h_const.sub h_exp
    have h_chain := h.comp s h_inner
    have h_fn_eq : (fun s => Real.sqrt (1 - Real.exp (-2 * s))) =
        (fun x => Real.sqrt x) ∘ (fun r => 1 - Real.exp (-2 * r)) := rfl
    rw [h_fn_eq, h_chain.deriv]
    field_simp
  rw [h_deriv_σ]
  have h_exp_bound : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  calc |Real.exp (-2 * s) / σ s|
      = Real.exp (-2 * s) / σ s := abs_of_pos (div_pos (Real.exp_pos _) hσ_s_pos)
    _ ≤ 1 / σ s := by gcongr
    _ ≤ 1 / σ (t / 2) := by gcongr
    _ ≤ 2 / σ (t / 2) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hσ_half_pos)
        norm_num

/-- The O-U integral expressed as an integral of a composition. -/
lemma ornsteinUhlenbeck'_as_gaussian_integral {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t : ℝ) (xc : Fin n → ℝ) :
    let ρ := fun s => Real.exp (-s)
    let σ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y := fun s z (j : Fin n) => ρ s * xc j + σ s * z j
    let F := fun s z => g (Y s z)
    ornsteinUhlenbeck' n t g xc = ∫ z, F t z ∂γn := by
  intro ρ σ γn Y F
  simp only [ornsteinUhlenbeck', gaussianNoiseOp, F, Y, ρ, σ]
  congr 1
  ext z
  congr 1
  ext j
  congr 2
  congr 1
  rw [sq, ← Real.exp_add]
  ring_nf

/-- Continuity of the O-U integrand in z. -/
lemma ou_integrand_continuous {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg_cont : Continuous g)
    (ρ σ : ℝ) (xc : Fin n → ℝ) :
    Continuous (fun (z : Fin n → ℝ) => g (fun j => ρ * xc j + σ * z j)) := by
  exact hg_cont.comp (continuous_pi fun j =>
    (continuous_const.add (continuous_const.mul (continuous_apply j))))

/-- Continuity of F(s, ·) for the O-U integrand, parameterized version. -/
lemma ou_integrand_continuous_param {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hg_c2 : ContDiff ℝ 2 g)
    (xc : Fin n → ℝ) :
    let ρ := fun s => Real.exp (-s)
    let σ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
    let Y := fun s (z : Fin n → ℝ) (j : Fin n) => ρ s * xc j + σ s * z j
    let F := fun s (z : Fin n → ℝ) => g (Y s z)
    ∀ s, Continuous (F s ·) := by
  intro ρ σ Y F s
  exact hg_c2.continuous.comp (continuous_pi fun j =>
    (continuous_const.add (continuous_const.mul (continuous_apply j))))

/-- For t > 0, ‖Y t z‖ ≤ ‖xc‖ + ‖z‖ (simplified bound at a single time). -/
lemma ou_transform_norm_bound_simple {n : ℕ} (t : ℝ) (ht : 0 < t) (xc : Fin n → ℝ) :
    let ρ := fun s => Real.exp (-s)
    let σ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
    let Y := fun s (z : Fin n → ℝ) (j : Fin n) => ρ s * xc j + σ s * z j
    ∀ (z : Fin n → ℝ), ‖Y t z‖ ≤ ‖xc‖ + ‖z‖ := by
  intro ρ σ Y z
  have h_ρ : |ρ t| ≤ 1 := by
    simp only [ρ, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
  have h_σ : |σ t| ≤ 1 := by
    simp only [σ, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (1 - Real.exp (-2 * t)) ≤ Real.sqrt 1 := by
          apply Real.sqrt_le_sqrt
          have : 0 < Real.exp (-2 * t) := Real.exp_pos _
          linarith
      _ = 1 := Real.sqrt_one
  have h_smul_xc : (fun j => ρ t * xc j) = ρ t • xc := rfl
  have h_smul_z : (fun j => σ t * z j) = σ t • z := rfl
  calc ‖Y t z‖ = ‖fun j => ρ t * xc j + σ t * z j‖ := rfl
    _ ≤ ‖fun j => ρ t * xc j‖ + ‖fun j => σ t * z j‖ := norm_add_le _ _
    _ = ‖ρ t • xc‖ + ‖σ t • z‖ := by rw [h_smul_xc, h_smul_z]
    _ = ‖ρ t‖ * ‖xc‖ + ‖σ t‖ * ‖z‖ := by rw [norm_smul, norm_smul]
    _ = |ρ t| * ‖xc‖ + |σ t| * ‖z‖ := by simp only [Real.norm_eq_abs]
    _ ≤ 1 * ‖xc‖ + 1 * ‖z‖ := by gcongr
    _ = ‖xc‖ + ‖z‖ := by ring

/-- Continuity of the derivative integrand F'(t, ·) for the Gaussian integral. -/
lemma ou_deriv_integrand_continuous {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg_c2 : ContDiff ℝ 2 g) (ρ σ ρ' σ' : ℝ) (xc : Fin n → ℝ) :
    let Y := fun (z : Fin n → ℝ) (j : Fin n) => ρ * xc j + σ * z j
    Continuous (fun (z : Fin n → ℝ) => ∑ j : Fin n, gradient' g (Y z) j * (ρ' * xc j + σ' * z j)) := by
  intro Y
  apply continuous_finsetSum
  intro j _
  apply Continuous.mul (f := fun z => gradient' g (Y z) j)
    (g := fun z => ρ' * xc j + σ' * z j)
  · have h_grad_cont : Continuous (fun z => gradient' g (Y z) j) := by
      have h_eq : (fun z => gradient' g (Y z) j) =
          (fun y => fderiv ℝ g y (Pi.single j 1)) ∘ Y := by
        ext z
        exact gradient_eq_fderiv j (hg_c2.differentiable (by decide) (Y z))
      rw [h_eq]
      have h_fderiv_cont : Continuous (fun y : Fin n → ℝ => fderiv ℝ g y (Pi.single j (1 : ℝ))) :=
        (hg_c2.continuous_fderiv (by decide)).clm_apply
          (continuous_const (y := (Pi.single j (1 : ℝ) : Fin n → ℝ)))
      have hY : Continuous Y := by
        refine continuous_pi (f := Y) fun k => ?_
        exact (continuous_const (y := ρ * xc k)).add
          ((continuous_const (y := σ)).mul (continuous_apply k))
      exact h_fderiv_cont.comp hY
    exact h_grad_cont
  · exact continuous_const.add (continuous_const.mul (continuous_apply j))

/-- `(2a + 2b)^m ≤ 2^m (a + 1)^m b^m` for `a ≥ 0`, `b ≥ 1` and `m ≥ 0`. -/
lemma ou_power_bound_large_z {m_grad : ℝ} (hm_grad : 0 ≤ m_grad)
    {xc_norm z_norm : ℝ} (hxc_nn : 0 ≤ xc_norm) (hz_nn : 0 ≤ z_norm) (hz_ge_one : 1 ≤ z_norm) :
    (2 * xc_norm + 2 * z_norm) ^ m_grad ≤ 2^m_grad * (xc_norm + 1)^m_grad * z_norm^m_grad := by
  calc (2 * xc_norm + 2 * z_norm)^m_grad
      = (2 * (xc_norm + z_norm))^m_grad := by ring_nf
    _ = 2^m_grad * (xc_norm + z_norm)^m_grad := by
        rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith)]
    _ ≤ 2^m_grad * ((xc_norm + 1) * z_norm)^m_grad := by
        gcongr
        have h1 : xc_norm ≤ xc_norm * z_norm := le_mul_of_one_le_right hxc_nn hz_ge_one
        calc xc_norm + z_norm ≤ xc_norm * z_norm + z_norm := by linarith
          _ = (xc_norm + 1) * z_norm := by ring
    _ = 2^m_grad * ((xc_norm + 1)^m_grad * z_norm^m_grad) := by
        rw [mul_rpow (by linarith : 0 ≤ xc_norm + 1) hz_nn]
    _ = 2^m_grad * (xc_norm + 1)^m_grad * z_norm^m_grad := by ring

/-- `1 ≤ 2^m (a + 1)^m b^m` for `a ≥ 0`, `b ≥ 1` and `m ≥ 0`. -/
lemma ou_power_ge_one {m_grad : ℝ} (hm_grad : 0 ≤ m_grad)
    {xc_norm z_norm : ℝ} (hxc_nn : 0 ≤ xc_norm) (hz_nn : 0 ≤ z_norm) (hz_ge_one : 1 ≤ z_norm) :
    1 ≤ (2 : ℝ)^m_grad * (xc_norm + 1)^m_grad * z_norm^m_grad := by
  calc (1 : ℝ) = 1^m_grad := by rw [one_rpow]
    _ ≤ (2 * (xc_norm + 1) * z_norm)^m_grad := by
        apply rpow_le_rpow (by norm_num) _ hm_grad
        calc (1 : ℝ) ≤ 2 * (xc_norm + 1) := by linarith
          _ ≤ 2 * (xc_norm + 1) * z_norm := by nlinarith
    _ = (2 * (xc_norm + 1))^m_grad * z_norm^m_grad := by
        rw [mul_rpow (by nlinarith : 0 ≤ 2 * (xc_norm + 1)) hz_nn]
    _ = (2^m_grad * (xc_norm + 1)^m_grad) * z_norm^m_grad := by
        rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ xc_norm + 1)]
    _ = 2^m_grad * (xc_norm + 1)^m_grad * z_norm^m_grad := by ring

/-- `1 + (2a + 2)^m ≤ 2^(m+1) (1 + a)^m` for `a ≥ 0` and `m ≥ 0`. -/
lemma ou_power_bound_small_z {m_grad : ℝ} (hm_grad : 0 ≤ m_grad)
    {xc_norm : ℝ} (hxc_nn : 0 ≤ xc_norm) :
    1 + (2 * xc_norm + 2) ^ m_grad ≤ 2 ^ (m_grad + 1) * (1 + xc_norm) ^ m_grad := by
  have h2m : (2 : ℝ) ^ (m_grad + 1) = 2 * 2 ^ m_grad := by
    rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one]; ring
  rw [h2m]
  have h_eq : (2 * xc_norm + 2) ^ m_grad = 2 ^ m_grad * (1 + xc_norm) ^ m_grad := by
    have h1 : 2 * xc_norm + 2 = 2 * (1 + xc_norm) := by ring
    rw [h1, mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ 1 + xc_norm)]
  rw [h_eq]
  -- 1 + 2^m * (1+x)^m ≤ 2 * 2^m * (1+x)^m
  have h1 : 1 ≤ 2 ^ m_grad * (1 + xc_norm) ^ m_grad := by
    have h2 : (1 : ℝ) ≤ 2 * (1 + xc_norm) := by linarith
    calc (1 : ℝ) = 1 ^ m_grad := (one_rpow m_grad).symm
      _ ≤ (2 * (1 + xc_norm)) ^ m_grad := by
          apply rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) h2 hm_grad
      _ = 2 ^ m_grad * (1 + xc_norm) ^ m_grad := by
          rw [mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ 1 + xc_norm)]
  linarith

/-- `z^m · z = z^(m+1)` for `z > 0` (real exponents). -/
lemma ou_z_pow_identity {m_grad : ℝ} {z_norm : ℝ} (hz_pos : 0 < z_norm) :
    z_norm^m_grad * z_norm = z_norm^(m_grad + 1) := by
  have h : z_norm^m_grad * z_norm^(1 : ℝ) = z_norm^(m_grad + 1) := by
    rw [← rpow_add hz_pos]
  simp only [rpow_one] at h
  exact h

/-- `2 · 2^m = 2^(m+1)` for real `m`. -/
lemma ou_two_pow_identity (m_grad : ℝ) : 2 * (2 : ℝ)^m_grad = 2^(m_grad + 1) := by
  rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one]; ring

/-- Polynomial bound for the O-U derivative integrand. For `n > 0`, the explicit constant `C_F'` is
positive and `‖F' s z‖ ≤ C_F' (1 + ‖z‖^(m+1))` for all `z` and all `s` in the ball of radius `t/2`
around `t > 0`, where `F' s z = ∑ⱼ ∂ⱼg(Y_s z) (ρ'(s) xⱼ + σ'(s) zⱼ)` and
`‖∂ⱼg(y)‖ ≤ C (1 + ‖y‖^m)`. -/
lemma ou_deriv_integrand_poly_bound {n : ℕ} (hn : 0 < n) (g : (Fin n → ℝ) → ℝ)
    (C_grad m_grad : ℝ) (hC_grad : 0 < C_grad) (hm_grad : 0 ≤ m_grad)
    (hg_grad_bd : ∀ j y, ‖gradient' g y j‖ ≤ C_grad * (1 + ‖y‖^m_grad))
    (t : ℝ) (ht : 0 < t) (xc : Fin n → ℝ) :
    let ρ := fun s => Real.exp (-s)
    let σ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
    let Y := fun s (z : Fin n → ℝ) (j : Fin n) => ρ s * xc j + σ s * z j
    let F' := fun s (z : Fin n → ℝ) => ∑ j : Fin n, gradient' g (Y s z) j * (deriv ρ s * xc j + deriv σ s * z j)
    let C_F' := (Fintype.card (Fin n) : ℝ) * C_grad * ((2 : ℝ)^(m_grad + 1)) *
        ((1 + ‖xc‖)^m_grad) * (1 + ‖xc‖ + 2 / σ (t/2))
    0 < C_F' ∧ ∀ (z : Fin n → ℝ), ∀ s ∈ Metric.ball t (t/2), ‖F' s z‖ ≤ C_F' * (1 + ‖z‖^(m_grad + 1)) := by
  intro ρ σ Y F' C_F'
  have hσ_half_pos : 0 < σ (t / 2) := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have : Real.exp (-2 * (t/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hn_pos : 0 < n := hn
  have hC_F'_pos : 0 < C_F' := by
    simp only [C_F']
    apply mul_pos; apply mul_pos; apply mul_pos; apply mul_pos
    · simp only [Fintype.card_fin]; exact Nat.cast_pos.mpr hn_pos
    · exact hC_grad
    · exact rpow_pos_of_pos (by norm_num) _
    · exact rpow_pos_of_pos (one_plus_norm_pos xc) _
    · have h1 : 0 ≤ 1 + ‖xc‖ := one_plus_norm_nonneg xc
      have h2 : 0 < 2 / σ (t / 2) := div_pos (by norm_num) hσ_half_pos
      linarith
  refine ⟨hC_F'_pos, fun z s hs => ?_⟩
  have h_Y_bound := ou_transform_norm_bound t ht xc s z hs
  have h_ρ'_bound := abs_deriv_rho_le_one_in_ball t ht s hs
  have h_σ'_bound := abs_deriv_sigma_le_in_ball t ht s hs
  simp only [F']
  have hxc_nn : 0 ≤ ‖xc‖ := norm_nonneg _
  have hz_nn : 0 ≤ ‖z‖ := norm_nonneg _
  calc ‖∑ j, gradient' g (Y s z) j * (deriv ρ s * xc j + deriv σ s * z j)‖
        ≤ ∑ j, ‖gradient' g (Y s z) j * (deriv ρ s * xc j + deriv σ s * z j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖gradient' g (Y s z) j‖ * ‖deriv ρ s * xc j + deriv σ s * z j‖ := by
          gcongr with j _
          exact norm_mul_le _ _
      _ ≤ ∑ j, C_grad * (1 + ‖Y s z‖^m_grad) * (|deriv ρ s| * |xc j| + |deriv σ s| * |z j|) := by
          gcongr with j _
          · exact hg_grad_bd j (Y s z)
          · rw [Real.norm_eq_abs]
            calc |deriv ρ s * xc j + deriv σ s * z j|
                ≤ |deriv ρ s * xc j| + |deriv σ s * z j| := abs_add_le _ _
              _ = |deriv ρ s| * |xc j| + |deriv σ s| * |z j| := by simp [abs_mul]
      _ ≤ ∑ _j, C_grad * (1 + (2 * ‖xc‖ + 2 * ‖z‖)^m_grad) *
          (1 * ‖xc‖ + (2 / σ (t/2)) * ‖z‖) := by
          apply Finset.sum_le_sum
          intro j _
          have h_coef : C_grad * (1 + ‖Y s z‖^m_grad) ≤ C_grad * (1 + (2 * ‖xc‖ + 2 * ‖z‖)^m_grad) := by
            gcongr
          have h_sum : |deriv ρ s| * |xc j| + |deriv σ s| * |z j| ≤ 1 * ‖xc‖ + (2 / σ (t/2)) * ‖z‖ := by
            apply add_le_add
            · calc |deriv ρ s| * |xc j| ≤ 1 * |xc j| := by
                    apply mul_le_mul_of_nonneg_right h_ρ'_bound (abs_nonneg _)
                _ ≤ 1 * ‖xc‖ := by gcongr; exact norm_le_pi_norm xc j
            · calc |deriv σ s| * |z j| ≤ (2 / σ (t/2)) * |z j| := by
                    apply mul_le_mul_of_nonneg_right h_σ'_bound (abs_nonneg _)
                _ ≤ (2 / σ (t/2)) * ‖z‖ := by gcongr; exact norm_le_pi_norm z j
          have h_coef_nn : 0 ≤ C_grad * (1 + ‖Y s z‖^m_grad) :=
            mul_nonneg (le_of_lt hC_grad) (one_plus_norm_rpow_nonneg (Y s z) m_grad)
          have h_sum_nn : 0 ≤ |deriv ρ s| * |xc j| + |deriv σ s| * |z j| := by
            apply add_nonneg
            · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
            · exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
          have h_coef_upper_nn : 0 ≤ C_grad * (1 + (2 * ‖xc‖ + 2 * ‖z‖)^m_grad) := by
            apply mul_nonneg (le_of_lt hC_grad)
            linarith [rpow_nonneg (by linarith : 0 ≤ 2 * ‖xc‖ + 2 * ‖z‖) m_grad]
          exact mul_le_mul h_coef h_sum h_sum_nn h_coef_upper_nn
      _ ≤ C_F' * (1 + ‖z‖^(m_grad + 1)) := by
          simp only [C_F', Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_mul]
          by_cases hz_small : ‖z‖ ≤ 1
          · -- Small z case: use ‖z‖ ≤ 1 and 1 + ‖z‖^(m+1) ≥ 1
            have h1 : 1 + ‖z‖^(m_grad + 1) ≥ 1 := by
              linarith [rpow_nonneg hz_nn (m_grad + 1)]
            have h_power : 1 + (2 * ‖xc‖ + 2 * ‖z‖) ^ m_grad ≤ 2 ^ (m_grad + 1) * (1 + ‖xc‖) ^ m_grad := by
              calc 1 + (2 * ‖xc‖ + 2 * ‖z‖) ^ m_grad
                  ≤ 1 + (2 * ‖xc‖ + 2 * 1) ^ m_grad := by gcongr
                _ = 1 + (2 * ‖xc‖ + 2) ^ m_grad := by ring_nf
                _ ≤ 2 ^ (m_grad + 1) * (1 + ‖xc‖) ^ m_grad := ou_power_bound_small_z hm_grad hxc_nn
            have h_lin : ‖xc‖ + 2 / σ (t / 2) * ‖z‖ ≤ (1 + ‖xc‖ + 2 / σ (t / 2)) * 1 := by
              calc ‖xc‖ + 2 / σ (t / 2) * ‖z‖
                  ≤ ‖xc‖ + 2 / σ (t / 2) * 1 := by gcongr
                _ ≤ 1 + ‖xc‖ + 2 / σ (t / 2) := by linarith
                _ = (1 + ‖xc‖ + 2 / σ (t / 2)) * 1 := by ring
            simp only [Fintype.card_fin]
            calc (n : ℝ) * (C_grad * (1 + (2 * ‖xc‖ + 2 * ‖z‖) ^ m_grad) *
                    (‖xc‖ + 2 / σ (t / 2) * ‖z‖))
                ≤ (n : ℝ) * (C_grad * (2 ^ (m_grad + 1) * (1 + ‖xc‖) ^ m_grad) *
                    ((1 + ‖xc‖ + 2 / σ (t / 2)) * 1)) := by
                    gcongr
              _ = (n : ℝ) * C_grad * 2 ^ (m_grad + 1) * (1 + ‖xc‖) ^ m_grad *
                    (1 + ‖xc‖ + 2 / σ (t / 2)) * 1 := by ring
              _ ≤ (n : ℝ) * C_grad * 2 ^ (m_grad + 1) * (1 + ‖xc‖) ^ m_grad *
                    (1 + ‖xc‖ + 2 / σ (t / 2)) * (1 + ‖z‖ ^ (m_grad + 1)) := by
                    gcongr
          · -- Large z case: use ‖z‖ ≥ 1
            push Not at hz_small
            have hz_ge_one : 1 ≤ ‖z‖ := le_of_lt hz_small
            have hz_pos : 0 < ‖z‖ := by linarith
            have h_power_bound' := ou_power_bound_large_z hm_grad hxc_nn hz_nn hz_ge_one
            have h_power_ge_one := ou_power_ge_one hm_grad hxc_nn hz_nn hz_ge_one
            have h_one_plus_power : 1 + (2 * ‖xc‖ + 2 * ‖z‖)^m_grad ≤
                2 * 2^m_grad * (‖xc‖ + 1)^m_grad * ‖z‖^m_grad := by
              calc 1 + (2 * ‖xc‖ + 2 * ‖z‖)^m_grad
                  ≤ 1 + 2^m_grad * (‖xc‖ + 1)^m_grad * ‖z‖^m_grad := by gcongr
                _ ≤ 2 * 2^m_grad * (‖xc‖ + 1)^m_grad * ‖z‖^m_grad := by linarith
            have h_lin_bound : ‖xc‖ + 2 / σ (t/2) * ‖z‖ ≤ (1 + ‖xc‖ + 2 / σ (t/2)) * ‖z‖ := by
              have h1 : ‖xc‖ ≤ (1 + ‖xc‖) * ‖z‖ := by
                calc ‖xc‖ ≤ ‖xc‖ * ‖z‖ := le_mul_of_one_le_right hxc_nn hz_ge_one
                  _ ≤ (1 + ‖xc‖) * ‖z‖ := by gcongr; linarith
              calc ‖xc‖ + 2 / σ (t/2) * ‖z‖ ≤ (1 + ‖xc‖) * ‖z‖ + 2 / σ (t/2) * ‖z‖ := by linarith
                _ = (1 + ‖xc‖ + 2 / σ (t/2)) * ‖z‖ := by ring
            have h_2_pow := ou_two_pow_identity m_grad
            have h_z_pow := ou_z_pow_identity hz_pos (m_grad := m_grad)
            simp only [Fintype.card_fin]
            calc (n : ℝ) * (C_grad * (1 + (2 * ‖xc‖ + 2 * ‖z‖) ^ m_grad) *
                    (‖xc‖ + 2 / σ (t / 2) * ‖z‖))
                ≤ (n : ℝ) * (C_grad * (2 * 2^m_grad * (‖xc‖ + 1)^m_grad * ‖z‖^m_grad) *
                    ((1 + ‖xc‖ + 2 / σ (t/2)) * ‖z‖)) := by gcongr
              _ = (n : ℝ) * C_grad * (2 * 2^m_grad) * (‖xc‖ + 1)^m_grad *
                    (1 + ‖xc‖ + 2 / σ (t/2)) * (‖z‖^m_grad * ‖z‖) := by ring
              _ = (n : ℝ) * C_grad * 2^(m_grad + 1) * (1 + ‖xc‖)^m_grad *
                    (1 + ‖xc‖ + 2 / σ (t/2)) * ‖z‖^(m_grad + 1) := by
                    rw [h_2_pow, h_z_pow, add_comm ‖xc‖ 1]
              _ ≤ (n : ℝ) * C_grad * 2^(m_grad + 1) * (1 + ‖xc‖)^m_grad *
                    (1 + ‖xc‖ + 2 / σ (t/2)) * (1 + ‖z‖^(m_grad + 1)) := by
                    gcongr; linarith [rpow_nonneg hz_nn (m_grad + 1)]

/-- Chain rule for the derivative of the O-U integrand F(s, z) = g(Y_s(z)). -/
lemma ou_integrand_hasDerivAt {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg_c2 : ContDiff ℝ 2 g) (t : ℝ) (ht : 0 < t) (xc : Fin n → ℝ) :
    let ρ := fun s => Real.exp (-s)
    let σ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
    let Y := fun s (z : Fin n → ℝ) (j : Fin n) => ρ s * xc j + σ s * z j
    let F := fun s (z : Fin n → ℝ) => g (Y s z)
    let F' := fun s (z : Fin n → ℝ) => ∑ j : Fin n, gradient' g (Y s z) j * (deriv ρ s * xc j + deriv σ s * z j)
    ∀ z : Fin n → ℝ, ∀ s ∈ Metric.ball t (t/2), HasDerivAt (F · z) (F' s z) s := by
  intro ρ σ Y F F' z s hs
  simp only [F, F']
  have hs_pos : 0 < s := by
    have h := Metric.mem_ball.mp hs
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hσ_pos : 0 < σ s := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -2 * s < 0)
    linarith
  -- Derivative of Y in s
  have h_Y_deriv : HasDerivAt (fun r => Y r z) (fun j => deriv ρ s * xc j + deriv σ s * z j) s := by
    apply hasDerivAt_pi.mpr
    intro j
    simp only [Y]
    have hρ_at : HasDerivAt ρ (deriv ρ s) s := by
      have h : HasDerivAt ρ (-ρ s) s := by
        simp only [ρ]
        have := Real.hasDerivAt_exp (-s) |>.comp s (hasDerivAt_neg s)
        simp at this; exact this
      have hd : deriv ρ s = -ρ s := h.deriv
      rw [hd]; exact h
    have hσ_at : HasDerivAt σ (deriv σ s) s := by
      have h_inner_pos : 1 - Real.exp (-2 * s) > 0 := by
        have : Real.exp (-2 * s) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -2 * s < 0)
        linarith
      have h := Real.hasDerivAt_sqrt (ne_of_gt h_inner_pos)
      have h_inner : HasDerivAt (fun r => 1 - Real.exp (-2 * r)) (Real.exp (-2 * s) * 2) s := by
        have h1 : HasDerivAt (fun r => -2 * r) (-2) s := by
          simpa using (hasDerivAt_id s).const_mul (-2)
        have h2 : HasDerivAt (fun r => Real.exp (-2 * r)) (-2 * Real.exp (-2 * s)) s := by
          have h_comp := (Real.hasDerivAt_exp (-2 * s)).comp s h1
          change HasDerivAt (Real.exp ∘ HMul.hMul (-2 : ℝ)) (-2 * Real.exp (-2 * s)) s
          exact h_comp.congr_deriv (by ring)
        have h3 := (hasDerivAt_const s (1 : ℝ)).sub h2
        change HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - fun r => Real.exp (-2 * r))
          (Real.exp (-2 * s) * 2) s
        simpa [sub_eq_add_neg, mul_comm] using h3
      have h_chain := h.comp s h_inner
      have h_deriv_val : 1 / (2 * Real.sqrt (1 - Real.exp (-2 * s))) * (Real.exp (-2 * s) * 2) =
          Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s)) := by
        have hne : Real.sqrt (1 - Real.exp (-2 * s)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h_inner_pos)
        field_simp
      have h_σ_deriv : deriv σ s = Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s)) :=
        (h_chain.congr_deriv h_deriv_val).deriv
      rw [h_σ_deriv]
      exact h_chain.congr_deriv h_deriv_val
    have h1 := hρ_at.mul (hasDerivAt_const s (xc j))
    have h2 := hσ_at.mul (hasDerivAt_const s (z j))
    simp only [mul_zero, add_zero] at h1 h2
    exact h1.add h2
  have hg_diff : DifferentiableAt ℝ g (Y s z) := hg_c2.differentiable (by decide) (Y s z)
  -- Chain rule
  have h_chain := hg_diff.hasFDerivAt.comp_hasDerivAt s h_Y_deriv
  let v : Fin n → ℝ := fun j => deriv ρ s * xc j + deriv σ s * z j
  have h_chain_v : HasDerivAt (fun r => g (Y r z)) ((fderiv ℝ g (Y s z)) v) s := by
    change HasDerivAt (g ∘ fun r => Y r z) ((fderiv ℝ g (Y s z)) v) s
    exact h_chain
  have h_deriv_eq :
      (fderiv ℝ g (Y s z)) v =
        ∑ j : Fin n, gradient' g (Y s z) j * (deriv ρ s * xc j + deriv σ s * z j) := by
    symm
    exact inner_gradient'_eq_fderiv g (hg_c2.of_le (by norm_num)) (Y s z) v
  exact h_chain_v.congr_deriv h_deriv_eq

/-- Integrability of the O-U integrand `g(Y t z)` against Gaussian measure.

Given a function `g` with polynomial growth `‖g(y)‖ ≤ C * (1 + ‖y‖^m)`, the composition
`g(ρt·x + σt·z)` is integrable against the n-dimensional standard Gaussian. -/
lemma ornsteinUhlenbeck'_integrand_integrable {n : ℕ} (g : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hg_cont : Continuous g)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m)) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let Y := fun (z : Fin n → ℝ) (j : Fin n) => ρ * x j + σ * z j
    Integrable (fun z => g (Y z)) γn := by
  intro γn ρ σ Y
  obtain ⟨C_f, m_f, hC_f, hm_f, hg_bd⟩ := hg_growth
  let C_int : ℝ := 2 * C_f * (4:ℝ)^m_f * (1 + ‖x‖)^m_f
  apply MeasureTheory.Integrable.mono' (polynomial_times_gaussian_integrable C_int m_f hm_f)
  · -- Measurability
    have h_Y_cont : Continuous Y := continuous_pi fun j =>
      (continuous_const.add (continuous_const.mul (continuous_apply j)))
    exact (hg_cont.comp h_Y_cont).aestronglyMeasurable
  · -- Bound
    filter_upwards with z
    simp only [C_int]
    have h1 : ‖g (Y z)‖ ≤ C_f * (1 + ‖Y z‖ ^ m_f) := hg_bd (Y z)
    have hY_eq : Y z = ρ • x + σ • z := by
      funext j; simp only [Y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hY_norm : ‖Y z‖ ≤ ou_growth_constant ρ σ x * (1 + ‖z‖) := by
      rw [hY_eq]; exact ou_path_norm_bound ρ σ x z
    have hK_ge : 1 ≤ ou_growth_constant ρ σ x := ou_growth_constant_ge_one ρ σ x
    have hK_le : ou_growth_constant ρ σ x ≤ 2 * (1 + ‖x‖) :=
      ou_growth_constant_bound t ht x
    have h2 : 1 + ‖Y z‖ ^ m_f ≤ 2 * (2 * ou_growth_constant ρ σ x) ^ m_f *
        (1 + ‖z‖ ^ m_f) :=
      one_add_rpow_norm_le_of_norm_le_mul_one_add (Y z) z _ _ hK_ge hm_f hY_norm
    have h3 : (2 * ou_growth_constant ρ σ x) ^ m_f ≤ (4 * (1 + ‖x‖)) ^ m_f := by
      apply Real.rpow_le_rpow (by positivity) _ hm_f
      calc 2 * ou_growth_constant ρ σ x ≤ 2 * (2 * (1 + ‖x‖)) := by linarith
        _ = 4 * (1 + ‖x‖) := by ring
    have h4 : (4 * (1 + ‖x‖)) ^ m_f = (4 : ℝ) ^ m_f * (1 + ‖x‖) ^ m_f := by
      apply Real.mul_rpow (by norm_num) (by linarith [norm_nonneg x])
    calc ‖g (Y z)‖ ≤ C_f * (1 + ‖Y z‖ ^ m_f) := h1
      _ ≤ C_f * (2 * (2 * ou_growth_constant ρ σ x) ^ m_f * (1 + ‖z‖ ^ m_f)) := by
          apply mul_le_mul_of_nonneg_left h2 (le_of_lt hC_f)
      _ ≤ C_f * (2 * ((4 : ℝ) ^ m_f * (1 + ‖x‖) ^ m_f) * (1 + ‖z‖ ^ m_f)) := by
          gcongr; exact h3.trans (le_of_eq h4)
      _ = 2 * C_f * (4 : ℝ) ^ m_f * (1 + ‖x‖) ^ m_f * (1 + ‖z‖ ^ m_f) := by ring

/-- The partial derivative `∂ᵢ(P_s f)(x)` is differentiable in `s` at every `t > 0`, for `C⁴`
functions `f` with values in `[0, 1]` whose first and second derivatives grow at most
polynomially. -/
lemma eGrad_ornsteinUhlenbeckEuc_differentiableAt {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 4 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) (x : GaussianSpaceEuc n) (i : Fin n) :
    DifferentiableAt ℝ (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) t := by
  /-
  The gradient formula writes eGrad(P_s f) as exp(-s) * P_s(g_i).
  The first- and second-derivative growth assumptions dominate g_i and its time
  derivative integrand. Differentiation under the Gaussian integral and the product
  rule give time differentiability, which is then transferred to GaussianSpaceEuc.
  -/
  -- Transfer to coordinate model
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let xc := x.ofLp
  let g_i : (Fin n → ℝ) → ℝ := fun y => gradient' g y i
  have hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)
  have hg_smooth : ContDiff ℝ 4 g := hf_smooth.comp PiLp.contDiff_toLp
  have hg_c2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, h_grad_bd⟩ := hf_grad_growth
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C_grad, m_grad, hC_grad, hm_grad, fun j y => h_grad_bd j (WithLp.toLp 2 y)⟩
  -- Identify the two factors
  let ρ : ℝ → ℝ := fun s => Real.exp (-s)
  let σ : ℝ → ℝ := fun s => Real.sqrt (1 - Real.exp (-2 * s))
  -- Factor 1 is differentiable
  have h_ρ_diff : DifferentiableAt ℝ ρ t := Real.differentiableAt_exp.comp t differentiable_neg.differentiableAt
  -- The function equals the product (at positive times)
  have h_eq : ∀ s, 0 < s → eGrad (ornsteinUhlenbeckEuc n s f) x i =
      ρ s * ornsteinUhlenbeck' n s g_i xc := fun s hs => by
    simp only [eGrad, ornsteinUhlenbeckEuc, g, xc, g_i]
    have h := gradient_ornsteinUhlenbeck' g s xc hg hs hg_c2 hg_grad_growth i
    simp only [ρ]
    rw [h]
    -- The noise parameters agree: `exp(-s)² = exp(-2s)`
    congr 2
    simp only
    ext z
    congr 1
    ext j
    congr 1
    have h_exp_sq : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h_exp_sq]
  -- Factor 2: The O-U semigroup applied to g_i is differentiable in time
  -- g_i is ContDiff 3 (since g is ContDiff 4) and has polynomial growth
  have hg_i_c3 : ContDiff ℝ 3 g_i := by
    have h14 : (1 : WithTop ℕ∞) + 3 ≤ 4 := by norm_num
    have h_fderiv_c3 : ContDiff ℝ 3 (fderiv ℝ g) := hg_smooth.fderiv_right h14
    have h_g_i_eq : g_i = fun y => fderiv ℝ g y (Pi.single i 1) := by
      ext y
      simp only [g_i]
      exact gradient'_apply_eq_fderiv_pi_single' g hg_c2 y i
    rw [h_g_i_eq]
    exact h_fderiv_c3.clm_apply contDiff_const
  have hg_i_growth : ∀ y, ‖g_i y‖ ≤ C_grad * (1 + ‖y‖^m_grad) := fun y =>
    h_grad_bd i (WithLp.toLp 2 y)
  obtain ⟨C_hess, m_hess, hC_hess, hm_hess, h_hess_bd⟩ := hf_hess_growth
  have hg_i_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ j y, ‖gradient' g_i y j‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨C_hess, m_hess, hC_hess, hm_hess, fun j y => ?_⟩
    -- gradient' g_i y j = gradient' (gradient' g · i) y j = eGrad (fun z => eGrad f z i) (y toLp) j
    have h := h_hess_bd i j (WithLp.toLp 2 y)
    simp only [eGrad] at h
    convert h using 2
  -- Differentiability of `s ↦ ρ s * P_s(g_i)(xc)` at `t`
  have h_prod_diff : DifferentiableAt ℝ (fun s => ρ s * ornsteinUhlenbeck' n s g_i xc) t := by
    apply DifferentiableAt.mul h_ρ_diff
    have hg_i_c2 : ContDiff ℝ 2 g_i := hg_i_c3.of_le (by norm_num)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun s z j => ρ s * xc j + σ s * z j
    let F : ℝ → (Fin n → ℝ) → ℝ := fun s z => g_i (Y s z)
    have hρ'_val : deriv ρ t = -ρ t := by
      have : HasDerivAt ρ (-ρ t) t := by
        simp only [ρ]
        have := Real.hasDerivAt_exp (-t) |>.comp t (hasDerivAt_neg t)
        simp at this; exact this
      exact this.deriv
    have hσ_pos : 0 < σ t := by
      simp only [σ]
      apply Real.sqrt_pos_of_pos
      have : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)
      linarith
    have hσ'_val : deriv σ t = Real.exp (-2 * t) / σ t := by
      simp only [σ]
      exact deriv_sqrt_one_minus_exp_neg_two t ht
    let F' : ℝ → (Fin n → ℝ) → ℝ := fun s z =>
      ∑ j : Fin n, gradient' g_i (Y s z) j * (deriv ρ s * xc j + deriv σ s * z j)
    obtain ⟨C_i_grad, m_i_grad, hC_i_grad, hm_i_grad, hg_i_grad_bd⟩ := hg_i_grad_growth
    have h_Y_norm_bound := ou_transform_norm_bound t ht xc
    -- `∫ g_i(Y_s z) dγ` is the O-U semigroup evaluated at `xc`
    have h_ou_eq : ∀ s, 0 < s → ornsteinUhlenbeck' n s g_i xc = ∫ z, F s z ∂γn := fun s hs => by
      simp only [ornsteinUhlenbeck', F, Y, ρ, σ, g_i, gaussianNoiseOp]
      congr 1 with z
      congr 1 with j
      have h_exp_sq : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
        rw [sq, ← Real.exp_add]; ring_nf
      rw [h_exp_sq]
    by_cases hn : n = 0
    · -- Case `n = 0`: the semigroup is constant in `s`
      subst hn
      have h_const : ∀ s, ornsteinUhlenbeck' 0 s g_i xc = g_i xc := fun s => by
        simp only [ornsteinUhlenbeck', gaussianNoiseOp]
        have h_integrand_const : ∀ w : Fin 0 → ℝ, g_i (fun k => Real.exp (-s) * xc k + Real.sqrt (1 - Real.exp (-s) ^ 2) * w k) = g_i xc := fun w => by
          have hz : (fun k : Fin 0 => Real.exp (-s) * xc k + Real.sqrt (1 - Real.exp (-s) ^ 2) * w k) = xc := by
            funext k; exact Fin.elim0 k
          rw [hz]
        simp only [h_integrand_const, MeasureTheory.integral_const]
        -- For a probability measure, μ.real univ = 1, so 1 • c = c
        have : MeasureTheory.IsProbabilityMeasure γn := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
        simp [MeasureTheory.probReal_univ]
      simp only [h_const, differentiableAt_const]
    · -- Case `n > 0`: differentiate under the integral with
      -- `hasDerivAt_gaussianIntegral_of_polynomial_growth`
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have h_hasDerivAt_integral : HasDerivAt (fun s => ∫ z, F s z ∂γn) (∫ z, F' t z ∂γn) t := by
        have hε : 0 < t / 2 := by linarith
        have hF_cont : ∀ s, Continuous (F s ·) := ou_integrand_continuous_param g_i hg_i_c2 xc
        have hF_int : Integrable (F t ·) γn := by
          simp only [F]
          exact ornsteinUhlenbeck'_integrand_integrable g_i t xc ht
            (hg_i_c2.continuous) ⟨C_grad, m_grad, hC_grad, hm_grad, hg_i_growth⟩
        have hF'_cont : Continuous (F' t ·) :=
          ou_deriv_integrand_continuous g_i hg_i_c2 (ρ t) (σ t) (deriv ρ t) (deriv σ t) xc
        obtain ⟨hC_F'_pos, h_F'_bound⟩ := ou_deriv_integrand_poly_bound hn_pos g_i C_i_grad m_i_grad
          hC_i_grad hm_i_grad hg_i_grad_bd t ht xc
        let C_F' := (Fintype.card (Fin n) : ℝ) * C_i_grad * ((2 : ℝ)^(m_i_grad + 1)) *
            ((1 + ‖xc‖)^m_i_grad) * (1 + ‖xc‖ + 2 / σ (t/2))
        have h_F_diff := ou_integrand_hasDerivAt g_i hg_i_c2 t ht xc
        exact hasDerivAt_gaussianIntegral_of_polynomial_growth F F' t (t/2) C_F' (m_i_grad + 1)
          hε (hm_i_grad.trans (by linarith)) hF_cont hF_int hF'_cont h_F'_bound h_F_diff
      exact h_hasDerivAt_integral.differentiableAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds t (by linarith : 0 < t/2))
          (fun s hs => by
            have h_dist : |s - t| < t / 2 := Metric.mem_ball.mp hs
            have h_s_pos : 0 < s := by
              rw [abs_sub_lt_iff] at h_dist
              linarith
            exact h_ou_eq s h_s_pos))
  have h_eq_at_t : (fun s => eGrad (ornsteinUhlenbeckEuc n s f) x i) =ᶠ[nhds t]
      (fun s => ρ s * ornsteinUhlenbeck' n s g_i xc) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    exact h_eq s hs
  exact h_prod_diff.congr_of_eventuallyEq h_eq_at_t

/-! ### Differentiation under the integral for polynomial-growth functions -/


/-- The time-derivative integrand of the O-U semigroup is integrable: for
`F(s, z) = f(ρ(s)x + σ(s)z)`, `∂ₛF(t, z) = -ρ ∑ᵢ xᵢ ∂ᵢf(Y z) + σ' ∑ᵢ zᵢ ∂ᵢf(Y z)` with
`σ' = e^{-2t}/σ` is integrable against the standard Gaussian when `f` is `C²` and its gradient
grows at most polynomially. -/
lemma ou_deriv_integrand_integrable {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (_ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    let ρ := Real.exp (-t)
    let σ := Real.sqrt (1 - Real.exp (-2 * t))
    let σ' := Real.exp (-2 * t) / σ
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y := fun z : Fin n → ℝ => fun j => ρ * x j + σ * z j
    Integrable (fun z => -ρ * ∑ i, x i * gradient' f (Y z) i + σ' * ∑ i, z i * gradient' f (Y z) i) γn := by
  intro ρ σ σ' γn Y
  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hf_grad_growth
  apply Integrable.add
  · apply Integrable.const_mul (f := fun z => ∑ i, x i * gradient' f (Y z) i)
    apply integrable_finsetSum (f := fun i z => x i * gradient' f (Y z) i)
    intro i _
    exact (gradient_ou_path_integrable f t x i hf_smooth
      ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩).const_mul _
  · apply Integrable.const_mul (f := fun z => ∑ i, z i * gradient' f (Y z) i)
    apply integrable_finsetSum (f := fun i z => z i * gradient' f (Y z) i)
    intro i _
    exact grad_mul_z_ou_path_integrable f t x i hf_smooth
      ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩

/-- Leibniz rule for the O-U integral: for `t > 0` and a `C²` function `f` such that `f` and its
gradient grow at most polynomially, `s ↦ ∫ f(ρ(s)x + σ(s)z) dγ(z)` has derivative
`∫ F'(t, z) dγ(z)` at `t`, where `F'(s, z) = -ρ(s) ∑ᵢ xᵢ ∂ᵢf(Y_s z) + σ'(s) ∑ᵢ zᵢ ∂ᵢf(Y_s z)`.

The proof applies `hasDerivAt_gaussianIntegral_of_polynomial_growth`, which needs
1. continuity of `F(s, ·)` and `F'(t, ·)`,
2. integrability of `F(t, ·)`,
3. a polynomial bound on `F'(s, z)` uniform in `s` near `t`,
4. the pointwise derivative of `F(·, z)`. -/
lemma hasDerivAt_ou_integral {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Y := fun s (z : Fin n → ℝ) (j : Fin n) => Real.exp (-s) * x j +
      Real.sqrt (1 - Real.exp (-2 * s)) * z j
    let F := fun s z => f (Y s z)
    let F' := fun s z => -Real.exp (-s) * ∑ i, x i * gradient' f (Y s z) i +
      (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * ∑ i, z i * gradient' f (Y s z) i
    HasDerivAt (fun s => ∫ z, F s z ∂γn) (∫ z, F' t z ∂γn) t := by
  intro γn Y F F'
  let ρ := Real.exp (-t)
  let σ := Real.sqrt (1 - Real.exp (-2 * t))
  let σ' := Real.exp (-2 * t) / σ
  by_cases hn : n = 0
  · -- Case `n = 0`: everything is constant in `s`
    subst hn
    have hF'_zero : ∀ s z, F' s z = 0 := fun s z => by
      simp only [F', Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    -- F s z is constant in s when n = 0 (Y s z = 0 for the unique z)
    have hF_const : ∀ s, (fun z => F s z) = (fun z => F t z) := fun s => by
      ext z
      simp only [F, Y]
      congr 1
      ext j
      exact Fin.elim0 j
    simp_rw [hF'_zero, MeasureTheory.integral_zero]
    have h_int_const : (fun s => ∫ z, F s z ∂γn) = fun _ => ∫ z, F t z ∂γn := by
      ext s
      rw [hF_const s]
    rw [h_int_const]
    exact hasDerivAt_const t _
  · -- Case `n > 0`
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    -- `F'_alt` is the derivative integrand in the form produced by `ou_integrand_hasDerivAt`
    let F'_alt := fun s (z : Fin n → ℝ) => ∑ j : Fin n,
      gradient' f (Y s z) j * (deriv (fun r => Real.exp (-r)) s * x j +
        deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) s * z j)
    obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hf_grad_growth
    obtain ⟨C_f, m_f, hC_f_pos, hm_f_nn, h_f_bound⟩ := hf_growth
    have hε : 0 < t / 2 := by linarith
    have hF_cont : ∀ s, Continuous (F s ·) :=
      ou_integrand_continuous_param f hf_smooth x
    have hF_int : Integrable (F t ·) γn :=
      ornsteinUhlenbeck'_integrand_integrable f t x ht hf_smooth.continuous
        ⟨C_f, m_f, hC_f_pos, hm_f_nn, h_f_bound⟩
    have hF'_alt_cont : Continuous (F'_alt t ·) :=
      ou_deriv_integrand_continuous f hf_smooth (Real.exp (-t))
        (Real.sqrt (1 - Real.exp (-2 * t)))
        (deriv (fun r => Real.exp (-r)) t)
        (deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) t) x
    obtain ⟨hC_F'_pos, h_bound_alt⟩ := ou_deriv_integrand_poly_bound hn_pos f
      C_grad m_grad hC_grad_pos hm_grad_nn h_grad_bound t ht x
    have h_diff_alt := ou_integrand_hasDerivAt f hf_smooth t ht x
    have h_main : HasDerivAt (fun s => ∫ z, F s z ∂γn) (∫ z, F'_alt t z ∂γn) t := by
      let C_F' := (Fintype.card (Fin n) : ℝ) * C_grad * ((2 : ℝ)^(m_grad + 1)) *
          ((1 + ‖x‖)^m_grad) * (1 + ‖x‖ + 2 / Real.sqrt (1 - Real.exp (-2 * (t/2))))
      have hm_grad1_nn : 0 ≤ m_grad + 1 := by linarith
      exact hasDerivAt_gaussianIntegral_of_polynomial_growth F F'_alt t (t / 2)
        C_F' (m_grad + 1) hε hm_grad1_nn hF_cont hF_int hF'_alt_cont h_bound_alt h_diff_alt
    have hF'_t_eq : ∀ z, F'_alt t z = F' t z := fun z => by
      simp only [F', F'_alt]
      have h_deriv_ρ : deriv (fun r => Real.exp (-r)) t = -Real.exp (-t) := by
        have hd := Real.hasDerivAt_exp (-t) |>.comp t (hasDerivAt_neg t)
        simp at hd; exact hd.deriv
      have h_deriv_σ : deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) t =
          Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)) :=
        deriv_sqrt_one_minus_exp_neg_two t ht
      rw [h_deriv_ρ, h_deriv_σ]
      calc ∑ j, gradient' f (Y t z) j * (-Real.exp (-t) * x j +
              Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)) * z j)
          = ∑ j, (gradient' f (Y t z) j * (-Real.exp (-t) * x j) +
              gradient' f (Y t z) j * (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)) * z j)) := by
            apply Finset.sum_congr rfl; intro j _; ring
        _ = ∑ j, gradient' f (Y t z) j * (-Real.exp (-t) * x j) +
            ∑ j, gradient' f (Y t z) j * (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)) * z j) :=
            Finset.sum_add_distrib
        _ = ∑ j, (-Real.exp (-t)) * (x j * gradient' f (Y t z) j) +
            ∑ j, (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) * (z j * gradient' f (Y t z) j) := by
            congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
        _ = (-Real.exp (-t)) * ∑ j, x j * gradient' f (Y t z) j +
            (Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t))) * ∑ j, z j * gradient' f (Y t z) j := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = -Real.exp (-t) * ∑ i, x i * gradient' f (Y t z) i +
            Real.exp (-2 * t) / Real.sqrt (1 - Real.exp (-2 * t)) * ∑ i, z i * gradient' f (Y t z) i := by
            ring
    have h_int_eq : ∫ z, F'_alt t z ∂γn = ∫ z, F' t z ∂γn := by
      congr 1; ext z; exact hF'_t_eq z
    rw [← h_int_eq]
    exact h_main

/-- Time derivative of the O-U semigroup for polynomial-growth functions: for `t > 0` and a `C³`
function `f` such that `f` and its derivatives up to order three grow at most polynomially,
`d/dt P_t f(x) = -∑ᵢ xᵢ ∂ᵢ(P_t f)(x) + ∑ᵢ ∂ᵢᵢ(P_t f)(x)`, i.e. `L(P_t f)(x)`.

This is the polynomial-growth version of `ornsteinUhlenbeck_deriv`. The proof differentiates
under the integral (`hasDerivAt_ou_integral`), applies Gaussian integration by parts
(`gaussianIBP_poly`), and expresses the resulting integrals through derivatives of `P_t f` by the
gradient formula (`gradient_ornsteinUhlenbeck_poly`). -/
lemma ornsteinUhlenbeck_deriv_poly {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' f · i) · j) y k‖ ≤ C * (1 + ‖y‖^m)) :
    deriv (fun s => ornsteinUhlenbeck' n s f x) t =
      -∑ i, x i * gradient' (ornsteinUhlenbeck' n t f) x i +
      ∑ i, gradient' (gradient' (ornsteinUhlenbeck' n t f) · i) x i := by
  set ρ := Real.exp (-t) with hρ_def
  set σ := Real.sqrt (1 - Real.exp (-2 * t)) with hσ_def
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have hσ_sq_pos : 0 < 1 - Real.exp (-2 * t) := one_sub_exp_neg_two_t_pos t ht
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_sq_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos

  -- ρ² = exp(-2t)
  have hρ_sq : ρ^2 = Real.exp (-2*t) := by
    simp only [hρ_def, sq]
    rw [← Real.exp_add]
    congr 1; ring

  obtain ⟨C_f, m_f, hC_f_pos, hm_f_nn, h_f_bound⟩ := hf_growth
  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hf_grad_growth
  obtain ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, h_hess_bound⟩ := hf_hess_growth


  by_cases hn : n = 0
  · subst hn
    simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, add_zero]
    have h_const : ∀ s, ornsteinUhlenbeck' 0 s f x = f x := fun s => by
      simp only [ornsteinUhlenbeck', gaussianNoiseOp]
      -- For n=0, Fin 0 → ℝ has only one element (empty function), so the integrand is constant
      have h_arg_eq : (fun w : Fin 0 → ℝ => f (fun k =>
          Real.exp (-s) * x k + Real.sqrt (1 - Real.exp (-s) ^ 2) * w k)) = fun _ => f x := by
        funext w
        congr 1
        funext k
        exact Fin.elim0 k
      rw [h_arg_eq, MeasureTheory.integral_const]
      have : MeasureTheory.IsProbabilityMeasure γn := MeasureTheory.Measure.pi.instIsProbabilityMeasure _
      simp [MeasureTheory.probReal_univ]
    simp only [h_const, deriv_const']

  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn

  -- Differentiate the polynomial-growth integral, then use Gaussian IBP and
  -- the spatial gradient formulas to identify its derivative with the OU generator.
  have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)

  -- The integrand F(s,z) = f(ρ(s)·x + σ(s)·z)
  let Y : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun s z i => Real.exp (-s) * x i +
    Real.sqrt (1 - Real.exp (-2 * s)) * z i
  let F : ℝ → (Fin n → ℝ) → ℝ := fun s z => f (Y s z)

  -- The time derivative of the integrand
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun s z =>
    (-Real.exp (-s)) * ∑ i, x i * gradient' f (Y s z) i
      + (Real.exp (-2 * s) / Real.sqrt (1 - Real.exp (-2 * s))) * ∑ i, z i * gradient' f (Y s z) i

  have h_ou_eq : ornsteinUhlenbeck' n t f x = ∫ z, F t z ∂γn := by
    simp only [ornsteinUhlenbeck', F, Y, gaussianNoiseOp]
    congr 1 with z
    congr 1 with i
    have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h_exp_sq]








  have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)

  -- gradient' (P_t f) x i = ρ * ∫ gradient' f (Y z) i dγ (by gradient_ornsteinUhlenbeck_poly)
  have h_grad_formula := gradient_ornsteinUhlenbeck_poly f t x ht hf_c2
    ⟨C_f, m_f, hC_f_pos, hm_f_nn, h_f_bound⟩
    ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩


  -- ouGenerator h x = ∑ i, iteratedFDeriv 2 h x [eᵢ, eᵢ] - ∑ i, x i * gradient' h x i

  set h := ornsteinUhlenbeck' n t f with hh_def

  have h_smooth : ContDiff ℝ 2 h :=
    ornsteinUhlenbeck'_contDiff f t hf_smooth
      ⟨C_f, m_f, hC_f_pos, hm_f_nn, h_f_bound⟩
      ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩
      ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, h_hess_bound⟩

  have hkey : ∀ i : Fin n, gradient' (fun y => gradient' h y i) x i =
      iteratedFDeriv ℝ 2 h x ![Pi.single i (1:ℝ), Pi.single i (1:ℝ)] := by
    intro i
    let e_i : Fin n → ℝ := Pi.single i 1

    have h_grad_c1 : ContDiff ℝ 1 (fun y => gradient' h y i) := contDiff_one_gradient_component i h_smooth

    have h_outer : gradient' (fun y => gradient' h y i) x i =
        fderiv ℝ (fun y => gradient' h y i) x e_i :=
      gradient'_components_agree (fun y => gradient' h y i) h_grad_c1 x i

    have h_inner : ∀ y, gradient' h y i = fderiv ℝ h y e_i :=
      fun y => gradient'_eq_fderiv_single h h_smooth y i

    have h_iter : iteratedFDeriv ℝ 2 h x ![e_i, e_i] = fderiv ℝ (fderiv ℝ h) x e_i e_i := by
      rw [iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

    rw [h_outer, h_iter]

    have h_func_eq : (fun y => gradient' h y i) = (fun y => fderiv ℝ h y e_i) := funext h_inner
    rw [h_func_eq]

    have h_fderiv_diff : Differentiable ℝ (fderiv ℝ h) :=
      (h_smooth.fderiv_right (m := 1) le_rfl).differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
    have h_const_diff : DifferentiableAt ℝ (fun _ : Fin n → ℝ => e_i) x :=
      differentiableAt_const _
    rw [fderiv_clm_apply (h_fderiv_diff x) h_const_diff]
    simp

  have hsum_eq : ∑ i : Fin n, gradient' (fun y => gradient' h y i) x i =
      ∑ i : Fin n, iteratedFDeriv ℝ 2 h x ![Pi.single i (1:ℝ), Pi.single i (1:ℝ)] :=
    Finset.sum_congr rfl (fun i _ => hkey i)

  have h_rhs : -∑ i, x i * gradient' h x i + ∑ i, gradient' (gradient' h · i) x i =
      ouGenerator h x := by
    simp only [ouGenerator]
    rw [Finset.sum_sub_distrib]
    rw [← hsum_eq]
    ring

  rw [h_rhs]

  -- Identify the derivative integral with the generator. Gaussian IBP turns
  -- each noise-coordinate term into a second spatial derivative; the remaining
  -- terms give the drift -x · ∇P_t f.
  symm


  have h_deriv_formula : deriv (fun s => ornsteinUhlenbeck' n s f x) t =
      -∑ i, x i * gradient' h x i + ∑ i, gradient' (gradient' h · i) x i := by
    -- The derivative is ∫ F' t z dγ where F'(t,z) = ⟨∇f(Y z), Y'⟩
    -- with Y' = -ρ·x + σ'·z

    set σ' := Real.exp (-2 * t) / σ with hσ'_def

    have h_deriv_sigma : deriv (fun s => Real.sqrt (1 - Real.exp (-2 * s))) t = σ' := by
      simp only [σ, σ']; exact deriv_sqrt_one_minus_exp_neg_two t ht

    have h_deriv_rho : deriv (fun s => Real.exp (-s)) t = -ρ := by
      simp only [ρ]
      have := Real.hasDerivAt_exp (-t)
      have h_neg : HasDerivAt (fun s => -s) (-1) t := by
        change HasDerivAt (-id) (-1) t
        exact (hasDerivAt_id t).neg
      have h := this.comp t h_neg
      simp only [mul_neg, mul_one] at h
      exact h.deriv


    -- The three integral relations
    -- Using gradient_integral_relation: ∫ ∂_i f(Y t z) dγ = (1/ρ) * gradient' h x i
    have h_grad_int : ∀ i, ∫ z, gradient' f (Y t z) i ∂γn = (1/ρ) * gradient' h x i := fun i => by
      have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
      exact gradient_integral_relation f t x ht hf_c2
        ⟨C_f, m_f, hC_f_pos, hm_f_nn, h_f_bound⟩
        ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ i

    -- Using ibp_gradient_ou_path: ∫ z_i * ∂_i f(Y t z) dγ = σ * ∫ ∂_ii f(Y t z) dγ
    have h_ibp : ∀ i, ∫ z, z i * gradient' f (Y t z) i ∂γn =
        σ * ∫ z, gradient' (gradient' f · i) (Y t z) i ∂γn := fun i =>
      ibp_gradient_ou_path f t x ht hf_smooth
        ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩
        ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, h_hess_bound⟩ i

    -- Using hessian_integral_relation: ∫ ∂_ii f(Y t z) dγ = (1/ρ²) * gradient² h x i
    have h_hess_int : ∀ i, ∫ z, gradient' (gradient' f · i) (Y t z) i ∂γn =
        (1/ρ^2) * gradient' (gradient' h · i) x i := fun i =>
      hessian_integral_relation f t x ht hf_smooth
        ⟨C_f, m_f, hC_f_pos, hm_f_nn, h_f_bound⟩
        ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩
        ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, h_hess_bound⟩ i

    -- The x-term coefficient: `-ρ · (1/ρ) = -1`
    have h_x_coeff : -ρ * (1/ρ) = -1 := by field_simp [hρ_ne]

    -- The z-term coefficient: `σ' · σ · (1/ρ²) = 1`, since `σ' σ = e^{-2t} = ρ²`
    have h_z_coeff : σ' * σ * (1/ρ^2) = 1 := by
      -- σ' * σ = (exp(-2t)/σ) * σ = exp(-2t) = ρ^2
      have h_σ'_σ : σ' * σ = ρ^2 := by
        simp only [σ']
        field_simp [hσ_ne]
        have : -(2 * t) = -2 * t := by ring
        rw [this]
        exact hρ_sq.symm
      rw [h_σ'_σ]
      field_simp [hρ_ne]

    -- x-term: -ρ * ∑ x_i * (1/ρ) * gradient' h x i = -∑ x_i * gradient' h x i
    have h_x_term : -ρ * ∑ i, x i * ((1/ρ) * gradient' h x i) = -∑ i, x i * gradient' h x i := by
      have h_inner : ∀ i, x i * ((1/ρ) * gradient' h x i) = (1/ρ) * (x i * gradient' h x i) := by
        intro i; ring
      simp_rw [h_inner]
      rw [← Finset.mul_sum]
      have : -ρ * ((1/ρ) * ∑ i, x i * gradient' h x i) = -1 * ∑ i, x i * gradient' h x i := by
        field_simp [hρ_ne]
      rw [this]
      ring

    -- z-term: σ' * ∑ σ * (1/ρ²) * gradient² h x i = ∑ gradient² h x i
    have h_z_term : σ' * ∑ i, σ * ((1/ρ^2) * gradient' (gradient' h · i) x i) =
        ∑ i, gradient' (gradient' h · i) x i := by
      have h_inner : ∀ i, σ * ((1/ρ^2) * gradient' (gradient' h · i) x i) =
          (σ / ρ^2) * gradient' (gradient' h · i) x i := by
        intro i; ring
      simp_rw [h_inner]
      rw [← Finset.mul_sum]
      -- σ' * (σ / ρ^2) = (exp(-2t)/σ) * (σ / ρ^2) = exp(-2t) / ρ^2 = 1
      have h_σ'_σ_ρ : σ' * (σ / ρ^2) = 1 := by
        simp only [σ']
        field_simp [hσ_ne, hρ_ne]
        have : -(2 * t) = -2 * t := by ring
        rw [this]
        exact hρ_sq.symm
      calc σ' * ((σ / ρ^2) * ∑ i, gradient' (gradient' h · i) x i)
          = (σ' * (σ / ρ^2)) * ∑ i, gradient' (gradient' h · i) x i := by ring
        _ = 1 * ∑ i, gradient' (gradient' h · i) x i := by rw [h_σ'_σ_ρ]
        _ = ∑ i, gradient' (gradient' h · i) x i := by ring

    -- `s ↦ P_s f(x)` is differentiable at `t` (`ornsteinUhlenbeck'_differentiableAt`)
    have hf_c2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have h_diff_at : DifferentiableAt ℝ (fun s => ornsteinUhlenbeck' n s f x) t :=
      ornsteinUhlenbeck'_differentiableAt f t x ht hf_c2
        ⟨C_f, m_f, hC_f_pos, hm_f_nn, h_f_bound⟩
        ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩

    -- The derivative equals ∫ F' dγ where F' is the time derivative of the integrand
    -- F'(t, z) = ∑ i, gradient' f (Y z) i * (deriv ρ t * x i + deriv σ t * z i)
    --          = ∑ i, gradient' f (Y z) i * (-ρ * x i + σ' * z i)
    --          = -ρ * ∑ i, x i * gradient' f (Y z) i + σ' * ∑ i, z i * gradient' f (Y z) i

    have h_integral_F' : ∫ z, (∑ i, gradient' f (Y t z) i * (-ρ * x i + σ' * z i)) ∂γn =
        -∑ i, x i * gradient' h x i + ∑ i, gradient' (gradient' h · i) x i := by
      have h_rewrite : ∀ z, ∑ i, gradient' f (Y t z) i * (-ρ * x i + σ' * z i) =
          -ρ * ∑ i, x i * gradient' f (Y t z) i + σ' * ∑ i, z i * gradient' f (Y t z) i := fun z => by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _; ring
      simp_rw [h_rewrite]
      rw [integral_add]
      · -- Split the integral
        -- The integrands are given explicitly so that `rw` matches.
        rw [
          MeasureTheory.integral_const_mul (μ := γn) (-ρ)
            (fun z => ∑ i, x i * gradient' f (Y t z) i),
          MeasureTheory.integral_const_mul (μ := γn) σ'
            (fun z => ∑ i, z i * gradient' f (Y t z) i)
        ]
        have h_x_sum : ∫ z, ∑ i, x i * gradient' f (Y t z) i ∂γn =
            ∑ i, x i * ∫ z, gradient' f (Y t z) i ∂γn := by
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl
            intro i _; rw [MeasureTheory.integral_const_mul (μ := γn) (x i) (fun z => gradient' f (Y t z) i)]
          · intro i _; exact (gradient_ou_path_integrable f t x i hf_c2
              ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩).const_mul _
        rw [h_x_sum]
        simp_rw [h_grad_int]
        have h_z_sum : ∫ z, ∑ i, z i * gradient' f (Y t z) i ∂γn =
            ∑ i, ∫ z, z i * gradient' f (Y t z) i ∂γn := by
          rw [integral_finsetSum]
          intro i _; exact grad_mul_z_ou_path_integrable f t x i hf_c2
            ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩
        rw [h_z_sum]
        simp_rw [h_ibp, h_hess_int]
        rw [h_x_term, h_z_term]
      · -- Integrability of x-term
        apply Integrable.const_mul
        apply integrable_finsetSum
        intro i _
        exact (gradient_ou_path_integrable f t x i hf_c2
          ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩).const_mul _
      · -- Integrability of z-term
        apply Integrable.const_mul
        apply integrable_finsetSum
        intro i _
        exact grad_mul_z_ou_path_integrable f t x i hf_c2
          ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩

    -- It remains to identify `deriv (fun s => P_s f x) t` with `∫ F' dγ`: the two functions
    -- agree near `t`, and the Leibniz rule gives the derivative of the integral
    convert h_integral_F' using 1
    symm

    let F : ℝ → (Fin n → ℝ) → ℝ := fun s z => f (Y s z)
    let F' : ℝ → (Fin n → ℝ) → ℝ := fun s z =>
      ∑ j : Fin n, gradient' f (Y s z) j * (deriv (fun r => Real.exp (-r)) s * x j +
        deriv (fun r => Real.sqrt (1 - Real.exp (-2 * r))) s * z j)

    have hF'_at_t : ∀ z, F' t z = ∑ i, gradient' f (Y t z) i * (-ρ * x i + σ' * z i) := fun z => by
      simp only [F']
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      rw [h_deriv_rho, h_deriv_sigma]

    have h_hasDerivAt : HasDerivAt (fun s => ∫ z, F s z ∂γn) (∫ z, F' t z ∂γn) t := by
      have h := hasDerivAt_ou_integral f t x ht hf_c2
        ⟨C_f, m_f, hC_f_pos, hm_f_nn, h_f_bound⟩
        ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩
      have hF'_eq : ∀ z, F' t z = -ρ * ∑ i, x i * gradient' f (Y t z) i +
          σ' * ∑ i, z i * gradient' f (Y t z) i := fun z => by
        simp only [F']
        rw [h_deriv_rho, h_deriv_sigma]
        calc ∑ j, gradient' f (Y t z) j * (-ρ * x j + σ' * z j)
            = ∑ j, (gradient' f (Y t z) j * (-ρ * x j) + gradient' f (Y t z) j * (σ' * z j)) := by
              apply Finset.sum_congr rfl; intro i _; ring
          _ = ∑ j, gradient' f (Y t z) j * (-ρ * x j) + ∑ j, gradient' f (Y t z) j * (σ' * z j) :=
              Finset.sum_add_distrib
          _ = ∑ j, (-ρ) * (x j * gradient' f (Y t z) j) + ∑ j, σ' * (z j * gradient' f (Y t z) j) := by
              congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
          _ = (-ρ) * ∑ j, x j * gradient' f (Y t z) j + σ' * ∑ j, z j * gradient' f (Y t z) j := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
          _ = -ρ * ∑ i, x i * gradient' f (Y t z) i + σ' * ∑ i, z i * gradient' f (Y t z) i := by ring
      have h_int_eq : ∫ z, F' t z ∂γn = ∫ z, (-ρ * ∑ i, x i * gradient' f (Y t z) i +
          σ' * ∑ i, z i * gradient' f (Y t z) i) ∂γn := by
        congr 1; ext z; exact hF'_eq z
      rw [h_int_eq]
      exact h

    have h_deriv_eq_int : deriv (fun s => ∫ z, F s z ∂γn) t = ∫ z, F' t z ∂γn :=
      h_hasDerivAt.deriv

    have h_ou_eq_int : ∀ s, 0 < s → ornsteinUhlenbeck' n s f x = ∫ z, F s z ∂γn := fun s hs => by
      simp only [ornsteinUhlenbeck', gaussianNoiseOp, F, Y]
      congr 1; ext z; congr 1; ext j
      have h_exp : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by rw [sq, ← Real.exp_add]; ring_nf
      rw [h_exp]

    have h_eventually_eq : (fun s => ornsteinUhlenbeck' n s f x) =ᶠ[nhds t] fun s => ∫ z, F s z ∂γn := by
      have hε : 0 < t / 2 := by linarith
      filter_upwards [Metric.ball_mem_nhds t hε] with s hs
      have hs_pos : 0 < s := by
        simp only [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hs
        have : |s - t| < t / 2 := hs
        rw [abs_sub_lt_iff] at this; linarith
      exact h_ou_eq_int s hs_pos

    rw [h_eventually_eq.deriv_eq, h_deriv_eq_int]
    simp_rw [hF'_at_t]

  rw [← h_rhs, h_deriv_formula]


end Gaussian
