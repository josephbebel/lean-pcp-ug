import Gaussian.Borell.RtDeriv.CombinedIBP
import Gaussian.Borell.GradientBounds.Arithmetic
import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.Borell.GradientBounds.FStructural
import Gaussian.Borell.GradientBounds.FPoly
import Gaussian.Borell.GradientBounds.FContinuity
import Gaussian.Borell.GradientBounds.Vt
import Gaussian.Borell.GradientBounds.GStructural
import Gaussian.Borell.GradientBounds.GPoly
import Gaussian.Borell.GradientBounds.GContinuity
import Gaussian.Borell.RtDeriv.Integrability
import Gaussian.Borell.RtDeriv.Term1
import Gaussian.Borell.RtDeriv.Term2

/-!
# The integration-by-parts identity for `dR_t/dt`

`borell_IBP_identity` converts the chain-rule form of `dR_t/dt` into
`(ρ/(2π√(1-ρ²))) E_ρ[exp(-Q) |∇v_t - ∇w_t|²]`, by applying `borell_IBP_term1` and
`borell_IBP_term2` and combining them with `borell_IBP_combine`. This is the computation
(2.2)–(2.5) in the proof of Lemma 2.2 of Mossel–Neeman, *Robust optimality of Gaussian noise
stability*.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- The regularity facts used by `borell_IBP_term1`, derived from the hypotheses on `f` and `g`:
`f` and `g` take values in `(0, 1)`, and for `t > 0` the gradient and Hessian of the
Ornstein–Uhlenbeck semigroup `P_t f` grow polynomially, and the partial derivatives `∂ᵢ(P_t f)`
and the diagonal Hessian entries `∂ᵢ∂ᵢ(P_t f)` are continuous. Applied with `f` and `g` exchanged it gives the same facts for `P_t g`. -/
lemma borell_IBP_term1_hypotheses {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (εf : ℝ) (hεf : 0 < εf)
    (hf_uniform_interior : ∀ x, εf ≤ f x ∧ f x ≤ 1 - εf)
    (εg : ℝ) (hεg : 0 < εg)
    (hg_uniform_interior : ∀ x, εg ≤ g x ∧ g x ≤ 1 - εg)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (ht : 0 < t) :
    -- Interior bounds
    (∀ x, 0 < f x ∧ f x < 1) ∧
    (∀ x, 0 < g x ∧ g x < 1) ∧
    -- polynomial growth of `∇(P_t f)`
    (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i, ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ ≤ C * (1 + ‖x‖^m)) ∧
    -- polynomial growth of the Hessian of `P_t f`
    (∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x i j, ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖ ≤ C * (1 + ‖x‖^m)) ∧
    -- continuity of `∂ᵢ∂ᵢ(P_t f)`
    (∀ i, Continuous (fun x => gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x i)) ∧
    -- continuity of `∂ᵢ(P_t f)`
    (∀ i, Continuous (fun x => gradient' (ornsteinUhlenbeck' n t f) x i)) := by
  constructor
  · intro x
    have h := hf_uniform_interior x
    exact ⟨lt_of_lt_of_le hεf h.1, lt_of_le_of_lt h.2 (by linarith)⟩
  constructor
  · intro x
    have h := hg_uniform_interior x
    exact ⟨lt_of_lt_of_le hεg h.1, lt_of_le_of_lt h.2 (by linarith)⟩
  constructor
  · obtain ⟨C, m, hC, hm, hbound⟩ := hf_grad_growth
    obtain ⟨C', hC'_gt_one, hbound'⟩ := gradient_ornsteinUhlenbeck'_polynomial_growth t ht f hf
      (hf_smooth.of_le (by norm_num)) C m hC hm hbound
    exact ⟨C', m, by linarith, hm, fun x i => hbound' i x⟩
  constructor
  · obtain ⟨C, m, hC, hm, hbound⟩ := hf_hess_growth
    obtain ⟨C', hC'_pos, hbound'⟩ := hessian_ornsteinUhlenbeck'_polynomial_growth t ht f hf
      hf_smooth hf_grad_growth C m hC hm hbound
    exact ⟨C', m, hC'_pos, hm, fun x i j => hbound' i j x⟩
  constructor
  · intro i
    exact hessian_ornsteinUhlenbeck'_continuous t ht f hf hf_smooth hf_grad_growth hf_hess_growth i
  · intro i
    exact gradient_ornsteinUhlenbeck'_continuous t ht f hf (hf_smooth.of_le (by norm_num))
      hf_grad_growth i

/-- The integration-by-parts identity for `dR_t/dt`, equations (2.2)–(2.5) in the proof of
Lemma 2.2 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*: for `0 < ρ < 1`,
`t > 0` and `f`, `g` as in `deriv_R_t_formula`,

  `E_ρ[Φ((w_t - ρv_t)/σ) ∂_t P_t f(X)] + E_ρ[Φ((v_t - ρw_t)/σ) ∂_t P_t g(Y)]`
    `= (ρ/(2πσ)) E_ρ[exp(-Q(v_t, w_t)) |∇v_t - ∇w_t|²]`,

with `σ = √(1-ρ²)`, `v_t = Φ⁻¹ ∘ P_t f`, `w_t = Φ⁻¹ ∘ P_t g`. The two terms on the left are the
chain-rule terms `E[∂J/∂u · ∂_t P_t f]` and `E[∂J/∂v · ∂_t P_t g]`. The proof rewrites them with
`borell_IBP_term1` and `borell_IBP_term2` (Gaussian integration by parts against the
Ornstein–Uhlenbeck generator, after conditioning) and combines them with `borell_IBP_combine`. -/
lemma borell_IBP_identity {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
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
    let σ := Real.sqrt (1 - ρ^2)
    -- `E[∂J/∂u · ∂_t P_t f]`
    let term1 := ∫ xy, stdNormalCDF ((v_t t g (y_coords xy) - ρ * v_t t f (x_coords xy)) / σ) *
                       deriv (fun s => ornsteinUhlenbeck' n s f (x_coords xy)) t ∂μn
    -- `E[∂J/∂v · ∂_t P_t g]`
    let term2 := ∫ xy, stdNormalCDF ((v_t t f (x_coords xy) - ρ * v_t t g (y_coords xy)) / σ) *
                       deriv (fun s => ornsteinUhlenbeck' n s g (y_coords xy)) t ∂μn
    -- `∑ i, (∇v_i - ∇w_i)²` is the squared Euclidean norm; `‖∇v - ∇w‖²` would use the sup
    -- norm on `Fin n → ℝ`
    term1 + term2 =
      (ρ / (2 * Real.pi * σ)) *
      ∫ xy, Real.exp (-((v_t t f (x_coords xy))^2 + (v_t t g (y_coords xy))^2 -
               2*ρ*(v_t t f (x_coords xy))*(v_t t g (y_coords xy))) / (2*(1 - ρ^2))) *
            (∑ i, (gradient' (v_t t f) (x_coords xy) i -
                   gradient' (v_t t g) (y_coords xy) i)^2) ∂μn := by
  /-
  Outline:
  1. `borell_IBP_term1`: `term1 = (ρ/σ) E[φ((w-ρv)/σ) φ(v) ⟨∇v, ∇v - ∇w⟩]`.
  2. `borell_IBP_term2`: `term2 = -(ρ/σ) E[φ((v-ρw)/σ) φ(w) ⟨∇w, ∇v - ∇w⟩]`.
  3. `borell_IBP_combine`: by `φ((w-ρv)/σ) φ(v) = φ((v-ρw)/σ) φ(w) = (2π)⁻¹ exp(-Q)` the sum is
     `(ρ/(2πσ)) E[exp(-Q) |∇v - ∇w|²]`.
  -/
  intro μn x_coords y_coords σ term1 term2
  have hρ_pos := hρ.1
  have hρ_lt_1 := hρ.2
  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ_lt_1⟩
  have hσ_pos : 0 < σ := by
    simp only [σ]
    apply Real.sqrt_pos_of_pos
    have : ρ^2 < 1 := (sq_lt_one_iff_abs_lt_one ρ).mpr hρ_abs
    linarith
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos
  have h1_sub_ρ2_pos : 0 < 1 - ρ^2 := by nlinarith [hρ_abs, sq_nonneg ρ]
  have hσ_sq : σ^2 = 1 - ρ^2 := Real.sq_sqrt (le_of_lt h1_sub_ρ2_pos)

  let v := fun xy => v_t t f (x_coords xy)
  let w := fun xy => v_t t g (y_coords xy)

  let grad_v := fun xy => gradient' (v_t t f) (x_coords xy)
  let grad_w := fun xy => gradient' (v_t t g) (y_coords xy)

  let rhs_integrand := fun xy =>
    Real.exp (-((v xy)^2 + (w xy)^2 - 2*ρ*(v xy)*(w xy)) / (2*(1 - ρ^2))) *
    ‖grad_v xy - grad_w xy‖^2

  -- Step 1: `borell_IBP_term1`

  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεf (hf_uniform_interior x).1,
     lt_of_le_of_lt (hf_uniform_interior x).2 (by linarith)⟩
  have hg_interior : ∀ x, 0 < g x ∧ g x < 1 := fun x =>
    ⟨lt_of_lt_of_le hεg (hg_uniform_interior x).1,
     lt_of_le_of_lt (hg_uniform_interior x).2 (by linarith)⟩

  have h_term1 : term1 =
      (ρ / σ) * ∫ xy, stdNormalPDF ((w xy - ρ * v xy) / σ) * stdNormalPDF (v xy) *
        (∑ i, grad_v xy i * (grad_v xy i - grad_w xy i)) ∂μn := by
    have h_hyps := borell_IBP_term1_hypotheses f g t ρ hρ hf εf hεf hf_uniform_interior
      εg hεg hg_uniform_interior hf_smooth hf_grad_growth hf_hess_growth ht
    obtain ⟨_, _, hPt_grad_bound, hPt_hess_bound, hPt_hess_cont, hPt_grad_cont⟩ := h_hyps

    have hf_meas : Measurable f := hf_smooth.continuous.measurable
    have hg_meas : Measurable g := hg_smooth.continuous.measurable

    have h_drift_int := drift_term_integrable f g t ρ hρ hf hg hf_interior hg_interior
      ht (hf_smooth.of_le (by norm_num)) (hg_smooth.of_le (by norm_num)) hf_meas hg_meas
      hf_grad_growth hPt_grad_bound

    have h_laplacian_int := laplacian_term_integrable f g t ρ hρ hf hg hf_interior hg_interior
      ht hf_smooth (hg_smooth.of_le (by norm_num)) hf_meas hg_meas hf_grad_growth hf_hess_growth
      hPt_hess_bound

    have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m) := by
      use 1, 0; refine ⟨by linarith, le_refl 0, fun y => ?_⟩
      have h := hf y
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      have h1 : (1 : ℝ) * (1 + ‖y‖^(0 : ℝ)) = 1 + 1 := by simp [Real.rpow_zero]
      calc f y ≤ 1 := h.2
        _ ≤ 1 + 1 := by linarith
        _ = 1 * (1 + ‖y‖^(0 : ℝ)) := h1.symm
    have hPt_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t f) :=
      ornsteinUhlenbeck'_contDiff f t hf_smooth hf_growth hf_grad_growth hf_hess_growth

    have hv_grad_bound := v_t_gradient_poly_bound f t hf εf hεf hεf_half hf_uniform_interior
      ht (hf_smooth.of_le (by norm_num)) hf_meas hf_grad_growth
    have hw_grad_bound := v_t_gradient_poly_bound g t hg εg hεg hεg_half hg_uniform_interior
      ht (hg_smooth.of_le (by norm_num)) hg_meas hg_grad_growth

    have hF_grad_bound := F_i_gradient_poly_bound f g t ρ hρ hf hg hf_interior hg_interior
      ht (hf_smooth.of_le (by norm_num)) (hg_smooth.of_le (by norm_num)) hf_grad_growth hg_grad_growth
      hPt_c2 hPt_grad_bound hPt_hess_bound hv_grad_bound hw_grad_bound

    have hv_cont := v_t_continuous f t hf hf_interior (hf_smooth.of_le (by norm_num)) hf_meas
    have hw_cont := v_t_continuous g t hg hg_interior (hg_smooth.of_le (by norm_num)) hg_meas

    have hv_grad_cont := fun i => v_t_gradient_continuous f t hf hf_interior ht
      (hf_smooth.of_le (by norm_num)) hf_meas hf_grad_growth i
    have hw_grad_cont := fun i => v_t_gradient_continuous g t hg hg_interior ht
      (hg_smooth.of_le (by norm_num)) hg_meas hg_grad_growth i

    have hPt_hess_cont_all : ∀ i j, Continuous (fun x => gradient' (fun y =>
        gradient' (ornsteinUhlenbeck' n t f) y i) x j) := fun i j =>
      continuous_hessian_ornsteinUhlenbeck' f t hf hf_smooth hf_hess_growth ht hf_grad_growth i j

    have hF_grad_cont := F_i_gradient_continuous f g t ρ hf hg hf_interior hg_interior
      ht hf_smooth hg_smooth hf_grad_growth hg_grad_growth hf_hess_growth
      hPt_grad_cont hPt_hess_cont_all hv_cont hw_cont hv_grad_cont hw_grad_cont

    exact borell_IBP_term1 f g t ρ hρ hf hg hf_interior hg_interior hf_smooth hg_smooth
      hf_grad_growth hg_grad_growth hf_hess_growth hf_third_growth ht
      hPt_grad_bound hPt_hess_bound hPt_hess_cont hPt_grad_cont
      h_drift_int h_laplacian_int hF_grad_bound hF_grad_cont

  -- Step 2: `borell_IBP_term2`
  have h_term2 : term2 =
      -(ρ / σ) * ∫ xy, stdNormalPDF ((v xy - ρ * w xy) / σ) * stdNormalPDF (w xy) *
        (∑ i, grad_w xy i * (grad_v xy i - grad_w xy i)) ∂μn := by

    have h_hyps_g := borell_IBP_term1_hypotheses g f t ρ hρ hg εg hεg hg_uniform_interior
      εf hεf hf_uniform_interior hg_smooth hg_grad_growth hg_hess_growth ht
    obtain ⟨_, _, hPtg_grad_bound, hPtg_hess_bound, hPtg_hess_cont, hPtg_grad_cont⟩ := h_hyps_g

    have hf_meas : Measurable f := hf_smooth.continuous.measurable
    have hg_meas : Measurable g := hg_smooth.continuous.measurable

    have h_drift_int_g := drift_term_integrable_g f g t ρ hρ hf hg hf_interior hg_interior
      ht (hf_smooth.of_le (by norm_num)) (hg_smooth.of_le (by norm_num)) hf_meas hg_meas
      hg_grad_growth hPtg_grad_bound

    have h_laplacian_int_g := laplacian_term_integrable_g f g t ρ hρ hf hg hf_interior hg_interior
      ht (hf_smooth.of_le (by norm_num)) hg_smooth hf_meas hg_meas hg_grad_growth hg_hess_growth
      hPtg_hess_bound

    have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) := by
      use 1, 0; refine ⟨by linarith, le_refl 0, fun y => ?_⟩
      have h := hg y
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      have h1 : (1 : ℝ) * (1 + ‖y‖^(0 : ℝ)) = 1 + 1 := by simp [Real.rpow_zero]
      calc g y ≤ 1 := h.2
        _ ≤ 1 + 1 := by linarith
        _ = 1 * (1 + ‖y‖^(0 : ℝ)) := h1.symm

    have hPtg_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t g) :=
      ornsteinUhlenbeck'_contDiff g t hg_smooth hg_growth hg_grad_growth hg_hess_growth

    have hv_grad_bound := v_t_gradient_poly_bound f t hf εf hεf hεf_half hf_uniform_interior
      ht (hf_smooth.of_le (by norm_num)) hf_meas hf_grad_growth
    have hw_grad_bound := v_t_gradient_poly_bound g t hg εg hεg hεg_half hg_uniform_interior
      ht (hg_smooth.of_le (by norm_num)) hg_meas hg_grad_growth

    have hG_grad_bound := G_i_gradient_poly_bound f g t ρ hρ hf hg hf_interior hg_interior
      ht (hf_smooth.of_le (by norm_num)) (hg_smooth.of_le (by norm_num)) hf_grad_growth hg_grad_growth
      hPtg_c2 hPtg_grad_bound hPtg_hess_bound hv_grad_bound hw_grad_bound

    have hv_cont := v_t_continuous f t hf hf_interior (hf_smooth.of_le (by norm_num)) hf_meas
    have hw_cont := v_t_continuous g t hg hg_interior (hg_smooth.of_le (by norm_num)) hg_meas

    have hv_grad_cont := fun i => v_t_gradient_continuous f t hf hf_interior ht
      (hf_smooth.of_le (by norm_num)) hf_meas hf_grad_growth i
    have hw_grad_cont := fun i => v_t_gradient_continuous g t hg hg_interior ht
      (hg_smooth.of_le (by norm_num)) hg_meas hg_grad_growth i

    have hPtg_hess_cont_all : ∀ i j, Continuous (fun y => gradient' (fun z =>
        gradient' (ornsteinUhlenbeck' n t g) z i) y j) := fun i j =>
      continuous_hessian_ornsteinUhlenbeck' g t hg hg_smooth hg_hess_growth ht hg_grad_growth i j

    have hG_grad_cont := G_i_gradient_continuous f g t ρ hf hg hf_interior hg_interior
      ht hf_smooth hg_smooth hf_grad_growth hg_grad_growth hg_hess_growth
      hPtg_grad_cont hPtg_hess_cont_all hv_cont hw_cont hv_grad_cont hw_grad_cont

    exact borell_IBP_term2 f g t ρ hρ hf hg hf_interior hg_interior hf_smooth hg_smooth
      hf_grad_growth hg_grad_growth hg_hess_growth hg_third_growth ht
      hPtg_grad_bound hPtg_hess_bound hPtg_hess_cont hPtg_grad_cont
      h_drift_int_g h_laplacian_int_g hG_grad_bound hG_grad_cont

  -- Step 3: `borell_IBP_combine`
  rw [h_term1, h_term2]


  have h_combine := borell_IBP_combine f g t ρ hρ hf hg
                      εf hεf hεf_half hf_uniform_interior
                      εg hεg hεg_half hg_uniform_interior
                      hf_smooth hg_smooth hf_grad_growth hg_grad_growth
                      hf_hess_growth hg_hess_growth hf_third_growth hg_third_growth ht
  simp only [μn, x_coords, y_coords, σ, v, w, grad_v, grad_w] at h_combine ⊢

  rw [neg_mul]
  rw [← sub_eq_add_neg]

  exact h_combine
end Gaussian
