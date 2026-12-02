import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.Borell.GradientBounds.Support

/-!
# Continuity of the gradient of `G_i`

For `G_i(x, y) = Φ((v_t(x) - ρ w_t(y))/σ) · ∂ᵢ(P_t g)(y)`, with `v_t = v_t t f`,
`w_t = v_t t g` and `σ = √(1 - ρ²)`, the integrand of the second term of
`dR_t/dt`, both partial gradients are continuous in `(x, y)` (`G_i_gradient_continuous`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n r : ℕ}

open Classical

/-- For `t > 0`, `C³` functions `f, g` with values in `(0, 1)` and polynomially growing gradients
(and Hessian of `g`), and assuming continuity of `v_t f`, `v_t g`, their gradients, and the
gradient and Hessian of `P_t g`: both partial gradients `∂ₓⱼ G_i` and `∂_{yⱼ} G_i` of
`G_i(x, y) = Φ((v_t f(x) - ρ v_t g(y))/σ) · ∂ᵢ(P_t g)(y)`, `σ = √(1 - ρ²)`, are continuous in
`(x, y)`. -/
lemma G_i_gradient_continuous {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    -- Hessian growth of `g` (for differentiability of `∂ᵢ(P_t g)`)
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' g z i) y j‖ ≤ C * (1 + ‖y‖^m))
    -- Continuity of the gradient and Hessian of `P_t g`
    (hPtg_grad_cont : ∀ i, Continuous (fun y => gradient' (ornsteinUhlenbeck' n t g) y i))
    (hPtg_hess_cont : ∀ i j, Continuous (fun y => gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) y j))
    -- Continuity of `v_t f`, `v_t g` and their gradients
    (hv_cont : Continuous (v_t t f))
    (hw_cont : Continuous (v_t t g))
    (hv_grad_cont : ∀ i, Continuous (fun x => gradient' (v_t t f) x i))
    (hw_grad_cont : ∀ i, Continuous (fun y => gradient' (v_t t g) y i)) :
    let σ := Real.sqrt (1 - ρ^2)
    let G_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
      stdNormalCDF ((v_t t f x - ρ * v_t t g y) / σ) *
      gradient' (ornsteinUhlenbeck' n t g) y i
    ∀ i j, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
             gradient' (fun x' => G_i i x' p.2) p.1 j) ∧
           Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
             gradient' (fun y' => G_i i p.1 y') p.2 j) := by
  intro σ G_i i j
  constructor
  -- x-gradient: with `arg = (v_t f(x) - ρ v_t g(y))/σ` and `H = ∂ᵢ(P_t g)`, which does not
  -- depend on `x`: `∂ₓⱼ G_i = φ(arg) (1/σ) ∂ⱼv_t f(x) H(y)`
  · let arg := fun (x : Fin n → ℝ) (y : Fin n → ℝ) => (v_t t f x - ρ * v_t t g y) / σ
    let grad_x_formula := fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      stdNormalPDF (arg p.1 p.2) * (1/σ) * gradient' (v_t t f) p.1 j *
        gradient' (ornsteinUhlenbeck' n t g) p.2 i
    have h_formula_cont : Continuous grad_x_formula := by
      simpa only [grad_x_formula, arg] using
        continuous_G_x_formula f g i j hv_cont hw_cont (hv_grad_cont j) (hPtg_grad_cont i)
    -- The gradient equals this formula, by the chain rule
    have h_grad_eq : ∀ p, gradient' (fun x' => G_i i x' p.2) p.1 j = grad_x_formula p := by
      intro p
      simp only [grad_x_formula, arg, G_i]
      let inner := fun x' : Fin n → ℝ => (v_t t f x' - ρ * v_t t g p.2) / σ
      let c := gradient' (ornsteinUhlenbeck' n t g) p.2 i
      have h_vtf_diff : DifferentiableAt ℝ (v_t t f) p.1 := by
        have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
        exact differentiable_v_t f t hf hf_interior ht hf_smooth2 hf_grad_growth p.1
      have h_inner_diff : DifferentiableAt ℝ inner p.1 := by
        simp only [inner]
        apply DifferentiableAt.mul_const
        apply DifferentiableAt.sub h_vtf_diff (differentiableAt_const _)
      have h_cdf_diff : DifferentiableAt ℝ stdNormalCDF (inner p.1) :=
        (stdNormalCDF_hasDerivAt (inner p.1)).differentiableAt
      have h_comp_diff : DifferentiableAt ℝ (stdNormalCDF ∘ inner) p.1 :=
        h_cdf_diff.comp p.1 h_inner_diff
      have h_grad_mul : gradient' (fun x' => (stdNormalCDF ∘ inner) x' * c) p.1 =
          c • gradient' (stdNormalCDF ∘ inner) p.1 :=
        gradient_mul_const' (stdNormalCDF ∘ inner) c p.1 h_comp_diff
      have h_grad_comp : gradient' (stdNormalCDF ∘ inner) p.1 j =
          deriv stdNormalCDF (inner p.1) * gradient' inner p.1 j :=
        gradient_comp stdNormalCDF inner p.1 j h_cdf_diff h_inner_diff
      have h_deriv_cdf : deriv stdNormalCDF (inner p.1) = stdNormalPDF (inner p.1) :=
        stdNormalCDF_deriv' (inner p.1)
      -- `∂ⱼ arg = (1/σ) ∂ⱼ v_t f`
      have h_grad_inner : gradient' inner p.1 j = (1/σ) * gradient' (v_t t f) p.1 j := by
        simp only [inner]
        have h_sub_diff : DifferentiableAt ℝ (fun x' => v_t t f x' - ρ * v_t t g p.2) p.1 :=
          h_vtf_diff.sub (differentiableAt_const _)
        have h_div : ∀ x', (v_t t f x' - ρ * v_t t g p.2) / σ = σ⁻¹ * (v_t t f x' - ρ * v_t t g p.2) := by
          intro x'; ring
        simp_rw [h_div]
        rw [gradient_eq_fderiv j (h_sub_diff.const_mul σ⁻¹)]
        rw [fderiv_const_mul h_sub_diff]
        simp only [smul_apply, smul_eq_mul]
        have h_fderiv_sub : fderiv ℝ (fun x' => v_t t f x' - ρ * v_t t g p.2) p.1 =
            fderiv ℝ (v_t t f) p.1 := by
          have heq : (fun x' => v_t t f x' - ρ * v_t t g p.2) = (fun x' => v_t t f x') - (fun _ => ρ * v_t t g p.2) := by
            ext x'; simp
          rw [heq, fderiv_sub h_vtf_diff (differentiableAt_const _)]
          simp only [fderiv_const_apply, sub_zero]
        rw [h_fderiv_sub, ← gradient_eq_fderiv j h_vtf_diff]
        ring
      have h_func_eq : (fun x' => stdNormalCDF ((v_t t f x' - ρ * v_t t g p.2) / σ) *
              gradient' (ornsteinUhlenbeck' n t g) p.2 i) =
          (fun x' => (stdNormalCDF ∘ inner) x' * c) := by
        ext x'; simp only [inner, c, Function.comp_apply]
      rw [h_func_eq]
      have h_step1 : gradient' (fun x' => (stdNormalCDF ∘ inner) x' * c) p.1 j =
          (c • gradient' (stdNormalCDF ∘ inner) p.1) j := by
        rw [h_grad_mul]
      rw [h_step1]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h_grad_comp, h_deriv_cdf, h_grad_inner]
      simp only [inner, c]
      ring
    convert h_formula_cont using 1
    ext p
    exact h_grad_eq p
  -- y-gradient: `∂_{yⱼ} G_i = φ(arg) (-ρ/σ) ∂ⱼv_t g(y) H(y) + Φ(arg) ∂ⱼH(y)`
  · let arg := fun (x : Fin n → ℝ) (y : Fin n → ℝ) => (v_t t f x - ρ * v_t t g y) / σ
    let grad_y_formula := fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      stdNormalPDF (arg p.1 p.2) * (-ρ/σ) * gradient' (v_t t g) p.2 j *
        gradient' (ornsteinUhlenbeck' n t g) p.2 i +
      stdNormalCDF (arg p.1 p.2) *
        gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) p.2 j
    have h_formula_cont : Continuous grad_y_formula := by
      simpa only [grad_y_formula, arg] using
        continuous_G_y_formula f g i j hv_cont hw_cont (hw_grad_cont j)
          (hPtg_grad_cont i) (hPtg_hess_cont i j)
    -- The gradient equals this formula, by the chain and product rules
    have h_grad_eq : ∀ p, gradient' (fun y' => G_i i p.1 y') p.2 j = grad_y_formula p := by
      intro p
      simp only [grad_y_formula, arg, G_i]
      let inner := fun y' : Fin n → ℝ => (v_t t f p.1 - ρ * v_t t g y') / σ
      let Φ_part := fun y' => stdNormalCDF (inner y')
      let H := fun y' => gradient' (ornsteinUhlenbeck' n t g) y' i
      have h_vtg_diff : DifferentiableAt ℝ (v_t t g) p.2 := by
        have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
        exact differentiable_v_t g t hg hg_interior ht hg_smooth2 hg_grad_growth p.2
      have h_inner_diff : DifferentiableAt ℝ inner p.2 := by
        simp only [inner]
        apply DifferentiableAt.mul_const
        apply (differentiableAt_const _).sub (h_vtg_diff.const_mul ρ)
      have h_cdf_diff : DifferentiableAt ℝ stdNormalCDF (inner p.2) :=
        (stdNormalCDF_hasDerivAt (inner p.2)).differentiableAt
      have h_Φ_diff : DifferentiableAt ℝ Φ_part p.2 :=
        h_cdf_diff.comp p.2 h_inner_diff
      have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) :=
        unit_interval_growth g hg
      have hPtg_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t g) :=
        ornsteinUhlenbeck'_contDiff g t (hg_smooth.of_le (by norm_num)) hg_growth hg_grad_growth hg_hess_growth
      have h_H_diff : DifferentiableAt ℝ H p.2 :=
        ornsteinUhlenbeck'_gradient_differentiable g t hPtg_c2 p.2 i
      -- Product rule
      have h_prod_diff : DifferentiableAt ℝ (fun y' => Φ_part y' * H y') p.2 :=
        h_Φ_diff.mul h_H_diff
      have h_prod_rule : gradient' (fun y' => Φ_part y' * H y') p.2 j =
          gradient' Φ_part p.2 j * H p.2 + Φ_part p.2 * gradient' H p.2 j :=
        gradient_mul Φ_part H p.2 j h_Φ_diff h_H_diff
      -- Chain rule for `Φ ∘ arg`
      have h_Φ_grad : gradient' Φ_part p.2 j = deriv stdNormalCDF (inner p.2) * gradient' inner p.2 j :=
        gradient_comp stdNormalCDF inner p.2 j h_cdf_diff h_inner_diff
      have h_deriv_cdf : deriv stdNormalCDF (inner p.2) = stdNormalPDF (inner p.2) :=
        stdNormalCDF_deriv' (inner p.2)
      -- `∂ⱼ arg = (-ρ/σ) ∂ⱼ v_t g`
      have h_grad_inner : gradient' inner p.2 j = (-ρ/σ) * gradient' (v_t t g) p.2 j := by
        simp only [inner]
        have h_div_eq : (fun y' : Fin n → ℝ => (v_t t f p.1 - ρ * v_t t g y') / σ) =
            fun y' => σ⁻¹ * (v_t t f p.1 - ρ * v_t t g y') := by ext y'; ring
        rw [h_div_eq]
        let sub_fn := fun y' : Fin n → ℝ => v_t t f p.1 - ρ * v_t t g y'
        have h_sub_diff : DifferentiableAt ℝ sub_fn p.2 :=
          (differentiableAt_const _).sub (h_vtg_diff.const_mul ρ)
        rw [gradient_eq_fderiv j (h_sub_diff.const_mul σ⁻¹)]
        rw [fderiv_const_mul h_sub_diff]
        simp only [smul_apply, smul_eq_mul, sub_fn]
        have h_fderiv_eq : fderiv ℝ sub_fn p.2 = -ρ • fderiv ℝ (v_t t g) p.2 := by
          have h_eq : sub_fn = (fun _ => v_t t f p.1) - (fun y' => ρ * v_t t g y') := rfl
          have h_fderiv_sub := fderiv_sub (differentiableAt_const (v_t t f p.1)) (h_vtg_diff.const_mul ρ)
          have h_congr : fderiv ℝ sub_fn p.2 = fderiv ℝ ((fun _ => v_t t f p.1) - (fun y' => ρ * v_t t g y')) p.2 := by
            congr 1
          rw [h_congr, h_fderiv_sub]
          simp only [fderiv_const_apply]
          rw [fderiv_const_mul h_vtg_diff]
          ext v
          simp only [smul_apply, smul_eq_mul, zero_sub,
                     neg_apply, neg_mul]
        rw [h_fderiv_eq]
        simp only [smul_apply, smul_eq_mul]
        rw [← gradient_eq_fderiv j h_vtg_diff]
        ring
      have h_func_eq : (fun y' => stdNormalCDF ((v_t t f p.1 - ρ * v_t t g y') / σ) *
              gradient' (ornsteinUhlenbeck' n t g) y' i) =
          (fun y' => Φ_part y' * H y') := by
        ext y'; simp only [Φ_part, H, inner]
      rw [h_func_eq, h_prod_rule]
      simp only [Φ_part, H, inner]
      rw [h_Φ_grad, h_deriv_cdf, h_grad_inner]
      ring
    convert h_formula_cont using 1
    ext p
    exact h_grad_eq p

end Gaussian
