import Gaussian.Borell.GradientBounds.DifferentialRules
import Gaussian.Borell.GradientBounds.Support

/-!
# Continuity of the gradient of `F_i`

For `F_i(x, y) = Φ((w_t(y) - ρ v_t(x))/σ) · ∂ᵢ(P_t f)(x)`, where `v_t = v_t t f`,
`w_t = v_t t g` and `σ = √(1 - ρ²)`, both partial gradients are
continuous in `(x, y)` (`F_i_gradient_continuous`). They are computed explicitly by the chain
and product rules.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n r : ℕ}

open Classical

/-- For `t > 0`, `C³` functions `f, g` with values in `(0, 1)` and polynomially growing gradients
(and Hessian of `f`), and assuming continuity of `v_t f`, `v_t g`, their gradients, and the
gradient and Hessian of `P_t f`: both partial gradients `∂ₓⱼ F_i` and `∂_{yⱼ} F_i` of
`F_i(x, y) = Φ((v_t g(y) - ρ v_t f(x))/σ) · ∂ᵢ(P_t f)(x)`, `σ = √(1 - ρ²)`, are continuous in
`(x, y)`. -/
lemma F_i_gradient_continuous {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    -- Hessian growth of `f` (for differentiability of `∂ᵢ(P_t f)`)
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' f z i) y j‖ ≤ C * (1 + ‖y‖^m))
    -- Continuity of the gradient and Hessian of `P_t f`
    (hPt_grad_cont : ∀ i, Continuous (fun x => gradient' (ornsteinUhlenbeck' n t f) x i))
    (hPt_hess_cont : ∀ i j, Continuous (fun x => gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j))
    -- Continuity of `v_t f`, `v_t g` and their gradients
    (hv_cont : Continuous (v_t t f))
    (hw_cont : Continuous (v_t t g))
    (hv_grad_cont : ∀ i, Continuous (fun x => gradient' (v_t t f) x i))
    (hw_grad_cont : ∀ i, Continuous (fun y => gradient' (v_t t g) y i)) :
    let σ := Real.sqrt (1 - ρ^2)
    let F_i := fun (i : Fin n) (x y : Fin n → ℝ) =>
      stdNormalCDF ((v_t t g y - ρ * v_t t f x) / σ) *
      gradient' (ornsteinUhlenbeck' n t f) x i
    ∀ i j, Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
             gradient' (fun x' => F_i i x' p.2) p.1 j) ∧
           Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
             gradient' (fun y' => F_i i p.1 y') p.2 j) := by
  intro σ F_i i j
  constructor
  · -- x-gradient: with `arg = (v_t g(y) - ρ v_t f(x))/σ` and `G = ∂ᵢ(P_t f)`,
    -- `∂ₓⱼ F_i = φ(arg) (-ρ/σ) ∂ⱼv_t f(x) G(x) + Φ(arg) ∂ⱼG(x)`
    let arg := fun (x : Fin n → ℝ) (y : Fin n → ℝ) => (v_t t g y - ρ * v_t t f x) / σ
    let grad_x_formula := fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      -- Term 1: derivative of CDF part times gradient' of O-U
      stdNormalPDF (arg p.1 p.2) * (-ρ/σ) * gradient' (v_t t f) p.1 j *
        gradient' (ornsteinUhlenbeck' n t f) p.1 i +
      -- Term 2: CDF times derivative of O-U gradient' (Hessian)
      stdNormalCDF (arg p.1 p.2) *
        gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) p.1 j
    have h_formula_cont : Continuous grad_x_formula := by
      simpa only [grad_x_formula, arg] using
        continuous_F_x_formula f g i j hv_cont hw_cont (hv_grad_cont j)
          (hPt_grad_cont i) (hPt_hess_cont i j)
    -- The gradient equals this formula, by the chain and product rules
    have h_grad_eq : ∀ p, gradient' (fun x' => F_i i x' p.2) p.1 j = grad_x_formula p := by
      intro p
      simp only [grad_x_formula, arg, F_i]
      let A := fun x' : Fin n → ℝ => stdNormalCDF ((v_t t g p.2 - ρ * v_t t f x') / σ)
      let B := fun x' : Fin n → ℝ => gradient' (ornsteinUhlenbeck' n t f) x' i
      let inner := fun x' : Fin n → ℝ => (v_t t g p.2 - ρ * v_t t f x') / σ
      have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
      have h_vtf_diff : DifferentiableAt ℝ (v_t t f) p.1 :=
        differentiable_v_t f t hf hf_interior ht hf_smooth2 hf_grad_growth p.1
      have h_inner_diff : DifferentiableAt ℝ inner p.1 := by
        simp only [inner]
        apply DifferentiableAt.mul_const
        apply DifferentiableAt.sub (differentiableAt_const _)
        exact (differentiableAt_const ρ).mul h_vtf_diff
      have h_cdf_diff : DifferentiableAt ℝ stdNormalCDF (inner p.1) :=
        (stdNormalCDF_hasDerivAt (inner p.1)).differentiableAt
      have h_A_diff : DifferentiableAt ℝ A p.1 := h_cdf_diff.comp p.1 h_inner_diff
      have h_B_diff : DifferentiableAt ℝ B p.1 := by
        simp only [B]
        exact differentiable_gradient_ornsteinUhlenbeck' f t i hf ht hf_smooth
          hf_grad_growth hf_hess_growth p.1
      -- Product rule
      have h_prod : gradient' (fun x' => A x' * B x') p.1 j =
          gradient' A p.1 j * B p.1 + A p.1 * gradient' B p.1 j :=
        gradient_mul A B p.1 j h_A_diff h_B_diff
      have h_func_eq : (fun x' => stdNormalCDF ((v_t t g p.2 - ρ * v_t t f x') / σ) *
              gradient' (ornsteinUhlenbeck' n t f) x' i) = (fun x' => A x' * B x') := by
        ext x'; simp only [A, B]
      rw [h_func_eq, h_prod]
      -- Chain rule for `Φ ∘ arg`
      have h_grad_A : gradient' A p.1 j = stdNormalPDF (inner p.1) * gradient' inner p.1 j := by
        have hA_eq : A = stdNormalCDF ∘ inner := by ext x'; simp only [A, inner, Function.comp_apply]
        rw [hA_eq]
        rw [gradient_comp stdNormalCDF inner p.1 j h_cdf_diff h_inner_diff]
        rw [stdNormalCDF_deriv' (inner p.1)]
      -- `∂ⱼ arg = (-ρ/σ) ∂ⱼ v_t f`
      have h_grad_inner : gradient' inner p.1 j = (-ρ/σ) * gradient' (v_t t f) p.1 j := by
        simp only [inner]
        have h_neg_mul_diff : DifferentiableAt ℝ (fun x' => -ρ * v_t t f x') p.1 :=
          (differentiableAt_const (-ρ)).mul h_vtf_diff
        have h_inner_eq : (fun x' => (v_t t g p.2 - ρ * v_t t f x') / σ) =
            (fun x' => σ⁻¹ * v_t t g p.2 + σ⁻¹ * (-ρ) * v_t t f x') := by
          ext x'; ring
        rw [h_inner_eq]
        have h_sum_diff : DifferentiableAt ℝ
            (fun x' => σ⁻¹ * v_t t g p.2 + σ⁻¹ * (-ρ) * v_t t f x') p.1 := by
          apply DifferentiableAt.add (differentiableAt_const _)
          exact (differentiableAt_const (σ⁻¹ * (-ρ))).mul h_vtf_diff
        rw [gradient_eq_fderiv j h_sum_diff]
        have h_fderiv_sum : fderiv ℝ (fun x' => σ⁻¹ * v_t t g p.2 + σ⁻¹ * (-ρ) * v_t t f x') p.1 =
            fderiv ℝ (fun x' => σ⁻¹ * (-ρ) * v_t t f x') p.1 := by
          let c : (Fin n → ℝ) → ℝ := fun _ => σ⁻¹ * v_t t g p.2
          let v : (Fin n → ℝ) → ℝ := fun x' => σ⁻¹ * (-ρ) * v_t t f x'
          have hc_diff : DifferentiableAt ℝ c p.1 := differentiableAt_const _
          have hv_diff : DifferentiableAt ℝ v p.1 := (differentiableAt_const (σ⁻¹ * (-ρ))).mul h_vtf_diff
          have h_eq : (fun x' => σ⁻¹ * v_t t g p.2 + σ⁻¹ * (-ρ) * v_t t f x') = c + v := rfl
          rw [h_eq, fderiv_add hc_diff hv_diff]
          simp only [c, v, fderiv_const_apply, zero_add]
        rw [h_fderiv_sum]
        rw [fderiv_const_mul h_vtf_diff]
        simp only [smul_apply, smul_eq_mul]
        rw [← gradient_eq_fderiv j h_vtf_diff]
        ring
      rw [h_grad_A, h_grad_inner]
      -- gradient' B = Hessian of P_t f
      have h_grad_B : gradient' B p.1 j =
          gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) p.1 j := by
        simp only [B]
      rw [h_grad_B]
      simp only [A, B, inner]
      ring
    convert h_formula_cont using 1
    ext p
    exact h_grad_eq p
  · -- y-gradient: `∂_{yⱼ} F_i = φ(arg) (1/σ) ∂ⱼv_t g(y) G(x)`
    let arg := fun (x : Fin n → ℝ) (y : Fin n → ℝ) => (v_t t g y - ρ * v_t t f x) / σ
    let grad_y_formula := fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
      stdNormalPDF (arg p.1 p.2) * (1/σ) *
      gradient' (v_t t g) p.2 j * gradient' (ornsteinUhlenbeck' n t f) p.1 i
    have h_formula_cont : Continuous grad_y_formula := by
      simpa only [grad_y_formula, arg] using
        continuous_F_y_formula f g i j hv_cont hw_cont (hw_grad_cont j) (hPt_grad_cont i)
    -- The gradient equals this formula, by the chain rule
    have h_grad_eq : ∀ p, gradient' (fun y' => F_i i p.1 y') p.2 j = grad_y_formula p := by
      intro p
      simp only [grad_y_formula, arg, F_i]
      let inner := fun y' : Fin n → ℝ => (v_t t g y' - ρ * v_t t f p.1) / σ
      let c := gradient' (ornsteinUhlenbeck' n t f) p.1 i
      have h_vtg_diff : DifferentiableAt ℝ (v_t t g) p.2 := by
        have hg_smooth2 : ContDiff ℝ 2 g := hg_smooth.of_le (by norm_num)
        exact differentiable_v_t g t hg hg_interior ht hg_smooth2 hg_grad_growth p.2
      have h_inner_diff : DifferentiableAt ℝ inner p.2 := by
        simp only [inner]
        apply DifferentiableAt.mul_const
        apply DifferentiableAt.sub h_vtg_diff (differentiableAt_const _)
      have h_cdf_diff : DifferentiableAt ℝ stdNormalCDF (inner p.2) :=
        (stdNormalCDF_hasDerivAt (inner p.2)).differentiableAt
      have h_comp_diff : DifferentiableAt ℝ (stdNormalCDF ∘ inner) p.2 :=
        h_cdf_diff.comp p.2 h_inner_diff
      have h_grad_mul : gradient' (fun y' => (stdNormalCDF ∘ inner) y' * c) p.2 =
          c • gradient' (stdNormalCDF ∘ inner) p.2 :=
        gradient_mul_const' (stdNormalCDF ∘ inner) c p.2 h_comp_diff
      have h_grad_comp : gradient' (stdNormalCDF ∘ inner) p.2 j =
          deriv stdNormalCDF (inner p.2) * gradient' inner p.2 j :=
        gradient_comp stdNormalCDF inner p.2 j h_cdf_diff h_inner_diff
      have h_deriv_cdf : deriv stdNormalCDF (inner p.2) = stdNormalPDF (inner p.2) :=
        stdNormalCDF_deriv' (inner p.2)
      -- `∂ⱼ arg = (1/σ) ∂ⱼ v_t g`
      have h_grad_inner : gradient' inner p.2 j = (1/σ) * gradient' (v_t t g) p.2 j := by
        simp only [inner]
        have h_sub_diff : DifferentiableAt ℝ (fun y' => v_t t g y' - ρ * v_t t f p.1) p.2 :=
          h_vtg_diff.sub (differentiableAt_const _)
        have h_div : ∀ y', (v_t t g y' - ρ * v_t t f p.1) / σ = σ⁻¹ * (v_t t g y' - ρ * v_t t f p.1) := by
          intro y'; ring
        simp_rw [h_div]
        rw [gradient_eq_fderiv j (h_sub_diff.const_mul σ⁻¹)]
        rw [fderiv_const_mul h_sub_diff]
        simp only [smul_apply, smul_eq_mul]
        have h_fderiv_sub : fderiv ℝ (fun y' => v_t t g y' - ρ * v_t t f p.1) p.2 =
            fderiv ℝ (v_t t g) p.2 := by
          have heq : (fun y' => v_t t g y' - ρ * v_t t f p.1) = (fun y' => v_t t g y') - (fun _ => ρ * v_t t f p.1) := by
            ext y'; simp
          rw [heq, fderiv_sub h_vtg_diff (differentiableAt_const _)]
          simp only [fderiv_const_apply, sub_zero]
        rw [h_fderiv_sub, ← gradient_eq_fderiv j h_vtg_diff]
        ring
      have h_func_eq : (fun y' => stdNormalCDF ((v_t t g y' - ρ * v_t t f p.1) / σ) *
              gradient' (ornsteinUhlenbeck' n t f) p.1 i) =
          (fun y' => (stdNormalCDF ∘ inner) y' * c) := by
        ext y'; simp only [inner, c, Function.comp_apply]
      rw [h_func_eq]
      have h_step1 : gradient' (fun y' => (stdNormalCDF ∘ inner) y' * c) p.2 j =
          (c • gradient' (stdNormalCDF ∘ inner) p.2) j := by
        rw [h_grad_mul]
      rw [h_step1]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h_grad_comp, h_deriv_cdf, h_grad_inner]
      simp only [inner, c]
      ring
    convert h_formula_cont using 1
    ext p
    exact h_grad_eq p

end Gaussian
