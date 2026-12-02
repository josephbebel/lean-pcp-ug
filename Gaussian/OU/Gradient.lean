import Gaussian.OU.Basic
import Gaussian.Borell.BivariateIBP.Differentiability
import Gaussian.Calculus.Gradient.Basic

/-!
# Regularity of the gradient of `P_t f`

For `[0,1]`-valued `C³` `f` whose gradient and Hessian have polynomial growth, each partial
derivative `x ↦ ∂ᵢ (P_t f) x` is `C¹`, and (for `t > 0`) differentiable.
-/

namespace Gaussian
open Gaussian
/-- For `[0,1]`-valued `C³` `f` whose gradient and Hessian have polynomial growth,
`x ↦ ∂ᵢ (P_t f)(x)` is `C¹`. -/
lemma contDiff_gradient_ornsteinUhlenbeck' {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (i : Fin n)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' f z i) y j‖ ≤ C * (1 + ‖y‖^m)) :
        ContDiff ℝ 1 (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) := by
  -- `P_t f` is `C²`
  have hf_growth := bounded_has_poly_growth f hf
  have hPt_c2 : ContDiff ℝ 2 (ornsteinUhlenbeck' n t f) :=
    ornsteinUhlenbeck'_contDiff f t hf_smooth hf_growth hf_grad_growth hf_hess_growth
  exact contDiff_one_gradient_component i hPt_c2

/-- For `t > 0` and `[0,1]`-valued `C³` `f` whose gradient and Hessian have polynomial growth,
`x ↦ ∂ᵢ (P_t f)(x)` is differentiable; the proof writes it as `e^{-t} P_t(∂ᵢ f)`. -/
lemma differentiable_gradient_ornsteinUhlenbeck' {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ) (i : Fin n)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' f · i) y j‖ ≤ C * (1 + ‖y‖^m)) :
    Differentiable ℝ (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) := by
  intro x
  let g : (Fin n → ℝ) → ℝ := fun y => gradient' f y i
  -- g is C² since f is C³
  have hg_smooth : ContDiff ℝ 2 g := by
    have hf_c3 : ContDiff ℝ 3 f := hf_smooth
    have hfderiv_c2 : ContDiff ℝ 2 (fderiv ℝ f) :=
      hf_c3.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)
    have h_apply_c2 : ContDiff ℝ 2 (fun y => fderiv ℝ f y (Pi.single i 1)) :=
      hfderiv_c2.clm_apply contDiff_const
    have hf_diff : Differentiable ℝ f := hf_c3.differentiable (by decide)
    have hg_eq : g = fun y => fderiv ℝ f y (Pi.single i 1) := by
      ext y; exact gradient_eq_fderiv i (hf_diff y)
    simpa [hg_eq] using h_apply_c2
  -- Polynomial growth for g and its gradient' from hypotheses
  obtain ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ := hf_grad_growth
  obtain ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, h_hess_bound⟩ := hf_hess_growth
  have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, fun y => h_grad_bound i y⟩
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' g y j‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C_hess, m_hess, hC_hess_pos, hm_hess_nn, fun j y => h_hess_bound i j y⟩
  have hPtg_diff : DifferentiableAt ℝ (ornsteinUhlenbeck' n t g) x :=
    ornsteinUhlenbeck'_differentiable g t x ht hg_smooth hg_growth hg_grad_growth
  -- Express gradient' (P_t f) in terms of P_t g
  have h_grad_eq_fun :
      (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) =
        fun x => Real.exp (-t) * ornsteinUhlenbeck' n t g x := by
    funext x
    have h_grad_formula :=
      gradient_ornsteinUhlenbeck' f t x hf ht (hf_smooth.of_le (by norm_num))
        ⟨C_grad, m_grad, hC_grad_pos, hm_grad_nn, h_grad_bound⟩ i
    have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h_ou_g :
        ornsteinUhlenbeck' n t g x =
          ∫ z, gradient' f (fun j => Real.exp (-t) * x j + Real.sqrt (1 - Real.exp (-2 * t)) * z j) i ∂
            MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
      unfold ornsteinUhlenbeck' gaussianNoiseOp
      simp [g, h_exp_sq]
    simpa [h_ou_g] using h_grad_formula
  -- Differentiability follows from the expression as a scalar multiple of P_t g
  have hPtg_diff_mul : DifferentiableAt ℝ (fun x => Real.exp (-t) * ornsteinUhlenbeck' n t g x) x :=
    hPtg_diff.const_mul _
  simpa [h_grad_eq_fun] using hPtg_diff_mul
end Gaussian
