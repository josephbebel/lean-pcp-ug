import Gaussian.BakryLedoux.Derivatives.EFourthDeriv
import Gaussian.BakryLedoux.Growth.FourthDerivOU
import Gaussian.BakryLedoux.Growth.Transfer

/-!
# Polynomial growth of fourth derivatives of the Ornstein–Uhlenbeck semigroup

The Euclidean-model version (`eFourthDeriv_ornsteinUhlenbeckEuc_polynomial_growth`) of the
coordinate-model bound `fourthDeriv_ornsteinUhlenbeck'_polynomial_growth`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- Polynomial growth of the fourth partial derivatives of the Ornstein–Uhlenbeck semigroup,
Euclidean model: if `f` takes values in `[0, 1]`, is `C⁵`, its partial derivatives of orders 1, 2,
3 have polynomial growth and those of order 4 are bounded by `C(1 + ‖y.ofLp‖^m)`, then for `t > 0`
there is `C' > 0` with `|∂ₗ∂ₖ∂ⱼ∂ᵢ P_t f(x)| ≤ C'(1 + ‖x.ofLp‖^m)`. -/
lemma eFourthDeriv_ornsteinUhlenbeckEuc_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 5 f)
    (t : ℝ) (ht : 0 < t)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_fourth : ∀ i j k l y, ‖eGrad (fun s => eGrad (fun z => eGrad (fun w => eGrad f w i) z j) s k) y l‖ ≤ C * (1 + ‖y.ofLp‖^m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i j k l x,
      |eFourthDeriv (ornsteinUhlenbeckEuc n t f) x i j k l| ≤ C' * (1 + ‖x.ofLp‖^m) := by
  -- Transfer to the coordinate model and apply `fourthDeriv_ornsteinUhlenbeck'_polynomial_growth`
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  have hg_bounded : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)
  have hg_smooth : ContDiff ℝ 5 g := hf_smooth.comp PiLp.contDiff_toLp

  -- Translate the growth hypotheses from eGrad to gradient' form
  obtain ⟨C_grad, m_grad, hC_grad, hm_grad, hf_grad⟩ := hf_grad_growth
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨C_grad, m_grad, hC_grad, hm_grad, ?_⟩
    simpa [g] using
      (grad_growth_eGrad_to_gradient'_comp_toLp (n := n) (f := f) (C := C_grad) (m := m_grad) hf_grad)

  obtain ⟨C_hess, m_hess, hC_hess, hm_hess, hf_hess⟩ := hf_hess_growth
  have hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun x => gradient' g x i) y j‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨C_hess, m_hess, hC_hess, hm_hess, ?_⟩
    simpa [g] using
      (hess_growth_eGrad_to_gradient'_comp_toLp (n := n) (f := f) (C := C_hess) (m := m_hess) hf_hess)

  obtain ⟨C_third, m_third, hC_third, hm_third, hf_third⟩ := hf_third_growth
  have hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (fun z => gradient' (fun w => gradient' g w i) z j) y k‖ ≤ C * (1 + ‖y‖^m) := by
    refine ⟨C_third, m_third, hC_third, hm_third, ?_⟩
    simpa [g] using
      (third_growth_eGrad_to_gradient'_comp_toLp (n := n) (f := f) (C := C_third) (m := m_third) hf_third)

  -- Fourth derivative gradient' bound (from hypothesis hf_fourth)
  have hg_fourth : ∀ i j k l y, ‖gradient' (fun s => gradient' (fun z => gradient' (fun w => gradient' g w i) z j) s k) y l‖ ≤
      C * (1 + ‖y‖^m) := by
    simpa [g] using
      (fourth_growth_eGrad_to_gradient'_comp_toLp (n := n) (f := f) (C := C) (m := m) hf_fourth)

  -- Apply fourthDeriv_ornsteinUhlenbeck'_polynomial_growth
  obtain ⟨C_ou, hC_ou_pos, h_ou_fourth_bound⟩ :=
    fourthDeriv_ornsteinUhlenbeck'_polynomial_growth t ht g hg_bounded hg_smooth
      hg_grad_growth hg_hess_growth hg_third_growth C m hC hm hg_fourth

  refine ⟨C_ou, hC_ou_pos, fun i j k l x => ?_⟩


  -- The OU semigroup in Euc coordinates equals the coordinate model
  have h_ou_eq : ∀ y, ornsteinUhlenbeckEuc n t f (WithLp.toLp 2 y) = ornsteinUhlenbeck' n t g y := fun y => by
    simp only [ornsteinUhlenbeckEuc, g]

  -- eFourthDeriv computes nested partial derivatives, which equal nested gradient' at x.ofLp
  have h_bound := h_ou_fourth_bound i j k l x.ofLp

  -- The absolute value of eFourthDeriv equals the norm of nested gradient
  simp only [eFourthDeriv, ornsteinUhlenbeckEuc]

  calc |(fderiv ℝ (fun t_1 =>
      fderiv ℝ (fun s =>
        fderiv ℝ (fun r =>
          gradient' (fun y => ornsteinUhlenbeck' n t (fun z => f (WithLp.toLp 2 z)) y)
            (Function.update (Function.update (Function.update x.ofLp l t_1) k s) j r) i)
        ((Function.update (Function.update x.ofLp l t_1) k s) j) 1)
      ((Function.update x.ofLp l t_1) k) 1)
    (x.ofLp l) 1)|
      = |gradient' (fun s => gradient' (fun z => gradient' (fun w =>
          gradient' (ornsteinUhlenbeck' n t g) w i) z j) s k) x.ofLp l| := by
          -- Both sides unfold to the same nested partial derivative ∂ₗ∂ₖ∂ⱼ∂ᵢ(P_t g)
          congr 1
    _ = ‖gradient' (fun s => gradient' (fun z => gradient' (fun w =>
          gradient' (ornsteinUhlenbeck' n t g) w i) z j) s k) x.ofLp l‖ := Real.norm_eq_abs _
    _ ≤ C_ou * (1 + ‖x.ofLp‖^m) := h_bound

end Gaussian
