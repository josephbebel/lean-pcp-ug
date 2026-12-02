import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
import Gaussian.Calculus.Gradient.Bridge
import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.OU.ContDiff
import Gaussian.OU.PolynomialGrowth.PathDerivatives
import Mathlib.Analysis.Calculus.ContDiff.WithLp
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical


/-!
# The generator identity for the Ornstein–Uhlenbeck semigroup

`∂_t P_t f = L P_t f` in the Euclidean model (`ornsteinUhlenbeckEuc_deriv_eq_generator`).
-/

/-- **Generator identity** `∂_t P_t f = L P_t f` for the Ornstein–Uhlenbeck semigroup.

For `f` with values in `[0, 1]`, of class `C³`, whose partial derivatives of orders 1, 2, 3 have
polynomial growth, and for `t > 0`, the derivative of `s ↦ P_s f(x)` at `t` is `L(P_t f)(x)`.

The proof transfers to the coordinate model and applies `ornsteinUhlenbeck_deriv`. -/
lemma ornsteinUhlenbeckEuc_deriv_eq_generator {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    -- Polynomial growth bounds on derivatives (needed for dominated convergence under Gaussian)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i (y : GaussianSpaceEuc n), ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j (y : GaussianSpaceEuc n), ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k (y : GaussianSpaceEuc n),
        ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (t : ℝ) (ht : 0 < t) (x : GaussianSpaceEuc n) :
    deriv (fun s => ornsteinUhlenbeckEuc n s f x) t =
      ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) x := by
  -- Translate to coordinate model
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  let xc := x.ofLp

  -- Boundedness of g
  have hg : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)

  -- Smoothness of g: g = f ∘ toLp where toLp is smooth
  have hg_smooth : ContDiff ℝ 3 g := hf_smooth.comp PiLp.contDiff_toLp

  -- Gradient growth for g
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hf_grad_growth
    refine ⟨C, m, hC, hm, fun i y => ?_⟩
    -- gradient' g y i = eGrad f (WithLp.toLp 2 y) i by definition of eGrad
    have heq : gradient' g y i = eGrad f (WithLp.toLp 2 y) i := rfl
    rw [heq]
    exact hbound i (WithLp.toLp 2 y)

  -- Hessian growth for g
  have hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (gradient' g · i) y j‖ ≤ C * (1 + ‖y‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hf_hess_growth
    refine ⟨C, m, hC, hm, fun i j y => ?_⟩
    have heq : gradient' (gradient' g · i) y j = eGrad (fun z => eGrad f z i) (WithLp.toLp 2 y) j := rfl
    rw [heq]
    exact hbound i j (WithLp.toLp 2 y)

  -- Third derivative growth for g
  have hg_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖gradient' (gradient' (gradient' g · i) · j) y k‖ ≤ C * (1 + ‖y‖^m) := by
    obtain ⟨C, m, hC, hm, hbound⟩ := hf_third_growth
    refine ⟨C, m, hC, hm, fun i j k y => ?_⟩
    have heq : gradient' (gradient' (gradient' g · i) · j) y k =
        eGrad (fun z => eGrad (fun w => eGrad f w i) z j) (WithLp.toLp 2 y) k := rfl
    rw [heq]
    exact hbound i j k (WithLp.toLp 2 y)

  -- Growth bound on g (from boundedness)
  have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖^m) := by
    use 1, 0
    refine ⟨by linarith, le_refl 0, fun y => ?_⟩
    have h := hg y
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    calc g y ≤ 1 := h.2
      _ ≤ 1 * (1 + ‖y‖^(0 : ℝ)) := by simp [Real.rpow_zero]

  -- Apply ornsteinUhlenbeck_deriv
  have hderiv := ornsteinUhlenbeck_deriv g t xc hg ht hg_smooth hg_grad_growth hg_hess_growth hg_third_growth

  set h := ornsteinUhlenbeck' n t g with hh_def

  -- The left side is the coordinate-model derivative (definitional)
  have hLHS : deriv (fun s => ornsteinUhlenbeckEuc n s f x) t =
      deriv (fun s => ornsteinUhlenbeck' n s g xc) t := rfl

  -- Unfold ouGeneratorEuc to the coordinate model
  have hRHS_unfold : ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) x = ouGenerator h xc := by
    simp only [ouGeneratorEuc, ornsteinUhlenbeckEuc]
    rfl

  -- Match ouGenerator with the right side of hderiv
  have h_smooth : ContDiff ℝ 2 h :=
    ornsteinUhlenbeck'_contDiff g t hg_smooth hg_growth hg_grad_growth hg_hess_growth

  -- Key identity: gradient' (gradient' h · i) xc i = iteratedFDeriv ℝ 2 h xc ![eᵢ, eᵢ]
  have hkey : ∀ i : Fin n, gradient' (fun y => gradient' h y i) xc i =
      iteratedFDeriv ℝ 2 h xc ![Pi.single i (1:ℝ), Pi.single i (1:ℝ)] := by
    intro i

    let e_i : Fin n → ℝ := Pi.single i 1

    -- gradient' (fun y => gradient' h y i) is a function that is C¹ (since h is C²)
    have h_grad_c1 : ContDiff ℝ 1 (fun y => gradient' h y i) := contDiff_one_gradient_component i h_smooth

    -- Outer gradient' equals fderiv applied to e_i (using C¹ version)
    have h_outer : gradient' (fun y => gradient' h y i) xc i =
        fderiv ℝ (fun y => gradient' h y i) xc e_i :=
      gradient'_apply_eq_fderiv_pi_single (fun y => gradient' h y i) xc
        (h_grad_c1.differentiable one_ne_zero).differentiableAt i

    -- Inner gradient' equals fderiv applied to e_i
    have h_inner : ∀ y, gradient' h y i = fderiv ℝ h y e_i :=
      fun y => gradient'_eq_fderiv_single h h_smooth y i

    -- iteratedFDeriv equals fderiv of fderiv
    have h_iter : iteratedFDeriv ℝ 2 h xc ![e_i, e_i] = fderiv ℝ (fderiv ℝ h) xc e_i e_i := by
      rw [iteratedFDeriv_two_apply]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

    rw [h_outer, h_iter]

    -- The functions (fun y => gradient' h y i) and (fun y => fderiv ℝ h y e_i) are equal
    have h_func_eq : (fun y => gradient' h y i) = (fun y => fderiv ℝ h y e_i) := funext h_inner
    rw [h_func_eq]

    -- This follows from the chain rule for x ↦ L(x)(v) where L = fderiv h and v = e_i
    have h_fderiv_diff : Differentiable ℝ (fderiv ℝ h) :=
      (h_smooth.fderiv_right (m := 1) le_rfl).differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
    have h_const_diff : DifferentiableAt ℝ (fun _ : Fin n → ℝ => e_i) xc :=
      differentiableAt_const _
    rw [fderiv_clm_apply (h_fderiv_diff xc) h_const_diff]
    simp

  have hsum_eq : ∑ i : Fin n, gradient' (fun y => gradient' h y i) xc i =
      ∑ i : Fin n, iteratedFDeriv ℝ 2 h xc ![Pi.single i (1:ℝ), Pi.single i (1:ℝ)] :=
    Finset.sum_congr rfl (fun i _ => hkey i)

  -- ouGenerator h xc = ∑ᵢ (iteratedFDeriv - xᵢ·gradient)
  --                  = ∑ᵢ iteratedFDeriv - ∑ᵢ xᵢ·gradient'  (sum_sub_distrib)
  --                  = ∑ᵢ gradient(gradient' h · i) - ∑ᵢ xᵢ·gradient'  (by hsum_eq)
  --                  = -∑ᵢ xᵢ·gradient' + ∑ᵢ gradient(gradient' h · i)  (commutativity)
  have hRHS_eq : ouGenerator h xc =
      -∑ i : Fin n, xc i * gradient' h xc i +
       ∑ i : Fin n, gradient' (fun y => gradient' h y i) xc i := by
    simp only [ouGenerator]
    rw [Finset.sum_sub_distrib]
    rw [← hsum_eq]
    ring

  rw [hLHS, hRHS_unfold, hRHS_eq, hderiv]



end Gaussian
