import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
import Gaussian.BakryLedoux.Growth.Transfer
import Gaussian.Borell.RtDeriv.HessianGrowth

/-!
# Polynomial growth of the Hessian of the Ornstein–Uhlenbeck semigroup

The Euclidean-model version (`eHess_ornsteinUhlenbeckEuc_polynomial_growth`) of the
coordinate-model Hessian growth bound.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

/-- Polynomial growth of the Hessian of the Ornstein–Uhlenbeck semigroup, Euclidean model: if
`f` takes values in `[0, 1]`, is `C³`, its gradient has polynomial growth and its second partial
derivatives are bounded by `C(1 + ‖y.ofLp‖^m)`, then for `t > 0` there is `C' > 0` with
`|∂ⱼ∂ᵢ P_t f(x)| ≤ C'(1 + ‖x.ofLp‖^m)`. -/
lemma eHess_ornsteinUhlenbeckEuc_polynomial_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (t : ℝ) (ht : 0 < t)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_hess : ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i j x,
      ‖eGrad (fun z => eGrad (ornsteinUhlenbeckEuc n t f) z i) x j‖ ≤ C' * (1 + ‖x.ofLp‖^m) := by
  -- Define g on the coordinate model
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)

  -- g is C³, bounded in [0,1]
  have hg_smooth : ContDiff ℝ 3 g := hf_smooth.comp PiLp.contDiff_toLp
  have hg_bounded : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => hf_range (WithLp.toLp 2 y)

  -- Translate gradient' growth for g
  have hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m) := by
    obtain ⟨Cg, mg, hCg, hmg, hbound⟩ := hf_grad_growth
    refine ⟨Cg, mg, hCg, hmg, ?_⟩
    simpa [g] using
      (grad_growth_eGrad_to_gradient'_comp_toLp (n := n) (f := f) (C := Cg) (m := mg) hbound)

  -- Translate Hessian bounds for g
  have hg_hess : ∀ i j y, ‖gradient' (fun z => gradient' g z i) y j‖ ≤ C * (1 + ‖y‖^m) := by
    simpa [g] using
      (hess_growth_eGrad_to_gradient'_comp_toLp (n := n) (f := f) (C := C) (m := m) hf_hess)

  -- Apply hessian_ornsteinUhlenbeck'_polynomial_growth
  obtain ⟨C', hC'_pos, hC'_bound⟩ :=
    hessian_ornsteinUhlenbeck'_polynomial_growth t ht g hg_bounded hg_smooth hg_grad_growth C m hC hm hg_hess

  -- Translate back to EuclideanSpace
  refine ⟨C', hC'_pos, fun i j x => ?_⟩
  have h_eq : eGrad (fun z => eGrad (ornsteinUhlenbeckEuc n t f) z i) x j =
      gradient' (fun z => gradient' (ornsteinUhlenbeck' n t g) z i) x.ofLp j := by
    simp only [eGrad, ornsteinUhlenbeckEuc, g]
  rw [h_eq]
  exact hC'_bound i j x.ofLp

end Gaussian
