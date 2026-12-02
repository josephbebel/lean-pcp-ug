import Gaussian.Borell.RtDeriv.ArithmeticBounds
import Gaussian.Borell.RtDeriv.MomentBounds
import Gaussian.Borell.RtDeriv.OUGradientBounds
import Gaussian.Borell.RtDeriv.IntegrandBounds
import Gaussian.OU.Parameters
import Gaussian.Borell.BivariateIBP.Measurability

/-!
# Continuity of the gradient of `P_t f`

For `[0,1]`-valued `C²` functions `f` with polynomially growing gradient, each partial
derivative of the Ornstein–Uhlenbeck semigroup `P_t f` is continuous for `t > 0`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory OUParameterHelpers

variable {n r : ℕ}

open Classical

/-- For `t > 0` and a `[0,1]`-valued `C²` function `f` with polynomially growing gradient, each
partial derivative `x ↦ ∂ᵢ(P_t f)(x)` of the Ornstein–Uhlenbeck semigroup is continuous.

The proof uses `∂ᵢ(P_t f) = e^{-t} P_t(∂ᵢ f)` (`gradient_ornsteinUhlenbeck_poly`) and
`ornsteinUhlenbeck'_continuous_poly` applied to the continuous, polynomially growing `∂ᵢ f`. -/
lemma gradient_ornsteinUhlenbeck'_continuous {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    Continuous (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) := by
  -- `∂ᵢ(P_t f) = e^{-t} P_t(∂ᵢ f)`, and `P_t` of a continuous function of polynomial growth is
  -- continuous
  obtain ⟨C, m, hC, hm, hgrad⟩ := hf_grad_growth
  have h_deriv_cont : Continuous (fun z => gradient' f z i) :=
    continuous_gradient'' i hf_smooth
  have hfi_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C, m, hC, hm, fun y => hgrad i y⟩
  -- `f` is bounded, hence of polynomial growth
  have hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖^m) := by
    use 1, 0, one_pos, le_refl 0
    intro y
    simp only [Real.rpow_zero]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hf_bounded y).1, (hf_bounded y).2]
  have hf_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m) :=
    ⟨C, m, hC, hm, hgrad⟩
  have h_formula : ∀ y, gradient' (ornsteinUhlenbeck' n t f) y i =
      Real.exp (-t) * ornsteinUhlenbeck' n t (fun z => gradient' f z i) y := by
    intro y
    have h := gradient_ornsteinUhlenbeck_poly f t y ht hf_smooth hf_growth hf_grad_growth' i
    simp only [ornsteinUhlenbeck', gaussianNoiseOp] at h ⊢
    have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul, mul_comm]; ring_nf
    simp_rw [h_exp_sq] at h ⊢
    exact h
  simp only [h_formula]
  exact continuous_const.mul (ornsteinUhlenbeck'_continuous_poly t _ h_deriv_cont hfi_growth)

end Gaussian
