import Gaussian.Borell.RtDeriv.ArithmeticBounds
import Gaussian.Borell.RtDeriv.MomentBounds
import Gaussian.Borell.RtDeriv.OUGradientBounds
import Gaussian.Borell.RtDeriv.IntegrandBounds
import Gaussian.OU.Parameters
import Gaussian.Borell.BivariateIBP.Measurability

/-!
# Continuity of the Hessian diagonal of `P_t f`

For `C³` functions `f` with polynomial derivative growth, the diagonal Hessian entries
`∂ᵢ∂ᵢ(P_t f)` are continuous for `t > 0`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory OUParameterHelpers

variable {n r : ℕ}

open Classical

/-- For `t > 0` and a `[0,1]`-valued `C³` function `f` whose gradient and Hessian grow
polynomially, each diagonal Hessian entry `x ↦ ∂ᵢ∂ᵢ(P_t f)(x)` of the Ornstein–Uhlenbeck
semigroup is continuous. This is `continuous_hessian_ornsteinUhlenbeck'` with `j = i`. -/
lemma hessian_ornsteinUhlenbeck'_continuous {n : ℕ} (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    Continuous (fun x => gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x i) :=
  continuous_hessian_ornsteinUhlenbeck' f t hf_bounded hf_smooth hf_hess_growth ht hf_grad_growth i i

end Gaussian
