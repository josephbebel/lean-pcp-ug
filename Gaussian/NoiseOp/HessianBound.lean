import Gaussian.Borell.RtDeriv.HessianGrowth
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.Borell.RtDeriv.HessianContinuity
import Gaussian.Borell.RtDeriv.VtContinuity
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Hessian growth bound for the noise operator

The polynomial growth bound for the Hessian of the Ornstein–Uhlenbeck semigroup
(`hessian_ornsteinUhlenbeck'_polynomial_growth`), restated for `gaussianNoiseOp` via `ρ = e^{-t}`.
-/

/-- For `0 < ρ < 1` and a `C³` function `f` with values in `[0, 1]`, whose gradient has polynomial
growth and whose second partials satisfy `|∂ⱼ∂ᵢf(y)| ≤ C (1 + ‖y‖^m)`, the second partials of
`gaussianNoiseOp n ρ f` satisfy a bound `C' (1 + ‖y‖^m)` with the same exponent `m`, for some
`C' > 0`. -/
lemma gaussianNoiseOp_hessian_bound {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f : (Fin n → ℝ) → ℝ)
    (hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_hess : ∀ i j y, ‖gradient' (fun x => gradient' f x i) y j‖ ≤ C * (1 + ‖y‖ ^ m)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ i j y,
      ‖gradient' (fun x => gradient' (gaussianNoiseOp n ρ f) x i) y j‖ ≤ C' * (1 + ‖y‖ ^ m) := by
  have ht : 0 < -Real.log ρ := by
    have : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
    linarith
  have h_eq : gaussianNoiseOp n ρ f = ornsteinUhlenbeck' n (-Real.log ρ) f := by
    ext x
    unfold ornsteinUhlenbeck'
    simp [Real.exp_log hρ.1]
  simpa [h_eq] using
    (hessian_ornsteinUhlenbeck'_polynomial_growth (n := n) (t := -Real.log ρ) ht
      (f := f) hf_bounded hf_smooth hf_grad_growth C m hC hm hf_hess)

end Gaussian
