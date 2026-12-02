import Gaussian.Borell.RtDeriv.HessianGrowth
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.Borell.RtDeriv.HessianContinuity
import Gaussian.Borell.RtDeriv.VtContinuity
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Gradient growth bound for the noise operator

`gaussianNoiseOp` is the Ornstein–Uhlenbeck semigroup `P_t` in the parameterization `ρ = e^{-t}`.
The polynomial growth bound on the gradient of `P_t f`
(`gradient_ornsteinUhlenbeck'_polynomial_growth`), used in the semigroup proof of Borell's
noise-stability inequality, is restated here for `gaussianNoiseOp`.
-/

/-- For `0 < ρ < 1` and a `C²` function `f` with values in `[0, 1]` whose gradient satisfies
`|∂ᵢf(y)| ≤ C (1 + ‖y‖^m)`, the gradient of `gaussianNoiseOp n ρ f` satisfies a bound
`C' (1 + ‖y‖^m)` with the same exponent `m`, for some `C' > 1`. -/
lemma gaussianNoiseOp_gradient_bound {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f : (Fin n → ℝ) → ℝ)
    (hf_bounded : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 2 f)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_grad : ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m)) :
    ∃ C' : ℝ, 1 < C' ∧ ∀ i y,
      ‖gradient' (gaussianNoiseOp n ρ f) y i‖ ≤ C' * (1 + ‖y‖ ^ m) := by
  have ht : 0 < -Real.log ρ := by
    have : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
    linarith
  -- Rewrite to `ornsteinUhlenbeck'`.
  have h_eq : gaussianNoiseOp n ρ f = ornsteinUhlenbeck' n (-Real.log ρ) f := by
    ext x
    unfold ornsteinUhlenbeck'
    simp [Real.exp_log hρ.1]
  simpa [h_eq] using
    (gradient_ornsteinUhlenbeck'_polynomial_growth (n := n) (t := -Real.log ρ) ht
      (f := f) hf_bounded hf_smooth C m hC hm hf_grad)

end Gaussian
