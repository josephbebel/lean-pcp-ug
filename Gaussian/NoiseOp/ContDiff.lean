import Gaussian.Borell.RtDeriv.HessianGrowth
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.Borell.RtDeriv.HessianContinuity
import Gaussian.Borell.RtDeriv.VtContinuity
import Gaussian.OU.ContDiff
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory

/-!
# Regularity of the Gaussian noise operator

If `f` is `C³` and `f`, its gradient and its Hessian have polynomial growth, the
Ornstein–Uhlenbeck semigroup `P_t f` is `C²` (`ornsteinUhlenbeck'_contDiff`); this is the
regularity used to differentiate the interpolation `R_t = E_ρ J(P_t f(X), P_t g(Y))` in the
semigroup proof of Borell's noise-stability inequality. This file restates the result in the
`ρ`-parameterization: `gaussianNoiseOp n ρ f = P_t f` with `ρ = exp(-t)`, i.e. `t = -log ρ`.
-/

/-- For `0 < ρ < 1`, if `f` is `C³` and `f`, its gradient and its Hessian have polynomial
growth, then `gaussianNoiseOp n ρ f` is `C²`. -/
lemma gaussianNoiseOp_contDiff {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 3 f)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖gradient' (fun z => gradient' f z i) y j‖ ≤ C * (1 + ‖y‖ ^ m)) :
    ContDiff ℝ 2 (gaussianNoiseOp n ρ f) := by
  -- Rewrite `gaussianNoiseOp` as `ornsteinUhlenbeck'` at time `t = -log ρ`.
  have ht : 0 < -Real.log ρ := by
    have : Real.log ρ < 0 := by
      exact Real.log_neg (by linarith [hρ.1]) (by linarith [hρ.2])
    linarith
  have h_eq : gaussianNoiseOp n ρ f = ornsteinUhlenbeck' n (-Real.log ρ) f := by
    ext x
    unfold ornsteinUhlenbeck'
    -- `exp(-(-log ρ)) = ρ`
    simp [Real.exp_log hρ.1]
  -- Apply the `t`-parameterized regularity lemma `ornsteinUhlenbeck'_contDiff`.
  simpa [h_eq] using
    (ornsteinUhlenbeck'_contDiff (n := n) (g := f) (t := -Real.log ρ)
      hf_smooth hf_growth hf_grad_growth hf_hess_growth)

end Gaussian
