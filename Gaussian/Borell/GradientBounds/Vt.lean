import Gaussian.BakryLedoux.Helpers
import Gaussian.Borell.RtDeriv.HessianGrowth
import Gaussian.Borell.RtDeriv.GradientContinuity
import Gaussian.Borell.RtDeriv.HessianContinuity
import Gaussian.Borell.RtDeriv.VtContinuity
import Gaussian.Borell.BivariateIBP.Differentiability
import Gaussian.OU.Gradient
import Gaussian.Measure.StdNormal
import ForMathlib.Data.Real.CastOneCompat

/-!
# Gradient bounds for `v_t`

Polynomial growth (`v_t_gradient_poly_bound`) and continuity (`v_t_gradient_continuous`) of
the gradient of `v_t = Φ⁻¹ ∘ P_t f`, where `P_t` is the Ornstein–Uhlenbeck semigroup and `Φ⁻¹`
the standard normal quantile function.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n r : ℕ}

open Classical

/-- If `t > 0` and `f` is `C²` with `ε ≤ f ≤ 1 - ε` (for some `0 < ε ≤ 1/2`) and polynomially
bounded gradient, then the gradient of `v_t = Φ⁻¹ ∘ P_t f` is polynomially bounded: there are
`C > 0`, `m ≥ 0` with `|∂_i v_t(x)| ≤ C (1 + ‖x‖^m)`. The exponent is one more than that of the
bound on `∇f` (`gradient_v_t_polynomial_bound`). -/
lemma v_t_gradient_poly_bound {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (_hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (_hf_meas : Measurable f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x i, ‖gradient' (v_t t f) x i‖ ≤ C * (1 + ‖x‖^m) := by
  obtain ⟨C, m, hC, hm, hf_grad⟩ := hf_grad_growth
  obtain ⟨C', hC'_pos, hC'_bound⟩ := gradient_v_t_polynomial_bound t ht f ε hε hε_half
    hf_uniform_interior hf_smooth C m hC hm hf_grad
  exact ⟨C', m + 1, hC'_pos, by linarith, fun x i => hC'_bound i x⟩

/-- If `t > 0` and `f` is a measurable `C²` function with values in `(0, 1)` and polynomially
bounded gradient, then each partial derivative of `v_t = Φ⁻¹ ∘ P_t f` is continuous.

By the chain rule `∂_i v_t = ∂_i(P_t f) / φ(v_t)`; here `φ ∘ v_t` is continuous and positive, and
`∂_i(P_t f)` is continuous (`gradient_ornsteinUhlenbeck'_continuous`). -/
lemma v_t_gradient_continuous {n : ℕ} (f : (Fin n → ℝ) → ℝ) (t : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (ht : 0 < t)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_meas : Measurable f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (i : Fin n) :
    Continuous (fun x => gradient' (v_t t f) x i) := by
  -- ∂_i v_t = ∂_i(P_t f) / φ(v_t)
  have h_grad_eq : ∀ x, gradient' (v_t t f) x i =
      (1 / stdNormalPDF (v_t t f x)) * gradient' (ornsteinUhlenbeck' n t f) x i := by
    intro x
    have h := gradient_v_t f t x hf hf_interior ht hf_smooth hf_grad_growth hf_meas
    exact congrFun h i
  have h_eq : (fun x => gradient' (v_t t f) x i) =
      (fun x => (1 / stdNormalPDF (v_t t f x)) * gradient' (ornsteinUhlenbeck' n t f) x i) := by
    ext x; exact h_grad_eq x
  rw [h_eq]
  have hv_cont : Continuous (v_t t f) :=
    v_t_continuous f t hf hf_interior (hf_smooth.of_le (by norm_num)) hf_meas
  have hpdf_v_cont : Continuous (fun x => stdNormalPDF (v_t t f x)) :=
    stdNormalPDF_continuous.comp hv_cont
  -- 1 / φ(v_t) is continuous, since φ > 0
  have h_inv_cont : Continuous (fun x => 1 / stdNormalPDF (v_t t f x)) := by
    apply Continuous.div continuous_const hpdf_v_cont
    intro x
    exact ne_of_gt (stdNormalPDF_pos (v_t t f x))
  have hgrad_ou_cont : Continuous (fun x => gradient' (ornsteinUhlenbeck' n t f) x i) :=
    gradient_ornsteinUhlenbeck'_continuous t ht f hf hf_smooth hf_grad_growth i
  exact h_inv_cont.mul hgrad_ou_cont

end Gaussian
