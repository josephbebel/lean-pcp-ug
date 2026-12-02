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
# Arithmetic for the gradient bound on `F_i`

`F_i(x, y) = Φ((w_t(y) - ρ v_t(x))/σ) · ∂ᵢ(P_t f)(x)`, with `v_t = v_t t f` and `w_t = v_t t g`,
is the integrand of the first term of `dR_t/dt` after integration by parts.
`F_i_gradient_norm_bound` combines bounds on the factors of its partial gradients into a single
polynomial-growth bound `C (1 + ‖x‖^m + ‖y‖^m)`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory BakryLedouxHelpers

variable {n r : ℕ}

open Classical

/-- Polynomial growth of the partial gradients of `F_i`, from bounds on its factors.

Suppose the partial gradients of `F_i = Φ(arg) · ∂ᵢ(P_t f)` satisfy the product/chain-rule bounds
- `|∂F_i/∂x_j| ≤ (1/σ)|∂ⱼv_t f(x)| |∂ᵢ(P_t f)(x)| + |∂ⱼ∂ᵢ(P_t f)(x)|`,
- `|∂F_i/∂y_j| ≤ (1/σ)|∂ⱼv_t g(y)| |∂ᵢ(P_t f)(x)|`,

and that each of `∂ᵢ(P_t f)`, `∂ⱼ∂ᵢ(P_t f)`, `∂ⱼv_t f`, `∂ⱼv_t g` is bounded by
`2Cₖ (1 + ‖·‖^(m/2))`. Then the sum of the two partial gradients is at most
`C (1 + ‖x‖^m + ‖y‖^m)` with `C = 64 (C₁C₃/σ + C₂ + C₁C₄/σ + 1)`. The three elementary
inequalities `hprod`, `hsq`, `hx_bound` relating the exponents `m/2` and `m` are hypotheses. -/
lemma F_i_gradient_norm_bound {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (t : ℝ)
    (F_i : Fin n → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (σ : ℝ) (hσ : 0 < σ)
    (C₁ C₂ C₃ C₄ m : ℝ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (x y : Fin n → ℝ) (i j : Fin n)
    -- Bound on the gradient of `P_t f`
    (hgrad : ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ ≤ 2 * C₁ * (1 + ‖x‖^(m/2)))
    -- Bound on the Hessian of `P_t f`
    (hhess : ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖ ≤ 2 * C₂ * (1 + ‖x‖^(m/2)))
    -- Bound on the gradient of `v_t f`
    (hv_grad : ‖gradient' (v_t t f) x j‖ ≤ 2 * C₃ * (1 + ‖x‖^(m/2)))
    -- Bound on the gradient of `v_t g`
    (hw_grad : ‖gradient' (v_t t g) y j‖ ≤ 2 * C₄ * (1 + ‖y‖^(m/2)))
    -- Elementary inequalities between the exponents `m/2` and `m`
    (hprod : (1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2)) ≤ 4 * (1 + ‖x‖^m + ‖y‖^m))
    (hsq : (1 + ‖x‖^(m/2))^2 ≤ 4 * (1 + 2 * ‖x‖^m))
    (hx_bound : 1 + ‖x‖^(m/2) ≤ 2 * (1 + ‖x‖^m))
    -- Product/chain-rule bounds on the partial gradients of `F_i`
    (hF_x_bound : ‖gradient' (fun x' => F_i i x' y) x j‖ ≤
        (1/σ) * ‖gradient' (v_t t f) x j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ +
        ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖)
    (hF_y_bound : ‖gradient' (fun y' => F_i i x y') y j‖ ≤
        (1/σ) * ‖gradient' (v_t t g) y j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖) :
    let C := 64 * (C₁ * C₃ / σ + C₂ + C₁ * C₄ / σ + 1)
    ‖gradient' (fun x' => F_i i x' y) x j‖ + ‖gradient' (fun y' => F_i i x y') y j‖
      ≤ C * (1 + ‖x‖^m + ‖y‖^m) := by
  intro C

  have hx_pos : 0 ≤ ‖x‖ := norm_nonneg _
  have hy_pos : 0 ≤ ‖y‖ := norm_nonneg _
  have hxm_nn : 0 ≤ ‖x‖^m := Real.rpow_nonneg hx_pos m
  have hym_nn : 0 ≤ ‖y‖^m := Real.rpow_nonneg hy_pos m
  have hxm2_nn : 0 ≤ ‖x‖^(m/2) := Real.rpow_nonneg hx_pos (m/2)
  have hym2_nn : 0 ≤ ‖y‖^(m/2) := Real.rpow_nonneg hy_pos (m/2)
  have h1xm2_pos : 0 < 1 + ‖x‖^(m/2) := by linarith
  have h1ym2_pos : 0 < 1 + ‖y‖^(m/2) := by linarith
  have hσ_inv_pos : 0 < 1/σ := by positivity

  -- x-gradient:
  -- |∂F_i/∂x_j| ≤ (1/σ)|∂v/∂x_j||grad_i| + |∂²/∂x_j∂_i|
  --            ≤ (1/σ)(2C₃(1+‖x‖^(m/2)))(2C₁(1+‖x‖^(m/2))) + 2C₂(1+‖x‖^(m/2))
  --            = (4C₁C₃/σ)(1+‖x‖^(m/2))² + 2C₂(1+‖x‖^(m/2))
  have hx_step1 : ‖gradient' (fun x' => F_i i x' y) x j‖ ≤
      (1/σ) * (2 * C₃ * (1 + ‖x‖^(m/2))) * (2 * C₁ * (1 + ‖x‖^(m/2))) +
      2 * C₂ * (1 + ‖x‖^(m/2)) := by
    calc ‖gradient' (fun x' => F_i i x' y) x j‖
        ≤ (1/σ) * ‖gradient' (v_t t f) x j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ +
          ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖ := hF_x_bound
      _ ≤ (1/σ) * (2 * C₃ * (1 + ‖x‖^(m/2))) * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ +
          ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖ := by
          gcongr
      _ ≤ (1/σ) * (2 * C₃ * (1 + ‖x‖^(m/2))) * (2 * C₁ * (1 + ‖x‖^(m/2))) +
          ‖gradient' (fun y => gradient' (ornsteinUhlenbeck' n t f) y i) x j‖ := by
          gcongr
      _ ≤ (1/σ) * (2 * C₃ * (1 + ‖x‖^(m/2))) * (2 * C₁ * (1 + ‖x‖^(m/2))) +
          2 * C₂ * (1 + ‖x‖^(m/2)) := by
          gcongr

  have hx_step2 : ‖gradient' (fun x' => F_i i x' y) x j‖ ≤
      (4 * C₁ * C₃ / σ) * (1 + ‖x‖^(m/2))^2 + 2 * C₂ * (1 + ‖x‖^(m/2)) := by
    calc ‖gradient' (fun x' => F_i i x' y) x j‖
        ≤ (1/σ) * (2 * C₃ * (1 + ‖x‖^(m/2))) * (2 * C₁ * (1 + ‖x‖^(m/2))) +
          2 * C₂ * (1 + ‖x‖^(m/2)) := hx_step1
      _ = (4 * C₁ * C₃ / σ) * (1 + ‖x‖^(m/2))^2 + 2 * C₂ * (1 + ‖x‖^(m/2)) := by ring

  -- `hsq` and `hx_bound` convert to powers `‖x‖^m`
  have hx_final : ‖gradient' (fun x' => F_i i x' y) x j‖ ≤
      (16 * C₁ * C₃ / σ) * (1 + 2 * ‖x‖^m) + 4 * C₂ * (1 + ‖x‖^m) := by
    have h1 : (4 * C₁ * C₃ / σ) * (1 + ‖x‖^(m/2))^2 ≤ (4 * C₁ * C₃ / σ) * (4 * (1 + 2 * ‖x‖^m)) := by
      apply mul_le_mul_of_nonneg_left hsq
      positivity
    have h2 : 2 * C₂ * (1 + ‖x‖^(m/2)) ≤ 2 * C₂ * (2 * (1 + ‖x‖^m)) := by
      apply mul_le_mul_of_nonneg_left hx_bound
      positivity
    calc ‖gradient' (fun x' => F_i i x' y) x j‖
        ≤ (4 * C₁ * C₃ / σ) * (1 + ‖x‖^(m/2))^2 + 2 * C₂ * (1 + ‖x‖^(m/2)) := hx_step2
      _ ≤ (4 * C₁ * C₃ / σ) * (4 * (1 + 2 * ‖x‖^m)) + 2 * C₂ * (2 * (1 + ‖x‖^m)) := by linarith
      _ = (16 * C₁ * C₃ / σ) * (1 + 2 * ‖x‖^m) + 4 * C₂ * (1 + ‖x‖^m) := by ring

  -- y-gradient:
  -- |∂F_i/∂y_j| ≤ (1/σ)|∂w/∂y_j||grad_i|
  --            ≤ (1/σ)(2C₄(1+‖y‖^(m/2)))(2C₁(1+‖x‖^(m/2)))
  --            = (4C₁C₄/σ)(1+‖x‖^(m/2))(1+‖y‖^(m/2))
  have hy_step1 : ‖gradient' (fun y' => F_i i x y') y j‖ ≤
      (1/σ) * (2 * C₄ * (1 + ‖y‖^(m/2))) * (2 * C₁ * (1 + ‖x‖^(m/2))) := by
    calc ‖gradient' (fun y' => F_i i x y') y j‖
        ≤ (1/σ) * ‖gradient' (v_t t g) y j‖ * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ := hF_y_bound
      _ ≤ (1/σ) * (2 * C₄ * (1 + ‖y‖^(m/2))) * ‖gradient' (ornsteinUhlenbeck' n t f) x i‖ := by
          gcongr
      _ ≤ (1/σ) * (2 * C₄ * (1 + ‖y‖^(m/2))) * (2 * C₁ * (1 + ‖x‖^(m/2))) := by
          gcongr

  have hy_step2 : ‖gradient' (fun y' => F_i i x y') y j‖ ≤
      (4 * C₁ * C₄ / σ) * (1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2)) := by
    calc ‖gradient' (fun y' => F_i i x y') y j‖
        ≤ (1/σ) * (2 * C₄ * (1 + ‖y‖^(m/2))) * (2 * C₁ * (1 + ‖x‖^(m/2))) := hy_step1
      _ = (4 * C₁ * C₄ / σ) * (1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2)) := by ring

  -- `hprod` converts to powers `‖x‖^m + ‖y‖^m`
  have hy_final : ‖gradient' (fun y' => F_i i x y') y j‖ ≤
      (16 * C₁ * C₄ / σ) * (1 + ‖x‖^m + ‖y‖^m) := by
    have h1 : (4 * C₁ * C₄ / σ) * ((1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2))) ≤
        (4 * C₁ * C₄ / σ) * (4 * (1 + ‖x‖^m + ‖y‖^m)) := by
      apply mul_le_mul_of_nonneg_left hprod
      positivity
    calc ‖gradient' (fun y' => F_i i x y') y j‖
        ≤ (4 * C₁ * C₄ / σ) * (1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2)) := hy_step2
      _ = (4 * C₁ * C₄ / σ) * ((1 + ‖x‖^(m/2)) * (1 + ‖y‖^(m/2))) := by ring
      _ ≤ (4 * C₁ * C₄ / σ) * (4 * (1 + ‖x‖^m + ‖y‖^m)) := h1
      _ = (16 * C₁ * C₄ / σ) * (1 + ‖x‖^m + ‖y‖^m) := by ring

  -- Sum of the two bounds

  have hsum : ‖gradient' (fun x' => F_i i x' y) x j‖ + ‖gradient' (fun y' => F_i i x y') y j‖ ≤
      (16 * C₁ * C₃ / σ) * (1 + 2 * ‖x‖^m) + 4 * C₂ * (1 + ‖x‖^m) +
      (16 * C₁ * C₄ / σ) * (1 + ‖x‖^m + ‖y‖^m) := by
    linarith [hx_final, hy_final]

  -- Each coefficient (of 1, ‖x‖^m, ‖y‖^m) is at most 64 (C₁C₃/σ + C₂ + C₁C₄/σ + 1)
  have hcoeff : (16 * C₁ * C₃ / σ) * (1 + 2 * ‖x‖^m) + 4 * C₂ * (1 + ‖x‖^m) +
      (16 * C₁ * C₄ / σ) * (1 + ‖x‖^m + ‖y‖^m) ≤ C * (1 + ‖x‖^m + ‖y‖^m) := by
    have h_pos_sum : 0 < C₁ * C₃ / σ + C₂ + C₁ * C₄ / σ + 1 := by
      have h1 : 0 < C₁ * C₃ / σ := div_pos (mul_pos hC₁ hC₃) hσ
      have h2 : 0 < C₁ * C₄ / σ := div_pos (mul_pos hC₁ hC₄) hσ
      linarith
    have hC_expand : C = 64 * (C₁ * C₃ / σ + C₂ + C₁ * C₄ / σ + 1) := rfl
    let A := C₁ * C₃ / σ
    let B := C₁ * C₄ / σ
    have hA_pos : 0 < A := div_pos (mul_pos hC₁ hC₃) hσ
    have hB_pos : 0 < B := div_pos (mul_pos hC₁ hC₄) hσ
    have hA_nn : 0 ≤ A := le_of_lt hA_pos
    have hB_nn : 0 ≤ B := le_of_lt hB_pos
    have hC₂_nn : 0 ≤ C₂ := le_of_lt hC₂
    have hC_eq : C = 64 * A + 64 * C₂ + 64 * B + 64 := by simp only [A, B, C]; ring
    have h_const : 16 * A + 4 * C₂ + 16 * B ≤ 64 * A + 64 * C₂ + 64 * B + 64 := by linarith
    have h_xm : 32 * A + 4 * C₂ + 16 * B ≤ 64 * A + 64 * C₂ + 64 * B + 64 := by linarith
    have h_ym : 16 * B ≤ 64 * A + 64 * C₂ + 64 * B + 64 := by linarith
    calc (16 * C₁ * C₃ / σ) * (1 + 2 * ‖x‖^m) + 4 * C₂ * (1 + ‖x‖^m) +
        (16 * C₁ * C₄ / σ) * (1 + ‖x‖^m + ‖y‖^m)
        = 16 * A * (1 + 2 * ‖x‖^m) + 4 * C₂ * (1 + ‖x‖^m) + 16 * B * (1 + ‖x‖^m + ‖y‖^m) := by
          simp only [A, B]; ring
      _ = (16 * A + 4 * C₂ + 16 * B) + (32 * A + 4 * C₂ + 16 * B) * ‖x‖^m + 16 * B * ‖y‖^m := by ring
      _ ≤ (64 * A + 64 * C₂ + 64 * B + 64) + (64 * A + 64 * C₂ + 64 * B + 64) * ‖x‖^m +
          (64 * A + 64 * C₂ + 64 * B + 64) * ‖y‖^m := by
        have h1 : (16 * A + 4 * C₂ + 16 * B) ≤ (64 * A + 64 * C₂ + 64 * B + 64) := h_const
        have h2 : (32 * A + 4 * C₂ + 16 * B) * ‖x‖^m ≤ (64 * A + 64 * C₂ + 64 * B + 64) * ‖x‖^m := by
          apply mul_le_mul_of_nonneg_right h_xm hxm_nn
        have h3 : 16 * B * ‖y‖^m ≤ (64 * A + 64 * C₂ + 64 * B + 64) * ‖y‖^m := by
          apply mul_le_mul_of_nonneg_right h_ym hym_nn
        linarith
      _ = C * (1 + ‖x‖^m + ‖y‖^m) := by rw [hC_eq]; ring

  linarith [hsum, hcoeff]

end Gaussian
