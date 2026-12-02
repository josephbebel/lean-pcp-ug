import Gaussian.RobustBorell.DerivativeBound.D0Pow
import Gaussian.RobustBorell.Weight.Algebra
import Gaussian.RobustBorell.Weight.Analytic
import Gaussian.RobustBorell.Vt.Median
import Gaussian.RobustBorell.Weight.MedianToVariance

/-!
# Robust Borell (one function): the weight input for `β = 1`

The weight input of Section 6 of Mossel–Neeman for the choice `β = 1` (so the reverse-Hölder
exponent is `-1`):

If
`E_ρ exp(Q(v_t(X), v_t(Y), ρ)) ≤ C * exp(M^2/2)`
for a median `M` of `v_t`, then
`E_ρ exp(Q)⁻¹ ≥ (1/C) * exp(-M^2/2)`,
and the mean/median lemma gives
`exp(-M^2/2) ≥ (c * Var(f))^((1+L)^2)`.

This follows the paper's presentation through its one-function exp-squared lemma (Lemma 6.4) and
mean-median lemma (Lemma 4.5), without the β-scaled `D0` exponent algebra of `vt_h_weight_of_scaled_D0`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

section

/--
Weight input for β = 1. Let `f` be measurable with values in `[0,1]`, `t > 0`, `P_t f ∈ (0,1)`,
`v_t t f` Euclidean `L`-Lipschitz (`L > 0`) with median `M`, and `exp(Q(v_t(X), v_t(Y); ρ))`
integrable. If `E_ρ[exp(Q)] ≤ C exp(M²/2)` with `C > 0`, then
`E_ρ[exp(Q)]⁻¹ ≥ (1/C) (c Var(f))^((1+L)²)`.
-/
lemma vt_h_weight_beta_one_of_moment_upper
    (f : (Fin n → ℝ) → ℝ) (t ρ : ℝ)
    (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ht : 0 < t)
    (L : ℝ) (hL : 0 < L)
    (hv_lip_euc :
      LipschitzWith ⟨L, hL.le⟩ (fun x : GaussianSpaceEuc n => v_t t f x.ofLp))
    (M : ℝ)
    (h_median_le :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≤ M})
    (h_median_ge :
      (1 / 2 : ENNReal) ≤
        (Measure.pi (fun _ : Fin n => gaussianReal 0 1)) {x : Fin n → ℝ | v_t t f x ≥ M})
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1)
    (C : ℝ) (hC : 0 < C)
    (h_int :
      Integrable
        (fun xy : Fin n → ℝ × ℝ =>
          Real.exp (quadraticFormQ
            (v_t t f (fun i => (xy i).1))
            (v_t t f (fun i => (xy i).2)) ρ))
        (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)))
    (h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)) ≤
        C * Real.exp (M ^ 2 / 2)) :
    (gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)))⁻¹ ≥
      (1 / C) * (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) := by
  classical
  have hE_pos :
      0 < gaussianExpectation (n := n) ρ (fun x y =>
        Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)) := by
    simpa using
      (Gaussian.RobustBorell.gaussianExpectation_exp_quadraticFormQ_pos (n := n) (ρ := ρ) (β := (1 : ℝ))
        (v := v_t t f) (h_int := by simpa using h_int))

  have hE_inv_ge :
      (gaussianExpectation (n := n) ρ (fun x y =>
          Real.exp (quadraticFormQ (v_t t f x) (v_t t f y) ρ)))⁻¹ ≥
        (C * Real.exp (M ^ 2 / 2))⁻¹ :=
    by
      -- `x ≤ y` with `0 < x` implies `1/y ≤ 1/x`.
      have := one_div_le_one_div_of_le hE_pos h_moment
      simpa [one_div, ge_iff_le] using this

  have h_inv_simp : (C * Real.exp (M ^ 2 / 2))⁻¹ = (1 / C) * Real.exp (-(M ^ 2) / 2) := by
    have hCne : C ≠ 0 := hC.ne'
    have hneg : -(M ^ 2 / 2) = -(M ^ 2) / 2 := by ring_nf
    calc
      (C * Real.exp (M ^ 2 / 2))⁻¹
          = (1 / C) * (Real.exp (M ^ 2 / 2))⁻¹ := by
              simp [one_div, mul_inv_rev, mul_comm]
      _ = (1 / C) * Real.exp (-(M ^ 2) / 2) := by
            simp [one_div, (Real.exp_neg (M ^ 2 / 2)).symm, hneg]

  have h_exp_ge :
      Real.exp (-(M ^ 2) / 2) ≥ (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) :=
    vt_exp_neg_median_sq_half_ge_cVar (n := n)
      (f := f) (t := t) (ht := ht) (hf_meas := hf_meas) (hf0 := hf0) (hf1 := hf1)
      (L := L) (hL := hL) (hv_lip_euc := hv_lip_euc)
      (M := M) (h_median_le := h_median_le) (h_median_ge := h_median_ge)
      (hf_interior := hf_interior)

  refine ge_trans hE_inv_ge ?_
  -- Multiply `exp(-M²/2) ≥ (c Var(f))^((1+L)²)` by `1/C > 0`.
  rw [h_inv_simp]
  have hmul :
      (1 / C) * (c * gaussianVariance' n f) ^ ((1 + L) ^ 2) ≤
        (1 / C) * Real.exp (-(M ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by simpa [ge_iff_le] using h_exp_ge) (one_div_pos.2 hC).le
  simpa [ge_iff_le, mul_assoc, mul_left_comm, mul_comm] using hmul

end

end

end Gaussian.RobustBorell
