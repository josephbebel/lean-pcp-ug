import Gaussian.BakryLedoux.Growth.Integrability
import Gaussian.BakryLedoux.AffineTransport
import Gaussian.BakryLedoux.OUDifferentiation
import Gaussian.BakryLedoux.Growth.OUDeriv
import Gaussian.BakryLedoux.DifferentialIneq
import Gaussian.BakryLedoux.Growth.Tools
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n : ℕ}

/-!
# Uniform-in-time derivative bounds for the Ornstein–Uhlenbeck semigroup on a time ball

`iteratedFDeriv_ornsteinUhlenbeckEuc_norm_bound_on_ball`: if `‖iteratedFDeriv ℝ k f‖` has
polynomial growth, then so does `‖iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc n s f)‖`, uniformly
for `s` in `Metric.ball t (t/2)`. These bounds give the `h_poly` hypothesis used in
`Gaussian.Isoperimetry.Bobkov.DifferentiationTools` to differentiate the Bobkov functional under
the integral.

The proof bounds scalar norms and avoids `ContinuousMultilinearMap`-valued
differentiation under the integral.
-/

/-- The Gaussian moment `E[1 + ‖Z‖ ^ m]` for a standard Gaussian vector `Z : Fin n → ℝ`, with the
sup norm of `Fin n → ℝ`. -/
private noncomputable def gaussianMomentOneAddNormRpow (n : ℕ) (m : ℝ) : ℝ :=
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ m) ∂γn

private lemma gaussianMomentOneAddNormRpow_nonneg (n : ℕ) (m : ℝ) :
    0 ≤ gaussianMomentOneAddNormRpow n m := by
  classical
  unfold gaussianMomentOneAddNormRpow
  refine MeasureTheory.integral_nonneg ?_
  intro z
  have : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
  exact add_nonneg (by norm_num) this

private lemma ouDerivBoundConstant_le_unif {n : ℕ} {t C m : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) (hm : 0 ≤ m) :
    ouDerivBoundConstant (n := n) t C m ≤
      C * (1 + (2 : ℝ) ^ (m + 1)) * gaussianMomentOneAddNormRpow n m + 1 := by
  classical
  -- Unfold and bound `C_affine` by `1 + 2^(m+1)` using `|ρ|^m, |σ|^m ≤ 1` for `t ≥ 0`.
  simp only [ouDerivBoundConstant]
  set ρ : ℝ := Real.exp (-t)
  set σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  set γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  set C_affine : ℝ := 1 + 2 ^ m * (|ρ| ^ m + |σ| ^ m)
  set M : ℝ := ∫ z : Fin n → ℝ, (1 + ‖z‖ ^ m) ∂γn
  have hM_nonneg : 0 ≤ M := by
    apply MeasureTheory.integral_nonneg
    intro z
    have : 0 ≤ ‖z‖ ^ m := Real.rpow_nonneg (norm_nonneg z) m
    exact add_nonneg (by norm_num) this
  have hρ_le_one : |ρ| ≤ 1 := by
    have hρ_pos : 0 < ρ := by simpa [ρ] using Real.exp_pos (-t)
    have hρ_le : ρ ≤ 1 := by
      have : -t ≤ 0 := by linarith
      simpa [ρ] using (Real.exp_le_one_iff.mpr this)
    simpa [abs_of_pos hρ_pos] using hρ_le
  have hσ_le_one : |σ| ≤ 1 := by
    have hσ_nonneg : 0 ≤ σ := Real.sqrt_nonneg _
    have hρ_sq_le_one : ρ ^ 2 ≤ 1 := by
      have hρ_nonneg : 0 ≤ ρ := le_of_lt (Real.exp_pos (-t))
      have hρ_le : ρ ≤ 1 := by
        have : -t ≤ 0 := by linarith
        simpa [ρ] using (Real.exp_le_one_iff.mpr this)
      -- square both sides (ρ ≥ 0)
      have : ρ * ρ ≤ (1 : ℝ) * 1 := by
        exact mul_le_mul hρ_le hρ_le hρ_nonneg (by norm_num)
      simpa [pow_two] using this
    have harg_nonneg : 0 ≤ 1 - ρ ^ 2 := by linarith
    have harg_le_one : 1 - ρ ^ 2 ≤ 1 := by linarith [sq_nonneg ρ]
    have hσ_le : σ ≤ 1 := by
      -- `σ = sqrt(1-ρ^2) ≤ sqrt(1) = 1`
      calc
        σ = Real.sqrt (1 - ρ ^ 2) := by simp [σ]
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt harg_le_one
        _ = 1 := by simp
    simpa [abs_of_nonneg hσ_nonneg] using hσ_le
  have hρm_le_one : |ρ| ^ m ≤ 1 := Real.rpow_le_one (abs_nonneg ρ) hρ_le_one hm
  have hσm_le_one : |σ| ^ m ≤ 1 := Real.rpow_le_one (abs_nonneg σ) hσ_le_one hm
  have hsum_le_two : |ρ| ^ m + |σ| ^ m ≤ 2 := by linarith
  have hC_affine_le : C_affine ≤ 1 + (2 : ℝ) ^ (m + 1) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hpow : (2 : ℝ) ^ m * 2 = (2 : ℝ) ^ (m + 1) := by
      -- `2^(m+1) = 2^m * 2^1 = 2^m * 2`
      simpa [Real.rpow_one] using (Real.rpow_add h2pos m 1).symm
    calc C_affine = 1 + (2 : ℝ) ^ m * (|ρ| ^ m + |σ| ^ m) := by
          simp [C_affine]
      _ ≤ 1 + (2 : ℝ) ^ m * 2 := by gcongr
      _ = 1 + (2 : ℝ) ^ (m + 1) := by simp [hpow]
  have hM_eq : M = gaussianMomentOneAddNormRpow n m := by
    simp [gaussianMomentOneAddNormRpow, M, γn]
  have hmain :
      C * C_affine * M + 1 ≤ C * (1 + (2 : ℝ) ^ (m + 1)) * gaussianMomentOneAddNormRpow n m + 1 := by
    have h_mul :
        C * C_affine * M ≤ C * (1 + (2 : ℝ) ^ (m + 1)) * M := by
      gcongr
    simpa [hM_eq, mul_assoc, mul_left_comm, mul_comm] using add_le_add_right h_mul 1
  simpa [ρ, σ, γn, C_affine, M, hM_eq] using hmain

/-- If `f` is `C^(k+1)` and `‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖ ^ m)`, then for `t > 0`
the same growth bound, with one constant `C'`, holds for `ornsteinUhlenbeckEuc n s f` for every
`s` in `Metric.ball t (t / 2)`. -/
lemma iteratedFDeriv_ornsteinUhlenbeckEuc_norm_bound_on_ball
    {n : ℕ} (k : ℕ) (hk : 0 < k)
    (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth : ContDiff ℝ (k + 1) f)
    (t : ℝ) (ht : 0 < t)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (hf_growth : ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖ ^ m)) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ s ∈ Metric.ball t (t / 2), ∀ x,
        ‖iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc n s f) x‖ ≤ C' * (1 + ‖x‖ ^ m) := by
  classical
  -- Apply the explicit bound `ornsteinUhlenbeckEuc_preserves_polynomial_growth_deriv` and bound
  -- its constant uniformly for `s ≥ 0`.
  let C_in : ℝ := Real.sqrt n ^ k * Real.sqrt n ^ m * C
  have hC_in_nn : 0 ≤ C_in := by
    have hsqrt_n_nn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hsqrt_powk_nn : 0 ≤ Real.sqrt n ^ k := pow_nonneg hsqrt_n_nn k
    have hsqrt_powm_nn : 0 ≤ Real.sqrt n ^ m := Real.rpow_nonneg hsqrt_n_nn m
    have : 0 ≤ Real.sqrt n ^ k * Real.sqrt n ^ m := mul_nonneg hsqrt_powk_nn hsqrt_powm_nn
    nlinarith [this, le_of_lt hC]
  let C' : ℝ := C_in * (1 + (2 : ℝ) ^ (m + 1)) * gaussianMomentOneAddNormRpow n m + 1
  have hC'_pos : 0 < C' := by
    have hpow_nn : 0 ≤ (1 + (2 : ℝ) ^ (m + 1)) := by
      have : 0 ≤ (2 : ℝ) ^ (m + 1) := Real.rpow_nonneg (by norm_num) (m + 1)
      linarith
    have hM_nn : 0 ≤ gaussianMomentOneAddNormRpow n m := gaussianMomentOneAddNormRpow_nonneg n m
    have hterm_nn :
        0 ≤ C_in * (1 + (2 : ℝ) ^ (m + 1)) * gaussianMomentOneAddNormRpow n m := by
      have : 0 ≤ C_in * (1 + (2 : ℝ) ^ (m + 1)) :=
        mul_nonneg hC_in_nn hpow_nn
      exact mul_nonneg this hM_nn
    linarith [hterm_nn]
  refine ⟨C', hC'_pos, ?_⟩
  intro s hs x
  have hs_pos : 0 < s := by
    have : |s - t| < t / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have : t - t / 2 < s := by linarith [abs_lt.mp this |>.1]
    have : 0 < t / 2 := by linarith
    linarith
  have hs_nonneg : 0 ≤ s := le_of_lt hs_pos
  have h0 :
      ‖iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc n s f) x‖ ≤
        ouDerivBoundConstant (n := n) s C_in m * (1 + ‖x‖ ^ m) := by
    -- Apply the pointwise bound at time `s`.
    simpa [C_in] using
      (ornsteinUhlenbeckEuc_preserves_polynomial_growth_deriv (n := n) k hk f hf_smooth s hs_pos
        C m hC hm hf_growth x)
  have h_unif :
      ouDerivBoundConstant (n := n) s C_in m ≤ C' := by
    have h_le := ouDerivBoundConstant_le_unif (n := n) (t := s) (C := C_in) (m := m) hs_nonneg hC_in_nn hm
    simpa [C'] using h_le
  have hpoly_nn : 0 ≤ 1 + ‖x‖ ^ m := by
    have : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg x) m
    linarith
  calc ‖iteratedFDeriv ℝ k (ornsteinUhlenbeckEuc n s f) x‖
      ≤ ouDerivBoundConstant (n := n) s C_in m * (1 + ‖x‖ ^ m) := h0
    _ ≤ C' * (1 + ‖x‖ ^ m) := by
      exact mul_le_mul_of_nonneg_right h_unif hpoly_nn

end Gaussian
