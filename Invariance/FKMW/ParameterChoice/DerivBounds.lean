import Invariance.FKMW.ParameterChoice.Pow4
import Invariance.FKMW.Lipschitz.MollifyScaling
open Finset

/-!
# Derivative-integral bounds for the mollification indices `kFromSigma`, `kFromSigmaPow4`

In the proof of the invariance principle of Filmus–Kindler–Mossel–Wimmer (*Invariance principle on
the slice*, CCC 2016), the smooth-test-function error term `EnSmooth_prod_triBump_mollify` contains
the factors `∫ |deriv (mollifierKernel k)|` and `∫ |iteratedDeriv 2 (mollifierKernel k)|`, for the
mollification index of `ψ` and that of the cutoff. With `k = kFromSigma σ = ⌈128/σ²⌉` and
`k = kFromSigmaPow4 σ = ⌈128/σ⁴⌉` (and `0 < σ ≤ 1`), this file bounds them by
`130 σ^{-2}`, `130² σ^{-4}`, `130 σ^{-4}` and `130² σ^{-8}` times the corresponding integral for
`mollifierKernel 0`. The third-derivative analogues are
`integral_abs_iteratedDeriv_three_mollifierKernel_kFromSigma_le` and
`integral_abs_iteratedDeriv_three_mollifierKernel_kFromSigmaPow4_le`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open LipschitzSmoothApprox1D

/-! ### `kFromSigma` bounds (scale `σ^{-2}`) -/

/-- `∫ |(mollifierKernel (kFromSigma σ))'| ≤ 130 σ^{-2} ∫ |(mollifierKernel 0)'|` for
`0 < σ ≤ 1`. -/
lemma integral_abs_deriv_mollifierKernel_kFromSigma_le
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    (∫ t : ℝ, |deriv (mollifierKernel (kFromSigma σ)) t|) ≤
      (130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|) := by
  -- Scaling identity: `∫ |(mollifierKernel k)'| = (k+1) * ∫ |(mollifierKernel 0)'|`.
  have hscale :
      (∫ t : ℝ, |deriv (mollifierKernel (kFromSigma σ)) t|) =
        ((kFromSigma σ : ℝ) + 1) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|) := by
    simpa using (LipschitzSmoothApprox1D.integral_abs_deriv_mollifierKernel_eq (k := kFromSigma σ))
  -- Bound `k+1`.
  have hk1_le :
      ((kFromSigma σ : ℝ) + 1) ≤ (130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) := by
    have h :=
      kFromSigma_add_one_le_130_div_sigma_sq (σ := σ) hσ_pos hσ_le_one
    have hσ2_pos : 0 < (σ ^ (2 : ℕ) : ℝ) := by positivity
    have hσ2_ne : (σ ^ (2 : ℕ) : ℝ) ≠ 0 := hσ2_pos.ne'
    simpa [div_eq_mul_inv, one_div, pow_succ, pow_two, mul_assoc, hσ2_ne] using h
  have hI0_nonneg :
      0 ≤ (∫ t : ℝ, |deriv (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have := mul_le_mul_of_nonneg_right hk1_le hI0_nonneg
  simpa [hscale, mul_assoc, mul_left_comm, mul_comm] using this

/-- `∫ |(mollifierKernel (kFromSigma σ))''| ≤ 130² σ^{-4} ∫ |(mollifierKernel 0)''|` for
`0 < σ ≤ 1`. -/
lemma integral_abs_iteratedDeriv_two_mollifierKernel_kFromSigma_le
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel (kFromSigma σ)) t|) ≤
      (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) *
        (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) := by
  -- Scaling identity.
  have hscale :
      (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel (kFromSigma σ)) t|) =
        ((kFromSigma σ : ℝ) + 1) ^ (2 : ℕ) *
          (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) := by
    simpa using
      (LipschitzSmoothApprox1D.integral_abs_iteratedDeriv_two_mollifierKernel_eq (k := kFromSigma σ))
  -- Bound `k+1` and then square.
  have hk1_le :
      ((kFromSigma σ : ℝ) + 1) ≤ (130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) := by
    have h :=
      kFromSigma_add_one_le_130_div_sigma_sq (σ := σ) hσ_pos hσ_le_one
    have hσ2_pos : 0 < (σ ^ (2 : ℕ) : ℝ) := by positivity
    have hσ2_ne : (σ ^ (2 : ℕ) : ℝ) ≠ 0 := hσ2_pos.ne'
    simpa [div_eq_mul_inv, one_div, pow_succ, pow_two, mul_assoc, hσ2_ne] using h
  have hk1_nonneg : 0 ≤ ((kFromSigma σ : ℝ) + 1) := by positivity
  have hk1_pow2_le :
      ((kFromSigma σ : ℝ) + 1) ^ (2 : ℕ) ≤ (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) := by
    -- Start from the cleaner bound `k+1 ≤ 130/σ^2` and square it.
    have hk1_le_div :
        ((kFromSigma σ : ℝ) + 1) ≤ (130 : ℝ) / (σ ^ (2 : ℕ)) :=
      kFromSigma_add_one_le_130_div_sigma_sq (σ := σ) hσ_pos hσ_le_one
    have hpow :
        ((kFromSigma σ : ℝ) + 1) ^ (2 : ℕ) ≤ ((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hk1_nonneg hk1_le_div (2 : ℕ)
    have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
    have hsimp :
        ((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (2 : ℕ) =
          (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) := by
      calc
        ((130 : ℝ) / (σ ^ (2 : ℕ))) ^ (2 : ℕ)
            = (130 : ℝ) ^ (2 : ℕ) / (σ ^ (2 : ℕ)) ^ (2 : ℕ) := by
                simp [div_pow]
        _ = (130 : ℝ) ^ (2 : ℕ) / (σ ^ (4 : ℕ)) := by
              simpa using congrArg (fun t : ℝ => (130 : ℝ) ^ (2 : ℕ) / t)
                (by
                  simpa using (pow_mul (σ : ℝ) (2 : ℕ) (2 : ℕ)).symm)
        _ = (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) := by
              simp [div_eq_mul_inv, inv_pow]
    simpa [hsimp] using hpow
  have hI0_nonneg :
      0 ≤ (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have := mul_le_mul_of_nonneg_right hk1_pow2_le hI0_nonneg
  simpa [hscale, mul_assoc, mul_left_comm, mul_comm] using this

/-! ### `kFromSigmaPow4` bounds (scale `σ^{-4}`) -/

/-- `∫ |(mollifierKernel (kFromSigmaPow4 σ))'| ≤ 130 σ^{-4} ∫ |(mollifierKernel 0)'|` for
`0 < σ ≤ 1`. -/
lemma integral_abs_deriv_mollifierKernel_kFromSigmaPow4_le
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    (∫ t : ℝ, |deriv (mollifierKernel (kFromSigmaPow4 σ)) t|) ≤
      (130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|) := by
  have hscale :
      (∫ t : ℝ, |deriv (mollifierKernel (kFromSigmaPow4 σ)) t|) =
        ((kFromSigmaPow4 σ : ℝ) + 1) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|) := by
    simpa using
      (LipschitzSmoothApprox1D.integral_abs_deriv_mollifierKernel_eq (k := kFromSigmaPow4 σ))
  have hk1_le_div :
      ((kFromSigmaPow4 σ : ℝ) + 1) ≤ (130 : ℝ) / (σ ^ (4 : ℕ)) :=
    kFromSigmaPow4_add_one_le_130_div_sigma_pow_four (σ := σ) hσ_pos hσ_le_one
  have hk1_le :
      ((kFromSigmaPow4 σ : ℝ) + 1) ≤ (130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) := by
    have hσ4_pos : 0 < (σ ^ (4 : ℕ) : ℝ) := by positivity
    have hσ4_ne : (σ ^ (4 : ℕ) : ℝ) ≠ 0 := hσ4_pos.ne'
    simpa [div_eq_mul_inv, one_div, pow_succ, pow_two, mul_assoc, hσ4_ne] using hk1_le_div
  have hI0_nonneg :
      0 ≤ (∫ t : ℝ, |deriv (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have := mul_le_mul_of_nonneg_right hk1_le hI0_nonneg
  simpa [hscale, mul_assoc, mul_left_comm, mul_comm] using this

/-- `∫ |(mollifierKernel (kFromSigmaPow4 σ))''| ≤ 130² σ^{-8} ∫ |(mollifierKernel 0)''|` for
`0 < σ ≤ 1`. -/
lemma integral_abs_iteratedDeriv_two_mollifierKernel_kFromSigmaPow4_le
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel (kFromSigmaPow4 σ)) t|) ≤
      (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) *
        (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) := by
  have hscale :
      (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel (kFromSigmaPow4 σ)) t|) =
        ((kFromSigmaPow4 σ : ℝ) + 1) ^ (2 : ℕ) *
          (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) := by
    simpa using
      (LipschitzSmoothApprox1D.integral_abs_iteratedDeriv_two_mollifierKernel_eq (k := kFromSigmaPow4 σ))
  have hk1_le_div :
      ((kFromSigmaPow4 σ : ℝ) + 1) ≤ (130 : ℝ) / (σ ^ (4 : ℕ)) :=
    kFromSigmaPow4_add_one_le_130_div_sigma_pow_four (σ := σ) hσ_pos hσ_le_one
  have hk1_le :
      ((kFromSigmaPow4 σ : ℝ) + 1) ≤ (130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) := by
    have hσ4_pos : 0 < (σ ^ (4 : ℕ) : ℝ) := by positivity
    have hσ4_ne : (σ ^ (4 : ℕ) : ℝ) ≠ 0 := hσ4_pos.ne'
    simpa [div_eq_mul_inv, one_div, pow_succ, pow_two, mul_assoc, hσ4_ne] using hk1_le_div
  have hk1_nonneg : 0 ≤ ((kFromSigmaPow4 σ : ℝ) + 1) := by positivity
  have hk1_pow2_le :
      ((kFromSigmaPow4 σ : ℝ) + 1) ^ (2 : ℕ) ≤ (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) := by
    have hk1_le_div :
        ((kFromSigmaPow4 σ : ℝ) + 1) ≤ (130 : ℝ) / (σ ^ (4 : ℕ)) :=
      kFromSigmaPow4_add_one_le_130_div_sigma_pow_four (σ := σ) hσ_pos hσ_le_one
    have hpow :
        ((kFromSigmaPow4 σ : ℝ) + 1) ^ (2 : ℕ) ≤ ((130 : ℝ) / (σ ^ (4 : ℕ))) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hk1_nonneg hk1_le_div (2 : ℕ)
    have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
    have hsimp :
        ((130 : ℝ) / (σ ^ (4 : ℕ))) ^ (2 : ℕ) =
          (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) := by
      calc
        ((130 : ℝ) / (σ ^ (4 : ℕ))) ^ (2 : ℕ)
            = (130 : ℝ) ^ (2 : ℕ) / (σ ^ (4 : ℕ)) ^ (2 : ℕ) := by
                simp [div_pow]
        _ = (130 : ℝ) ^ (2 : ℕ) / (σ ^ (8 : ℕ)) := by
              simpa using congrArg (fun t : ℝ => (130 : ℝ) ^ (2 : ℕ) / t)
                (by
                  simpa using (pow_mul (σ : ℝ) (4 : ℕ) (2 : ℕ)).symm)
        _ = (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) := by
              simp [div_eq_mul_inv, inv_pow]
    simpa [hsimp] using hpow
  have hI0_nonneg :
      0 ≤ (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have := mul_le_mul_of_nonneg_right hk1_pow2_le hI0_nonneg
  simpa [hscale, mul_assoc, mul_left_comm, mul_comm] using this

end

end

end

end Invariance.FKMW
