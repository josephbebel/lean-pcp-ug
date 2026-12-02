import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.Helpers.CubeBudgetSigns
import Invariance.FKMW.Lipschitz.Endgame
import Invariance.FKMW.Lipschitz.MollifierConstants
import Invariance.FKMW.Regime.TauCube
open Finset

/-!
# Choice of the smoothing index in the cutoff argument

Parameter choices for the cutoff argument in the proof of the invariance theorem (Theorem 5.8) of
Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice* (CCC 2016).

This file fixes the smoothing index `kFromSigma σ = ⌈128 / σ²⌉` and proves the resulting bounds on
the bump radius (`rOut ≤ σ²/128`), on `k + 1`, and on the kernel-derivative integrals. With this
choice the denominator error `Ed` is at most `σ/32` (`Ed_kFromSigma_le_sigma_div_32`), and the
cutoff bound for Lipschitz test functions no longer involves free smoothing indices or `Ed`
(`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

/-- The standard smoothing index used in the cutoff-mass arguments: `k = ceil(128 / σ^2)`. -/
noncomputable def kFromSigma (σ : ℝ) : ℕ :=
  Nat.ceil (128 / (σ ^ (2 : ℕ)))

lemma massLarge_expanded_of_berryEsseenKernelConst_pow
    {n m : ℕ} {p σ : ℝ}
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              (σ⁻¹ ^ m)
          ≤ Real.sqrt (n : ℝ)) :
    (64 : ℝ) *
        (((130 : ℝ) ^ (3 : ℕ) *
            (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ))) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) *
          (σ⁻¹ ^ m)
      ≤ Real.sqrt (n : ℝ) := by
  set S : ℝ := σ⁻¹ ^ m
  simpa [S, berryEsseenKernelConst, mollifierI3, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm] using hMass_large

lemma massLarge_expanded_of_berryEsseenKernelConst
    {n : ℕ} {p σ : ℝ}
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    (64 : ℝ) *
        (((130 : ℝ) ^ (3 : ℕ) *
            (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ))) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) *
          (σ⁻¹ ^ (7 : ℕ))
      ≤ Real.sqrt (n : ℝ) :=
  massLarge_expanded_of_berryEsseenKernelConst_pow (m := 7) hMass_large

lemma massLarge_berryEsseenKernelConst_of_expanded
    {n : ℕ} {p σ : ℝ}
    (hMass_large :
        (64 : ℝ) *
            (((130 : ℝ) ^ (3 : ℕ) *
                (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|
                  ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ))) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    (64 : ℝ) *
        ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
          (σ⁻¹ ^ (7 : ℕ))
      ≤ Real.sqrt (n : ℝ) := by
  set S : ℝ := σ⁻¹ ^ (7 : ℕ)
  simpa [S, berryEsseenKernelConst, mollifierI3, div_eq_mul_inv, mul_assoc, mul_left_comm,
    mul_comm] using hMass_large

lemma rOut_kFromSigma_le_sigma_sq_div_128 {σ : ℝ} (hσ_pos : 0 < σ) :
    (LipschitzSmoothApprox1D.mollifierBump (kFromSigma σ)).rOut ≤ (σ ^ (2 : ℕ)) / 128 := by
  classical
  set k : ℕ := kFromSigma σ
  have hσ2_pos : 0 < (σ ^ (2 : ℕ) : ℝ) := by positivity
  have hA_pos : 0 < (128 / (σ ^ (2 : ℕ)) : ℝ) := by
    have : 0 < (σ ^ (2 : ℕ) : ℝ) := by positivity
    positivity
  have hk_lower : (128 / (σ ^ (2 : ℕ)) : ℝ) ≤ (k : ℝ) := by
    simpa [k, kFromSigma] using (Nat.le_ceil (128 / (σ ^ (2 : ℕ)) : ℝ))
  have hk1_ge : (128 / (σ ^ (2 : ℕ)) : ℝ) ≤ (k : ℝ) + 1 := by
    exact le_trans hk_lower (le_add_of_nonneg_right (show (0 : ℝ) ≤ 1 by norm_num))
  have h1div :
      (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / (128 / (σ ^ (2 : ℕ))) :=
    one_div_le_one_div_of_le hA_pos hk1_ge
  have hrOut : (LipschitzSmoothApprox1D.mollifierBump k).rOut = (1 : ℝ) / ((k : ℝ) + 1) := by
    simp [LipschitzSmoothApprox1D.mollifierBump_rOut, LipschitzSmoothApprox1D.mollifierRadius,
      div_eq_mul_inv]
  have hσ2_ne : (σ ^ (2 : ℕ) : ℝ) ≠ 0 := hσ2_pos.ne'
  simpa [k, hrOut, div_eq_mul_inv, one_div, hσ2_ne] using h1div

/-- A convenient bound: with `k = ceil(128/σ^2)` and `σ ≤ 1`, we have `k+1 ≤ 130/σ^2`. -/
lemma kFromSigma_add_one_le_130_div_sigma_sq {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    ((kFromSigma σ : ℝ) + 1) ≤ (130 : ℝ) / (σ ^ (2 : ℕ)) := by
  have hσ2_pos : 0 < (σ ^ (2 : ℕ) : ℝ) := by positivity
  have hA_nonneg : 0 ≤ (128 / (σ ^ (2 : ℕ)) : ℝ) := by
    have : 0 < (σ ^ (2 : ℕ) : ℝ) := by positivity
    positivity
  have hceil_lt : (kFromSigma σ : ℝ) < (128 / (σ ^ (2 : ℕ)) : ℝ) + 1 := by
    simpa [kFromSigma] using (Nat.ceil_lt_add_one (a := (128 / (σ ^ (2 : ℕ)) : ℝ)) hA_nonneg)
  have hk1_le : ((kFromSigma σ : ℝ) + 1) ≤ (128 / (σ ^ (2 : ℕ)) : ℝ) + 2 := by
    have hk1_lt : ((kFromSigma σ : ℝ) + 1) < (128 / (σ ^ (2 : ℕ)) : ℝ) + 2 := by
      linarith
    exact le_of_lt hk1_lt
  have hσ2_le_one : (σ ^ (2 : ℕ) : ℝ) ≤ 1 := by
    have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
    exact sq_le_one_of_nonneg_of_le_one hσ_nonneg hσ_le_one
  have h128_2 : (128 / (σ ^ (2 : ℕ)) : ℝ) + 2 ≤ (130 : ℝ) / (σ ^ (2 : ℕ)) := by
    -- It suffices to show `2 ≤ 2 / σ^2`, i.e. `1 ≤ 1/σ^2`, which follows from `σ^2 ≤ 1`.
    have hσ2_ne : (σ ^ (2 : ℕ) : ℝ) ≠ 0 := hσ2_pos.ne'
    have h1 : (1 : ℝ) ≤ (1 : ℝ) / (σ ^ (2 : ℕ)) := by
      have := (one_div_le_one_div_of_le hσ2_pos hσ2_le_one)
      simpa using this
    have h2 : (2 : ℝ) ≤ (2 : ℝ) / (σ ^ (2 : ℕ)) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      simpa [two_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (128 / (σ ^ (2 : ℕ)) : ℝ) + 2
          ≤ (128 / (σ ^ (2 : ℕ)) : ℝ) + (2 / (σ ^ (2 : ℕ)) : ℝ) := by
                simpa [add_assoc, add_left_comm, add_comm] using
                  (add_le_add_left h2 (128 / (σ ^ (2 : ℕ)) : ℝ))
      _ = (130 : ℝ) / (σ ^ (2 : ℕ)) := by
            field_simp [hσ2_ne]
            ring
  exact le_trans hk1_le h128_2

/-- A bound for the `k`-dependent kernel-derivative integral used in Berry--Esseen. -/
lemma integral_abs_iteratedDeriv_three_mollifierKernel_kFromSigma_le
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) ≤
      (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) * mollifierI3 0 := by
  have hσ2_pos : 0 < (σ ^ (2 : ℕ) : ℝ) := by positivity
  have hk1_nonneg : 0 ≤ ((kFromSigma σ : ℝ) + 1) := by positivity
  have hk1_le :
      ((kFromSigma σ : ℝ) + 1) ≤ (130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) := by
    have hσ2_ne : (σ ^ (2 : ℕ) : ℝ) ≠ 0 := hσ2_pos.ne'
    have h1 : ((kFromSigma σ : ℝ) + 1) ≤ (130 : ℝ) / (σ ^ (2 : ℕ)) :=
      kFromSigma_add_one_le_130_div_sigma_sq (σ := σ) hσ_pos hσ_le_one
    simpa [div_eq_mul_inv, one_div, pow_succ, pow_two, mul_assoc, hσ2_ne] using h1
  have hk1_pow3_le :
      ((kFromSigma σ : ℝ) + 1) ^ (3 : ℕ) ≤ (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) := by
    let a : ℝ := (kFromSigma σ : ℝ) + 1
    let b : ℝ := (130 : ℝ) * (σ⁻¹ ^ (2 : ℕ))
    have ha : 0 ≤ a := by
      positivity
    have hb : 0 ≤ b := by positivity
    have hab : a ≤ b := by simpa [a, b] using hk1_le
    have hsq : a * a ≤ b * b := mul_le_mul hab hab ha hb
    have hcube : a * a * a ≤ b * b * b := by
      have hb2 : 0 ≤ b * b := mul_nonneg hb hb
      have := mul_le_mul hsq hab ha hb2
      simpa [mul_assoc] using this
    have hpow3 : a ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := by
      simpa [pow_succ, pow_two, mul_assoc, a, b] using hcube
    have hb3 : b ^ (3 : ℕ) = (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) := by
      -- `(130 * (σ⁻¹)^2)^3 = 130^3 * (σ⁻¹)^6`.
      dsimp [b]
      calc
        ((130 : ℝ) * (σ⁻¹ ^ (2 : ℕ))) ^ (3 : ℕ)
            = (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (2 : ℕ)) ^ (3 : ℕ) := by
                simp [mul_pow]
        _ = (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) := by
              have hpow : (σ⁻¹ ^ (2 : ℕ) : ℝ) ^ (3 : ℕ) = (σ⁻¹ : ℝ) ^ (6 : ℕ) := by
                simpa using (pow_mul (σ⁻¹ : ℝ) 2 3).symm
              have := congrArg (fun t : ℝ => (130 : ℝ) ^ (3 : ℕ) * t) hpow
              simpa [mul_assoc] using this
    calc
      a ^ (3 : ℕ) ≤ b ^ (3 : ℕ) := hpow3
      _ = (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) := hb3
  -- Use the exact scaling lemma, then apply the bound on `(k+1)^3`.
  have hI0_nonneg : 0 ≤ mollifierI3 0 := mollifierI3_nonneg 0
  have hscale :=
    LipschitzSmoothApprox1D.integral_abs_iteratedDeriv_three_mollifierKernel_eq (k := kFromSigma σ)
  rw [hscale]
  have : (0 : ℝ) ≤ mollifierI3 0 := mollifierI3_nonneg 0
  exact mul_le_mul_of_nonneg_right hk1_pow3_le this

/-- With `k = kFromSigma σ` and `0 < σ ≤ 1`, the Berry–Esseen-type denominator error
`Ed = (∫|κ'''|/6) (1/sqrt(p(1-p)) + 3)/sqrt n + 2 (1/σ) rOut` is at most `σ/32`, provided `n` is
large enough (`hMass_large`). -/
lemma Ed_kFromSigma_le_sigma_div_32
    {n : ℕ} (hn_pos : 0 < n)
    {p σ : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    let k : ℕ := kFromSigma σ
    let Ed : ℝ :=
      (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
        2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
    Ed ≤ σ / 32 := by
  classical
  intro k Ed
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := by
    have : 0 < (n : ℝ) := by exact_mod_cast hn_pos
    positivity
  have hp' : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos

  -- Bound the `rOut` (mollification) contribution: `≤ σ/64`.
  have hrOut : (LipschitzSmoothApprox1D.mollifierBump k).rOut ≤ (σ ^ (2 : ℕ)) / 128 := by
    simpa [k] using rOut_kFromSigma_le_sigma_sq_div_128 (σ := σ) hσ_pos
  have hnorm_inv : ((‖(1 / σ : ℝ)‖₊ : ℝ)) = (1 / σ) := by
    have hnonneg : 0 ≤ (1 / σ : ℝ) := by positivity
    calc
      (‖(1 / σ : ℝ)‖₊ : ℝ) = ‖(1 / σ : ℝ)‖ := by simp
      _ = (1 / σ : ℝ) := by simpa using Real.norm_of_nonneg hnonneg
  have hEd2 : 2 * ((‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) ≤ σ / 64 := by
    have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
    calc
      2 * ((‖(1 / σ : ℝ)‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
          ≤ 2 * ((‖(1 / σ : ℝ)‖₊ : ℝ) * ((σ ^ (2 : ℕ)) / 128)) := by
                gcongr
      _ = 2 * ((1 / σ) * ((σ ^ (2 : ℕ)) / 128)) := by
            rw [hnorm_inv]
      _ = σ / 64 := by
            have hmul : (1 / σ : ℝ) * (σ ^ (2 : ℕ) : ℝ) = σ := by
              simp [pow_two, hσ_ne]
            have hmul' : (1 / σ : ℝ) * ((σ ^ (2 : ℕ)) / 128) = σ / 128 := by
              calc
                (1 / σ : ℝ) * ((σ ^ (2 : ℕ)) / 128)
                    = ((1 / σ : ℝ) * (σ ^ (2 : ℕ))) / 128 := by ring
                _ = σ / 128 := by rw [hmul]
            calc
              2 * ((1 / σ) * ((σ ^ (2 : ℕ)) / 128))
                  = 2 * (σ / 128) := by rw [hmul']
              _ = σ / 64 := by ring

  -- Bound the Berry–Esseen contribution: `≤ σ/64`, using `hMass_large`.
  have hI_le :
      (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
        ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) ≤
        (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) *
          mollifierI3 0 := by
    simpa [k] using
      integral_abs_iteratedDeriv_three_mollifierKernel_kFromSigma_le (σ := σ) hσ_pos hσ_le_one
  let const : ℝ :=
    ((130 : ℝ) ^ (3 : ℕ) * mollifierI3 0 / 6) *
      ((1 / Real.sqrt (p * (1 - p))) + 3)
  have hconst_nonneg : 0 ≤ const := by
    have hsqrt_pos : 0 < Real.sqrt (p * (1 - p)) := by positivity
    have hfac_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
      have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
      positivity
    have h130_nonneg : 0 ≤ (130 : ℝ) ^ (3 : ℕ) := by positivity
    have h6_nonneg : 0 ≤ (6 : ℝ) := by norm_num
    refine mul_nonneg ?_ hfac_nonneg
    refine div_nonneg ?_ (show (0 : ℝ) ≤ 6 by norm_num)
    exact mul_nonneg h130_nonneg (mollifierI3_nonneg 0)
  have hMass_large' :
      (64 : ℝ) * (const * (σ⁻¹ ^ (7 : ℕ))) ≤ Real.sqrt (n : ℝ) := by
    have hMass_large_expanded :=
      massLarge_expanded_of_berryEsseenKernelConst (n := n) (p := p) (σ := σ) hMass_large
    convert hMass_large_expanded using 1
    simp [const, mollifierI3]
    ring
  have hcore : const * (σ⁻¹ ^ (7 : ℕ)) / Real.sqrt (n : ℝ) ≤ (1 / 64 : ℝ) := by
    -- Multiply through by `√n > 0`.
    refine (div_le_iff₀ hsqrt_pos).2 ?_
    have : const * (σ⁻¹ ^ (7 : ℕ)) ≤ Real.sqrt (n : ℝ) / 64 := by
      refine (le_div_iff₀ (by norm_num : (0 : ℝ) < 64)).2 ?_
      simpa [mul_assoc, mul_left_comm, mul_comm] using hMass_large'
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  have hEd1 : (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) ≤ σ / 64 := by
    have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos
    have hσinv_pow7_pos : 0 < (σ⁻¹ ^ (7 : ℕ) : ℝ) := by positivity
    have hσ_mul : σ * (σ⁻¹ ^ (7 : ℕ) : ℝ) = (σ⁻¹ ^ (6 : ℕ) : ℝ) := by
      -- `σ * σ^{-7} = σ^{-6}`.
      simp [pow_succ, mul_comm, hσ_ne]
    -- First use the integral bound to dominate the entire prefactor by `const * σ^{-6}`.
    have hfac_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
      have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
      positivity
    have hσinv6_nonneg : 0 ≤ (σ⁻¹ ^ (6 : ℕ) : ℝ) := by positivity
    have hI_div6 :
        ((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t| ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3)
          ≤ const * (σ⁻¹ ^ (6 : ℕ)) := by
      have hI_div6' :
          (∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t| ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6 ≤
            ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) * mollifierI3 0) / 6 := by
        gcongr
      have hmul := mul_le_mul_of_nonneg_right hI_div6' hfac_nonneg
      simpa [const, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hmul
    have hsqrt_nonneg : 0 ≤ Real.sqrt (n : ℝ) := le_of_lt hsqrt_pos
    have hI_div_sqrt := (div_le_div_of_nonneg_right hI_div6 hsqrt_nonneg)
    -- Rewrite `σ^{-6}` as `σ * σ^{-7}` and use `hcore`.
    have hσ_mul' : (σ⁻¹ ^ (6 : ℕ) : ℝ) = σ * (σ⁻¹ ^ (7 : ℕ) : ℝ) := by
      simp [pow_succ, mul_comm, hσ_ne]
    calc
      (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
            ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
          ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ))
          ≤ (const * (σ⁻¹ ^ (6 : ℕ))) / Real.sqrt (n : ℝ) := by
              simpa [div_eq_mul_inv, mul_assoc] using hI_div_sqrt
      _ = σ * (const * (σ⁻¹ ^ (7 : ℕ))) / Real.sqrt (n : ℝ) := by
            simp [hσ_mul', mul_assoc, mul_comm]
      _ ≤ σ * (1 / 64 : ℝ) := by
            have := mul_le_mul_of_nonneg_left hcore (le_of_lt hσ_pos)
            simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using this
      _ = σ / 64 := by ring

  have : Ed ≤ σ / 64 + σ / 64 := by
    simpa [Ed, add_assoc, add_left_comm, add_comm] using add_le_add hEd1 hEd2
  have hsum : σ / 64 + σ / 64 = σ / 32 := by ring
  rw [hsum] at this
  exact this

/-- The cutoff bound
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0` with both
smoothing indices set to `kFromSigma σ`. As stated, the conclusion only asserts that *some*
`En Ed` work, with no constraint on them, so it is trivially satisfiable; the constrained form is
`abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1) (hσ_le_one : σ ≤ 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ))
    (M : ℝ) (hM : 0 < M) :
    ∃ En Ed : ℝ,
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En +
              |gaussianMeanP n p (fun x =>
                  centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| * Ed) / (σ / 32) := by
  classical
  let k : ℕ := kFromSigma σ
  have hMass_large_expanded :=
    massLarge_expanded_of_berryEsseenKernelConst (n := n) (p := p) (σ := σ) hMass_large
  simpa [k] using
    (abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one) (hσ_le_one := hσ_le_one)
      (kNum := k) (kDen := k) (hMass_large := hMass_large_expanded)
      (M := M) (hM := hM))

/-! ### The choice `k = kFromSigma σ`: denominator error at most `σ/32` -/

/-- With `k = kFromSigma σ` and `n` large enough (`hMass_large`), the cube and Gaussian means of the
cutoff `triBump σ` of the standardized sum differ by at most `σ/32`. -/
lemma abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_sigma_div_32_of_kFromSigma
    {n r : ℕ} (hn_pos : 0 < n)
    {p σ : ℝ} (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp : p = (r : ℝ) / n)
    (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ)) :
    |cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) -
        Gaussian.gaussianMean n (fun z : Fin n → ℝ => CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤
      σ / 32 := by
  classical
  let k : ℕ := kFromSigma σ
  -- Start from the Berry–Esseen-type comparison bound at `k`.
  have hBE :
      |cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤
        (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
          2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut) := by
    simpa [StandardizedWeight.SBool] using
      (CutoffMassCubeLowerBound.abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_BE_add_two_delta
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hp (σ := σ) hσ_pos (k := k))
  -- Bound the RHS by `σ/32` via the `kFromSigma` quantitative lemma.
  have hEd :
      let Ed : ℝ :=
        (((∫ t, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel k) t|
              ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ)) / 6) *
            ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) +
          2 * ((‖((1 / σ : ℝ))‖₊ : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)
      Ed ≤ σ / 32 := by
    have := Ed_kFromSigma_le_sigma_div_32 (n := n) hn_pos (p := p) hp_pos hp_lt_one
      (σ := σ) hσ_pos hσ_le_one (by simpa [k] using hMass_large)
    simpa [k] using this
  refine le_trans hBE ?_
  simpa using hEd

/-- The explicit numerator error `En` of the cutoff argument for a `C`-Lipschitz test truncated at
height `M` and mollified with index `k`: the truncation errors `(C²/M) (E_𝒢[f²] + E_μ[f²])`, the
mollification error `2 C rOut`, and the smooth-invariance error `EnSmooth_prod_triBump_mollify`. -/
noncomputable def En_prod_triBump_trunc_mollify
    (n r : ℕ) (p : ℝ) (f : Slice n r → ℝ) (d : ℕ)
    (τcube : ℝ) (σ : ℝ) (M : ℝ) (C : NNReal) (k : ℕ) : ℝ :=
  ((C : ℝ) ^ 2 / M) *
        Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
          (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
    ((C : ℝ) ^ 2 / M) *
        cubeMeanP n p (fun x : Fin n → Bool =>
          (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
    (2 * ((C : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)) +
    EnSmooth_prod_triBump_mollify n p d τcube σ M k k

set_option maxHeartbeats 100000 in
/-- Invariance bound for a `C`-Lipschitz test `ψ` with the smoothing index `kFromSigma σ` and the
denominator error replaced by `σ/32`: for `f` of degree at most `d`, variance at most `1` and slice
influences at most `τslice`, the Gaussian and slice means of `ψ ∘ f` differ by at most
`σ s(n,p) C sqrt(…) + En / (σ/32) + |E_𝒢[ψ(f) - ψ(0)]|`, where
`En = En_prod_triBump_trunc_mollify … (τcubeCCC2016 n p d τslice) σ M C (kFromSigma σ)`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_noEd
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (σ : ℝ) (hσ_pos : 0 < σ) (hσ_lt_one : σ < 1) (hσ_le_one : σ ≤ 1)
    (hMass_large :
        (64 : ℝ) *
            ((130 : ℝ) ^ (3 : ℕ) * berryEsseenKernelConst p 0) *
              (σ⁻¹ ^ (7 : ℕ))
          ≤ Real.sqrt (n : ℝ))
    (M : ℝ) (hM : 0 < M) :
    ∃ En : ℝ,
      En =
        (let τcube : ℝ := Invariance.FKMW.τcubeCCC2016 n p d τslice
         Invariance.FKMW.En_prod_triBump_trunc_mollify
            (n := n) (r := r) (p := p) (f := f) (d := d)
            (τcube := τcube) (σ := σ) (M := M) (C := ⟨C, le_of_lt hC_pos⟩) (k := kFromSigma σ)) ∧
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En / (σ / 32)) +
            |gaussianMeanP n p (fun x =>
                centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| := by
  classical
  -- Work with the centered-at-zero function `ψ0`, so that `ψ0 0 = 0`.
  let ψ0 : ℝ → ℝ := centeredAtZero ψ
  have hψ0_zero : ψ0 0 = 0 := by simpa [ψ0] using (centeredAtZero_zero ψ)
  have hψ0_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ0 :=
    LipschitzWith.centeredAtZeroFn (C := ⟨C, le_of_lt hC_pos⟩) (ψ := ψ) hψ_lip

  -- Normalize `DecidableEq` to match the influence-transfer lemma.
  let : DecidableEq (Fin n) := instDecidableEqFin n

  -- Derive a uniform cube influence bound `τcube` from the slice influence hypothesis.
  have hd_small : 2 * d ≤ n :=
    two_mul_d_le_of_n_large (n := n) (d := d) (p := p) hp_pos hp_lt_one hn_large
  let τcube : ℝ := τcubeCCC2016 n p d τslice
  have h_infl_le :
      ∀ k : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
            (harmonicExtensionBool (n := n) (r := r) f) k ≤ τcube := by
    intro k
    -- Coefficients in the affine transfer bound.
    let A : ℝ :=
      ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
          (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)))
    let B : ℝ :=
      ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
          ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2))
    have h_aff :=
      cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree_noMean
        (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (hd_small := hd_small)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half)
        (hn_large := hn_large) (hVar := hVar) k
    have hk : sliceInfluence (n := n) (r := r) f k ≤ τslice := h_low_influence k
    have hA_nonneg : 0 ≤ A := by
      have hd_le_n : d ≤ n := by
        exact le_trans (Nat.le_mul_of_pos_left (m := d) (n := 2) (by decide : 0 < 2)) hd_small
      simpa [A, Nat.cast_sub hd_le_n] using
        tauCubeAffineCoeffNonneg (n := n) (d := d) (p := p) hn_pos hd_small hp_pos hp_lt_one
    -- Plug `sliceInfluence ≤ τslice` into the affine bound.
    have hplug :
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) k ≤
          A * τslice + B := by
      calc
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) k ≤
            A * sliceInfluence (n := n) (r := r) f k + B := by
              simpa [A, B] using h_aff
        _ ≤ A * τslice + B := by
              gcongr
    simpa [τcube, τcubeCCC2016, A, B] using hplug

  -- Fix the smoothing index `k = kFromSigma σ`.
  let k : ℕ := kFromSigma σ
  let Cnn : NNReal := ⟨C, le_of_lt hC_pos⟩

  -- Denominator lower bound.
  have hden_lb :
      (σ / 32 : ℝ) ≤ cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) := by
    have hMass_large_expanded :=
      massLarge_expanded_of_berryEsseenKernelConst (n := n) (p := p) (σ := σ) hMass_large
    simpa [StandardizedWeight.SBool] using
      (CutoffMassCubeLowerBound.cubeMeanP_triBump_SBool_ge_sigma_div_thirtytwo_of_large_n
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hp σ hσ_pos hσ_le_one
        hMass_large_expanded)

  -- Denominator comparison bound with `Ed = σ/32`.
  have hden_sigma32 :
      |cubeMeanP n p (fun x => CutoffBump.triBump σ (StandardizedWeight.SBool n r p x)) -
          Gaussian.gaussianMean n (fun z : Fin n → ℝ => CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ)))| ≤
        σ / 32 := by
    simpa [CutoffBump.triBump] using
      (abs_cubeMeanP_triBump_SBool_sub_gaussianMean_triBump_le_sigma_div_32_of_kFromSigma
        (n := n) (r := r) hn_pos (p := p) hp_pos hp_lt_one hp
        (σ := σ) hσ_pos hσ_le_one hMass_large)

  -- Numerator bound (truncate+mollify for Lipschitz `ψ0` and cutoff mollification on `triBump`).
  have hnum_exists :
      ∃ EnSmooth : ℝ,
        EnSmooth = EnSmooth_prod_triBump_mollify n p d τcube σ M k k ∧
        |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
              ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
                CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
            cubeMeanP n p (fun x : Fin n → Bool =>
              ψ0 (harmonicExtensionBool (n := n) (r := r) f x) *
                CutoffBump.triBump σ (StandardizedWeight.SBool n r p x))|
          ≤
            ((Cnn : ℝ) ^ 2 / M) *
                Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
                  (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
              ((Cnn : ℝ) ^ 2 / M) *
                cubeMeanP n p (fun x : Fin n → Bool =>
                  (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
              (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)) +
              EnSmooth := by
    -- `centeredAtZero ψ0 = ψ0` since `ψ0 0 = 0`.
    simpa [StandardizedWeight.SBool, centeredAtZero, hψ0_zero, ψ0, sub_eq_add_neg] using
      (Invariance.FKMW.abs_gaussianMean_sub_cubeMeanP_prod_triBump_SBool_le_of_trunc_mollify
        (n := n) (r := r) (hn_pos := hn_pos)
        (f := f) (p0 := p) (hp := hp) (hp0 := hp_pos) (hp1 := hp_lt_one)
        (d := d) (hd := hd) (hdeg := hdeg)
        (hn_large := hn_large) (hVar := hVar)
        (τ := τcube) (h_infl_le := h_infl_le)
        (σ := σ) (hσ_pos := hσ_pos)
        (C := Cnn) (ψ := ψ0) (hψ := hψ0_lip)
        (M := M) (hM := hM)
        (kPsi := k) (kChi := k))
  rcases hnum_exists with ⟨EnSmooth, hEnSmooth, hnum_bound⟩
  have hnum_bound' :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
              CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            ψ0 (harmonicExtensionBool (n := n) (r := r) f x) *
              CutoffBump.triBump σ (StandardizedWeight.SBool n r p x))|
        ≤
          ((Cnn : ℝ) ^ 2 / M) *
              Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
                (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
            ((Cnn : ℝ) ^ 2 / M) *
              cubeMeanP n p (fun x : Fin n → Bool =>
                (harmonicExtensionBool (n := n) (r := r) f x) ^ 2) +
            (2 * ((Cnn : ℝ) * (LipschitzSmoothApprox1D.mollifierBump k).rOut)) +
            EnSmooth_prod_triBump_mollify n p d τcube σ M k k := by
    simpa [hEnSmooth] using hnum_bound
  clear hnum_bound EnSmooth hEnSmooth

  -- The numerator error `En` for the abstract cutoff inequality.
  let En : ℝ := En_prod_triBump_trunc_mollify n r p f d τcube σ M Cnn k
  have hnum :
      |Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            ψ0 (harmonicExtension (n := n) (r := r) f (fun i => Real.sqrt (p * (1 - p)) * z i)) *
              CutoffBump.triBump σ ((∑ i : Fin n, z i) / Real.sqrt (n : ℝ))) -
          cubeMeanP n p (fun x : Fin n → Bool =>
            ψ0 (harmonicExtensionBool (n := n) (r := r) f x) *
              CutoffBump.triBump σ (StandardizedWeight.SBool n r p x))|
        ≤ En := by
    simpa [En, En_prod_triBump_trunc_mollify] using hnum_bound'

  -- Apply the abstract cutoff inequality with `Ed := σ/32`.
  have hmain0 :
      |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En + |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| * (σ / 32)) / (σ / 32) := by
    have hdeg' : ∀ s : ℕ, d < s → degreeProj s f = 0 := by
      intro s hs; simpa using hdeg s hs
    simpa [CutoffBump.triBump, StandardizedWeight.SBool, ψ0] using
      (abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f)
        (d := d) (hd := hd) (hdeg := hdeg')
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (ψ := ψ0) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ0_lip)
        (hVar := hVar)
        (σ := σ) (hσ_pos := hσ_pos) (hσ_lt_one := hσ_lt_one)
        (hden_lb := hden_lb)
        (En := En) (hnum := hnum)
        (Ed := (σ / 32)) (hden := by simpa [abs_sub_comm] using hden_sigma32))

  -- Simplify the last fraction and rewrite back to the original `ψ`.
  have hσ32_pos : 0 < (σ / 32 : ℝ) := sigma_div_32_pos hσ_pos
  have hσ32_ne : (σ / 32 : ℝ) ≠ 0 := ne_of_gt hσ32_pos
  have hfrac' :
      (|gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| * (σ / 32) + En) / (σ / 32)
        = |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| + En / (σ / 32) := by
    have hmul :
        (|gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| * (σ / 32)) / (σ / 32)
          = |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| := by
      simpa using
        (mul_div_cancel_right₀
          (|gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))|)
          hσ32_ne)
    simp [add_div, hmul, add_comm]

  -- Rewrite `gaussianMeanP ψ0 = gaussianMeanP ψ - ψ 0` (integrability from Lipschitz).
  have h_int :
      MeasureTheory.Integrable (fun x : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * x i)))
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
    simpa [Gaussian.gaussianPi] using
      (GaussianIntegrability.integrable_psi_harmonicExtension_affine_gaussianPi_of_lipschitz
        (n := n) (r := r) (f := f) (p := p) (ψ := ψ) (K := ⟨C, le_of_lt hC_pos⟩) hψ_lip)
  have hgauss0 :
      gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x)) =
        gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) - ψ 0 := by
    simpa [ψ0] using
      (gaussianMeanP_centeredAtZero_eq_sub_const (n := n) (p := p) (g := harmonicExtension f)
        (ψ := ψ) (h_int := h_int))
  have hslice0 :
      sliceAvgBool n r (fun x => ψ0 (harmonicExtensionBool (n := n) (r := r) f x)) =
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) - ψ 0 := by
    simpa [ψ0] using
      (sliceAvgBool_centeredAtZero_eq_sub_const (n := n) (r := r) (hrn := hrn)
        (ψ := ψ) (g := fun x => harmonicExtensionBool (n := n) (r := r) f x))

  refine ⟨En, ?_, ?_⟩
  · -- `En` is the explicit error term in the statement.
    simp [En, τcube, τcubeCCC2016, Cnn, k]
  · -- Use `hmain0`, then rewrite the LHS (constants cancel) and simplify the division term.
    have hmain1 :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (En + |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| * (σ / 32)) / (σ / 32) := by
      -- Rewrite `ψ0`-expectations as `ψ`-expectations minus the same constant `ψ 0`.
      simpa [hgauss0, hslice0, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hmain0
    have hfrac'' :
        (En + |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| * (σ / 32)) / (σ / 32) =
          |gaussianMeanP n p (fun x => ψ0 (harmonicExtension (n := n) (r := r) f x))| + En / (σ / 32) := by
      simpa [add_comm, add_left_comm, add_assoc] using hfrac'
    simpa [hfrac'', ψ0, add_assoc, add_left_comm, add_comm] using hmain1

end

end

end
