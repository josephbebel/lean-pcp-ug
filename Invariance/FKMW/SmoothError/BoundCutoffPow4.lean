import Invariance.FKMW.Lipschitz.Numerator
import Invariance.FKMW.ParameterChoice.DerivBounds
import Invariance.FKMW.ParameterChoice.Pow4
import Invariance.FKMW.ParameterChoice.Basic
import Invariance.FKMW.Sigma.Expressions
import Mathlib.Tactic
open Finset

/-!
# Explicit bound for the smooth-invariance error term `EnSmooth_prod_triBump_mollify`

An upper bound for

`a = EnSmooth_prod_triBump_mollify ... σ 1 (kFromSigma σ) (kFromSigmaPow4 σ)`

(smoothing index `⌈128/σ²⌉` for the test function and `⌈128/σ⁴⌉` for the cutoff), by an explicit
expression in terms of
- the mollifier-kernel integral constants at `k = 0`,
- powers of `σ⁻¹`,
- the cube-influence bound `τ`,
- and the sum-of-influences bound `T = 10d/(p(1-p))`.

Turning this bound into an `O_p(δ)` estimate at the paper's `σ` is a separate step.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open LipschitzSmoothApprox1D CubeGaussian

/-! ### Abbreviations for the sum-of-influences bound -/

/-- The factor `A = (ρ_p²)^d`, with `ρ_p = CubeGaussian.replaceOnK p`. -/
noncomputable def enSmoothA (p : ℝ) (d : ℕ) : ℝ :=
  (((CubeGaussian.replaceOnK p) ^ (2 : ℕ)) ^ d)

/-- The sum-of-influences bound `T = 10d/(p(1-p))`. -/
noncomputable def enSmoothT (p : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) / (p * (1 - p)) * (10 : ℝ)

/-- The magnitude term `√A · √τ · T`, with `A = enSmoothA p d` and `T = enSmoothT p d`. -/
noncomputable def magTerm (p τ : ℝ) (d : ℕ) : ℝ :=
  Real.sqrt (enSmoothA p d) * Real.sqrt τ * enSmoothT p d

lemma enSmoothT_nonneg {p : ℝ} {d : ℕ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ enSmoothT p d := by
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hdiv_nonneg : 0 ≤ (d : ℝ) / (p * (1 - p)) :=
    div_nonneg hd_nonneg (le_of_lt hp1p_pos)
  have h10_nonneg : 0 ≤ (10 : ℝ) := by norm_num
  dsimp [enSmoothT]
  exact mul_nonneg hdiv_nonneg h10_nonneg

lemma magTerm_nonneg {p τ : ℝ} {d : ℕ} (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ magTerm p τ d := by
  dsimp [magTerm]
  have hT_nonneg : 0 ≤ enSmoothT p d := enSmoothT_nonneg (p := p) (d := d) hp_pos hp_lt_one
  positivity [hT_nonneg]

/-- The term `(√A)^{2/3} · T`, with `A = enSmoothA p d` and `T = enSmoothT p d`. -/
noncomputable def magTerm_twoThird (p : ℝ) (d : ℕ) : ℝ :=
  (Real.sqrt (enSmoothA p d)) ^ ((2 : ℝ) / 3) * enSmoothT p d

/-- The term `(√A)^{1/3} · √n · √T`, with `A = enSmoothA p d` and `T = enSmoothT p d`. -/
noncomputable def magTerm_oneThird (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  (Real.sqrt (enSmoothA p d)) ^ ((1 : ℝ) / 3) * Real.sqrt (n : ℝ) * Real.sqrt (enSmoothT p d)

/-- The main part of `enSmoothCutoffPow4ParameterBound`: the main part of
`enSmoothCutoffPow4RawBound` with the kernel integrals at smoothing indices `kFromSigma σ` and
`kFromSigmaPow4 σ` replaced by `130^j σ^{-m}` times the integrals at `k = 0`. -/
noncomputable def enSmoothCutoffPow4MainBound (n : ℕ) (p τ σ : ℝ) (d : ℕ) : ℝ :=
  (1 / 6 : ℝ) *
    ((((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) *
            (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          magTerm p τ d +
        (3 * (((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) *
                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
              ((130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) *
                (∫ t : ℝ, |deriv (mollifierKernel 0) t|)))) *
          |(1 / Real.sqrt (n : ℝ))| * magTerm_twoThird p d +
        (3 * (((130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) *
                (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
              ((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) *
                (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)))) *
          (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * magTerm_oneThird n p d +
        ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) *
            (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) *
          (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) *
      pLikeKernelConst p)

/-- The cutoff part `σ³/64` of `enSmoothCutoffPow4ParameterBound`. -/
noncomputable def enSmoothCutoffPow4TailBound (σ : ℝ) : ℝ :=
  (σ ^ (3 : ℕ)) / 64

/-- The explicit upper bound `enSmoothCutoffPow4MainBound + σ³/64` for
`EnSmooth_prod_triBump_mollify` with smoothing indices `kFromSigma σ` and `kFromSigmaPow4 σ`. -/
noncomputable def enSmoothCutoffPow4ParameterBound (n : ℕ) (p τ σ : ℝ) (d : ℕ) : ℝ :=
  enSmoothCutoffPow4MainBound n p τ σ d + enSmoothCutoffPow4TailBound σ

/-- The main part of `enSmoothCutoffPow4RawBound`, with the kernel integrals still at the smoothing
indices `kFromSigma σ` and `kFromSigmaPow4 σ`. -/
noncomputable def enSmoothCutoffPow4RawMainBound (n : ℕ) (p τ σ : ℝ) (d : ℕ) : ℝ :=
  (1 / 6 : ℝ) *
    (((∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel (kFromSigma σ)) t|) *
          magTerm p τ d +
        (3 * ((∫ t : ℝ,
                  |iteratedDeriv 2 (mollifierKernel (kFromSigma σ)) t|) *
                (∫ u : ℝ, |deriv (mollifierKernel (kFromSigmaPow4 σ)) u|))) *
          |(1 / Real.sqrt (n : ℝ))| * magTerm_twoThird p d +
        (3 * ((∫ t : ℝ, |deriv (mollifierKernel (kFromSigma σ)) t|) *
                (∫ u : ℝ,
                  |iteratedDeriv 2 (mollifierKernel (kFromSigmaPow4 σ)) u|))) *
          (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * magTerm_oneThird n p d +
        (∫ u : ℝ, |iteratedDeriv 3 (mollifierKernel (kFromSigmaPow4 σ)) u|) *
          (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)) *
      pLikeKernelConst p)

/-- The cutoff part `2 · (1/σ) · rOut` of `enSmoothCutoffPow4RawBound`, where `rOut` is the outer
radius of the cutoff bump at index `kFromSigmaPow4 σ`; it is at most `σ³/64` since
`(1/σ) · rOut ≤ σ³/128`. -/
noncomputable def enSmoothCutoffPow4RawTailBound (σ : ℝ) : ℝ :=
  2 * ((‖(1 / σ : ℝ)‖₊ : ℝ) * (mollifierBump (kFromSigmaPow4 σ)).rOut)

/-- `EnSmooth_prod_triBump_mollify` at smoothing indices `kFromSigma σ`, `kFromSigmaPow4 σ`
(with `M = 1`), written out with the abbreviations of this file. -/
noncomputable def enSmoothCutoffPow4RawBound (n : ℕ) (p τ σ : ℝ) (d : ℕ) : ℝ :=
  enSmoothCutoffPow4RawMainBound n p τ σ d + enSmoothCutoffPow4RawTailBound σ

lemma enSmoothCutoffPow4MainBound_nonneg
    (n : ℕ) (p τ σ : ℝ) (d : ℕ)
    (hσ_pos : 0 < σ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    0 ≤ enSmoothCutoffPow4MainBound n p τ σ d := by
  have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  have hσ_inv_nonneg : 0 ≤ (σ⁻¹ : ℝ) := by
    have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
    simpa using inv_nonneg.2 hσ_nonneg
  have habs_nonneg : 0 ≤ |(1 / Real.sqrt (n : ℝ))| := abs_nonneg _
  have hT_nonneg : 0 ≤ enSmoothT p d := enSmoothT_nonneg (p := p) (d := d) hp_pos hp_lt_one
  have hmag_nonneg : 0 ≤ magTerm p τ d :=
    magTerm_nonneg (p := p) (τ := τ) (d := d) hp_pos hp_lt_one
  have hmag_twoThird_nonneg : 0 ≤ magTerm_twoThird p d := by
    dsimp [magTerm_twoThird]
    have hsqrtA_nonneg : 0 ≤ Real.sqrt (enSmoothA p d) := Real.sqrt_nonneg _
    have hpow_nonneg :
        0 ≤ (Real.sqrt (enSmoothA p d)) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hsqrtA_nonneg _
    exact mul_nonneg hpow_nonneg hT_nonneg
  have hmag_oneThird_nonneg : 0 ≤ magTerm_oneThird n p d := by
    dsimp [magTerm_oneThird]
    positivity
  have hI1_nonneg : 0 ≤ (∫ t : ℝ, |deriv (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hI2_nonneg : 0 ≤ (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hI3_nonneg : 0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) :=
    MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
  have hp_fac_nonneg : 0 ≤ pLikeKernelConst p := by
    have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity
    simpa [pLikeKernelConst] using add_nonneg this (show (0 : ℝ) ≤ 3 by norm_num)
  dsimp [enSmoothCutoffPow4MainBound]
  positivity [hσ_inv_nonneg, habs_nonneg, hn_nonneg, hmag_nonneg, hmag_twoThird_nonneg,
    hmag_oneThird_nonneg, hI1_nonneg, hI2_nonneg, hI3_nonneg, hp_fac_nonneg]

lemma enSmoothCutoffPow4TailBound_nonneg {σ : ℝ} (hσ_pos : 0 < σ) :
    0 ≤ enSmoothCutoffPow4TailBound σ := by
  dsimp [enSmoothCutoffPow4TailBound]
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
  positivity

/-! ### Expansion of `EnSmooth` at the smoothing indices `kFromSigma σ`, `kFromSigmaPow4 σ` -/

/-- `EnSmooth_prod_triBump_mollify` at smoothing indices `kFromSigma σ`, `kFromSigmaPow4 σ` and
`M = 1` is at most `enSmoothCutoffPow4RawBound` (in fact equal to it after unfolding). -/
lemma EnSmooth_prod_triBump_mollify_le_of_kFromSigma_kFromSigmaPow4
    {n : ℕ}
    {p τ σ : ℝ} {d : ℕ} :
    EnSmooth_prod_triBump_mollify n p d τ σ 1 (kFromSigma σ) (kFromSigmaPow4 σ) ≤
      enSmoothCutoffPow4RawBound n p τ σ d := by
  -- This is definitional expansion of `EnSmooth` (with `M = 1`), after rewriting the repeated
  -- magnitude term to `magTerm`.
  simp (config := { zeta := true })
    [EnSmooth_prod_triBump_mollify, enSmoothCutoffPow4RawBound, enSmoothCutoffPow4RawMainBound,
      enSmoothCutoffPow4RawTailBound, magTerm, magTerm_twoThird, magTerm_oneThird, enSmoothA,
      enSmoothT]
  ring_nf
  exact le_rfl

/-! ### Specialize the kernel integrals to the `kFromSigma` / `kFromSigmaPow4` bounds -/

/-- For `0 < p < 1` and `0 < σ ≤ 1`, `EnSmooth_prod_triBump_mollify` at smoothing indices
`kFromSigma σ`, `kFromSigmaPow4 σ` is at most `enSmoothCutoffPow4ParameterBound n p τ σ d`. -/
lemma EnSmooth_prod_triBump_mollify_le_of_parameterBounds
    {n : ℕ} (hn_pos : 0 < n)
    {p τ σ : ℝ} {d : ℕ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    EnSmooth_prod_triBump_mollify n p d τ σ 1 (kFromSigma σ) (kFromSigmaPow4 σ) ≤
      enSmoothCutoffPow4ParameterBound n p τ σ d := by
  have hraw :=
    EnSmooth_prod_triBump_mollify_le_of_kFromSigma_kFromSigmaPow4 (n := n)
      (p := p) (τ := τ) (d := d) (σ := σ)
  -- Bound the cutoff-mollification term `δχ` using the `σ^3` bound.
  have hδχ2 : enSmoothCutoffPow4RawTailBound σ ≤ enSmoothCutoffPow4TailBound σ := by
    have hδχ :=
      (deltaChi_kFromSigmaPow4_le_sigma_pow_three_div_128 (σ := σ) hσ_pos)
    dsimp [enSmoothCutoffPow4RawTailBound, enSmoothCutoffPow4TailBound]
    change
      2 * (((‖(1 / σ : ℝ)‖₊ : ℝ) *
          (mollifierBump (kFromSigmaPow4 σ)).rOut)) ≤ σ ^ (3 : ℕ) / 64
    nlinarith [hδχ]
  -- Kernel integral bounds for `kPsi` and `kChi`.
  have hI3ψ :
      (∫ t : ℝ,
            |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) ≤
        (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) *
          (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) := by
    simpa using
      (integral_abs_iteratedDeriv_three_mollifierKernel_kFromSigma_le (σ := σ) hσ_pos hσ_le_one)
  have hI2ψ :
      (∫ t : ℝ,
            |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) ≤
        (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) *
          (∫ t : ℝ, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) := by
    simpa using
      (integral_abs_iteratedDeriv_two_mollifierKernel_kFromSigma_le (σ := σ) hσ_pos hσ_le_one)
  have hI1ψ :
      (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) ≤
        (130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) *
          (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|) := by
    simpa using
      (integral_abs_deriv_mollifierKernel_kFromSigma_le (σ := σ) hσ_pos hσ_le_one)
  have hAχ1 :
      (∫ u : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|) ≤
        (130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) *
          (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|) := by
    simpa using
      (integral_abs_deriv_mollifierKernel_kFromSigmaPow4_le (σ := σ) hσ_pos hσ_le_one)
  have hAχ2 :
      (∫ u : ℝ,
            |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|) ≤
        (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) *
          (∫ t : ℝ, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) := by
    simpa using
      (integral_abs_iteratedDeriv_two_mollifierKernel_kFromSigmaPow4_le (σ := σ) hσ_pos hσ_le_one)
  have hMχ :
      (∫ u : ℝ,
            |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|) ≤
        (130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) *
          (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) := by
    simpa using
      (integral_abs_iteratedDeriv_three_mollifierKernel_kFromSigmaPow4_le (σ := σ) hσ_pos hσ_le_one)
  -- Compare the main `1/6 * (...)` contribution by monotonicity, and then add the `δχ` bound.
  refine le_trans hraw ?_
  have hmain :
      enSmoothCutoffPow4RawMainBound n p τ σ d ≤
        enSmoothCutoffPow4MainBound n p τ σ d := by
    -- Abbreviate common nonnegative factors.
    have hfac_nonneg : 0 ≤ pLikeKernelConst p := by
      have hinv_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by
        positivity
      simpa [pLikeKernelConst] using add_nonneg hinv_nonneg (show (0 : ℝ) ≤ 3 by norm_num)
    have h1_6_nonneg : 0 ≤ (1 / 6 : ℝ) := by norm_num
    have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have hT_nonneg : 0 ≤ enSmoothT p d := enSmoothT_nonneg (p := p) (d := d) hp_pos hp_lt_one
    have hmag_nonneg : 0 ≤ magTerm p τ d := magTerm_nonneg (p := p) (τ := τ) (d := d) hp_pos hp_lt_one
    have hmag_twoThird_nonneg : 0 ≤ magTerm_twoThird p d := by
      dsimp [magTerm_twoThird]
      have hsqrtA_nonneg : 0 ≤ Real.sqrt (enSmoothA p d) := Real.sqrt_nonneg _
      have hpow_nonneg :
          0 ≤ (Real.sqrt (enSmoothA p d)) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hsqrtA_nonneg _
      exact mul_nonneg hpow_nonneg hT_nonneg
    have hmag_oneThird_nonneg : 0 ≤ magTerm_oneThird n p d := by
      dsimp [magTerm_oneThird]
      positivity
    have habs_nonneg : 0 ≤ |(1 / Real.sqrt (n : ℝ))| := abs_nonneg _
    have habs2_nonneg : 0 ≤ (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) := pow_nonneg habs_nonneg _
    have habs3_nonneg : 0 ≤ (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) := pow_nonneg habs_nonneg _
    have hAχ1_nonneg :
        0 ≤ (∫ u : ℝ,
              |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|) :=
      MeasureTheory.integral_nonneg (fun _u => abs_nonneg _)
    have hAχ2_nonneg :
        0 ≤
          (∫ u : ℝ,
                |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|) :=
      MeasureTheory.integral_nonneg (fun _u => abs_nonneg _)
    have hMχ_nonneg :
        0 ≤
          (∫ u : ℝ,
                |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|) :=
      MeasureTheory.integral_nonneg (fun _u => abs_nonneg _)
    have hJ1_nonneg :
        0 ≤ (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|) :=
      MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
    have hJ2_nonneg :
        0 ≤ (∫ t : ℝ, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) :=
      MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
    have hJ3_nonneg :
        0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) :=
      MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)

    -- Termwise bounds for the inner sum.
    have hT1 :
        (((((∫ t : ℝ,
                  |iteratedDeriv 3
                      (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) * (1 : ℝ)) *
                (1 : ℝ)) *
              (magTerm p τ d))) ≤
          ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) *
                (∫ t : ℝ,
                  |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
              (magTerm p τ d) := by
      have h :=
        mul_le_mul_of_nonneg_right hI3ψ hmag_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using h

    have hProd2 :
        (∫ t : ℝ,
              |iteratedDeriv 2
                  (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) *
            (∫ u : ℝ,
              |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|)
          ≤
          ((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) *
                (∫ t : ℝ,
                  |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
            ((130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) *
                (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) := by
      have hstep1 :=
        mul_le_mul_of_nonneg_right hI2ψ hAχ1_nonneg
      have hI2b_nonneg :
          0 ≤
            (130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) *
              (∫ t : ℝ, |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) := by
        exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hJ2_nonneg
      have hstep2 :=
        mul_le_mul_of_nonneg_left hAχ1 hI2b_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using le_trans hstep1 hstep2

    have hT2 :
        (3 *
              ((∫ t : ℝ,
                    |iteratedDeriv 2
                        (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) * (1 : ℝ)) *
                (∫ u : ℝ,
                  |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|)) *
            |(1 / Real.sqrt (n : ℝ))| * (magTerm_twoThird p d)
          ≤
          (3 *
                (((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) *
                      (∫ t : ℝ,
                        |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
                    ((130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) *
                      (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|)))) *
            |(1 / Real.sqrt (n : ℝ))| * (magTerm_twoThird p d) := by
      have hcoef :
          (3 : ℝ) *
              ((∫ t : ℝ,
                    |iteratedDeriv 2
                        (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) *
                  (∫ u : ℝ,
                    |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|))
            ≤
          (3 : ℝ) *
              (((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) *
                    (∫ t : ℝ,
                      |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
                ((130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) *
                    (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|))) := by
        exact mul_le_mul_of_nonneg_left hProd2 (by norm_num : (0 : ℝ) ≤ (3 : ℝ))
      have h1 := mul_le_mul_of_nonneg_right hcoef habs_nonneg
      have h2 := mul_le_mul_of_nonneg_right h1 hmag_twoThird_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using h2

    have hProd3 :
        (∫ t : ℝ,
              |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) *
            (∫ u : ℝ,
              |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|)
          ≤
          ((130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) *
                (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
            ((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) *
                (∫ t : ℝ,
                  |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) := by
      have hstep1 :=
        mul_le_mul_of_nonneg_right hI1ψ hAχ2_nonneg
      have hI1b_nonneg :
          0 ≤
            (130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) *
              (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|) := by
        exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hJ1_nonneg
      have hstep2 :=
        mul_le_mul_of_nonneg_left hAχ2 hI1b_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using le_trans hstep1 hstep2

    have hT3 :
        (3 *
              ((∫ t : ℝ,
                    |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) * (1 : ℝ)) *
                (∫ u : ℝ,
                  |iteratedDeriv 2
                      (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|)) *
            (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (magTerm_oneThird n p d)
          ≤
          (3 *
                (((130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) *
                      (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
                    ((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) *
                      (∫ t : ℝ,
                        |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)))) *
            (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (magTerm_oneThird n p d) := by
      have hcoef :
          (3 : ℝ) *
              ((∫ t : ℝ,
                    |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) *
                  (∫ u : ℝ,
                    |iteratedDeriv 2
                        (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|))
            ≤
          (3 : ℝ) *
              (((130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) *
                    (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
                ((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) *
                    (∫ t : ℝ,
                      |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|))) := by
        exact mul_le_mul_of_nonneg_left hProd3 (by norm_num : (0 : ℝ) ≤ (3 : ℝ))
      have h1 := mul_le_mul_of_nonneg_right hcoef habs2_nonneg
      have h2 := mul_le_mul_of_nonneg_right h1 hmag_oneThird_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using h2

    have hT4 :
        ((1 : ℝ) *
              (∫ u : ℝ,
                |iteratedDeriv 3
                    (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|)) *
            (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)
          ≤
          ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) *
                (∫ t : ℝ,
                  |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
            (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ) := by
      have h :=
        mul_le_mul_of_nonneg_right hMχ (mul_nonneg habs3_nonneg hn_nonneg)
      simpa [mul_assoc, mul_left_comm, mul_comm] using h

    -- Sum the termwise bounds and then multiply by the common factors.
    let t1 : ℝ :=
      (((((∫ t : ℝ,
                  |iteratedDeriv 3
                      (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) * (1 : ℝ)) *
                (1 : ℝ)) *
            magTerm p τ d))
    let t2 : ℝ :=
      (3 *
            ((∫ t : ℝ,
                  |iteratedDeriv 2
                      (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) * (1 : ℝ)) *
              (∫ u : ℝ,
                |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|)) *
          |(1 / Real.sqrt (n : ℝ))| * (magTerm_twoThird p d)
    let t3 : ℝ :=
      (3 *
            ((∫ t : ℝ,
                  |deriv (LipschitzSmoothApprox1D.mollifierKernel (kFromSigma σ)) t|) * (1 : ℝ)) *
              (∫ u : ℝ,
                |iteratedDeriv 2
                    (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|)) *
          (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (magTerm_oneThird n p d)
    let t4 : ℝ :=
      ((1 : ℝ) *
            (∫ u : ℝ,
              |iteratedDeriv 3
                  (LipschitzSmoothApprox1D.mollifierKernel (kFromSigmaPow4 σ)) u|)) *
          (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)
    let t1' : ℝ :=
      ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (6 : ℕ)) *
            (∫ t : ℝ,
              |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
        magTerm p τ d
    let t2' : ℝ :=
      (3 *
            (((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (4 : ℕ)) *
                    (∫ t : ℝ,
                      |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
                ((130 : ℝ) * (σ⁻¹ ^ (4 : ℕ)) *
                  (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|)))) *
          |(1 / Real.sqrt (n : ℝ))| * (magTerm_twoThird p d)
    let t3' : ℝ :=
      (3 *
            (((130 : ℝ) * (σ⁻¹ ^ (2 : ℕ)) *
                    (∫ t : ℝ, |deriv (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
                ((130 : ℝ) ^ (2 : ℕ) * (σ⁻¹ ^ (8 : ℕ)) *
                  (∫ t : ℝ,
                    |iteratedDeriv 2 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)))) *
          (|(1 / Real.sqrt (n : ℝ))| ^ (2 : ℕ)) * (magTerm_oneThird n p d)
    let t4' : ℝ :=
      ((130 : ℝ) ^ (3 : ℕ) * (σ⁻¹ ^ (12 : ℕ)) *
            (∫ t : ℝ,
              |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|)) *
        (|(1 / Real.sqrt (n : ℝ))| ^ (3 : ℕ)) * (n : ℝ)

    have hT1' : t1 ≤ t1' := by
      simpa [t1, t1', mul_assoc] using hT1
    have hT2' : t2 ≤ t2' := by
      simpa [t2, t2', mul_assoc] using hT2
    have hT3' : t3 ≤ t3' := by
      simpa [t3, t3', mul_assoc] using hT3
    have hT4' : t4 ≤ t4' := by
      simpa [t4, t4', mul_assoc] using hT4

    have hsum : t1 + t2 + t3 + t4 ≤ t1' + t2' + t3' + t4' := by
      have h12 := add_le_add hT1' hT2'
      have h123 := add_le_add h12 hT3'
      have h1234 := add_le_add h123 hT4'
      simpa [add_assoc] using h1234

    have hmul_fac :
        (t1 + t2 + t3 + t4) * pLikeKernelConst p ≤
          (t1' + t2' + t3' + t4') * pLikeKernelConst p := by
      exact mul_le_mul_of_nonneg_right hsum hfac_nonneg

    have hmul_1_6 :
        (1 / 6 : ℝ) *
              ((t1 + t2 + t3 + t4) * pLikeKernelConst p) ≤
          (1 / 6 : ℝ) *
              ((t1' + t2' + t3' + t4') * pLikeKernelConst p) := by
      exact mul_le_mul_of_nonneg_left hmul_fac h1_6_nonneg

    -- Unfold the abbreviations back to the exact expression in the statement.
    simpa only [t1, t2, t3, t4, t1', t2', t3', t4',
      enSmoothCutoffPow4RawMainBound, enSmoothCutoffPow4MainBound, add_assoc, mul_assoc,
      one_mul, mul_one] using
      hmul_1_6
  simpa [enSmoothCutoffPow4RawBound, enSmoothCutoffPow4ParameterBound] using
    add_le_add hmain hδχ2

end

end

end

end Invariance.FKMW
