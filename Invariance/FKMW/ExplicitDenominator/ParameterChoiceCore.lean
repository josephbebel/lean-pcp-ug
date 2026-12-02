import Invariance.FKMW.ExplicitDenominator.ChooseKDen.Core
import Invariance.FKMW.Lipschitz.GaussianMeanBound

/-!
# Explicit-`Ed` invariance bound: bounding the Gaussian mean term

The algebraic step behind `Invariance.FKMW.ExplicitDenominator.ParameterChoice`: for a
`C`-Lipschitz `ψ`, the term `|gaussianMeanP n p (centeredAtZero ψ (harmonicExtension f))|` in the
explicit-`Ed` bound is replaced by `C * sqrt(E[(harmonicExtension f)^2])`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice

/-- For a `C`-Lipschitz `ψ`, a bound of the form
`mixture + (EnBoundCentered + |gaussianMeanP (centeredAtZero ψ ∘ f̃)| · D) / (σ/32)` implies the
same bound with `|gaussianMeanP (centeredAtZero ψ ∘ f̃)|` replaced by
`C √(gaussianMeanP (f̃²))`, by
`abs_gaussianMeanP_centeredAtZero_le_lipschitz_mul_sqrt_gaussianMeanP_sq`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_cutoff_bounds_lipschitz_sliceInfluence_noPsi0_kFromSigma_explicitEd_chooseM_kDenOf_gaussianMeanBound_core
    {n r : ℕ}
    (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (σ : ℝ) (hσ_pos : 0 < σ)
    (EnBoundCentered : ℝ)
    (hbase :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        σ * StandardizedWeight.s n p *
            (C *
              Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
                ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
          (EnBoundCentered +
              |gaussianMeanP n p (fun x =>
                  centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))| *
                ((27 : ℝ) *
                    (((∫ t : ℝ,
                          |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                      ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
                      (xDenOf n σ) ^ (3 : ℕ) +
                  2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)))) /
            (σ / 32)) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      σ * StandardizedWeight.s n p *
          (C *
            Real.sqrt ((4 / n) * ((plikeScalarFactor n p d * d / (p * (1 - p))) *
              ((1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2)))) +
        (EnBoundCentered +
            (C *
                Real.sqrt (gaussianMeanP n p (fun x =>
                  (harmonicExtension (n := n) (r := r) f x) ^ (2 : ℕ)))) *
              ((27 : ℝ) *
                  (((∫ t : ℝ,
                        |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                    ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
                    (xDenOf n σ) ^ (3 : ℕ) +
                2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)))) /
          (σ / 32) := by
  let Cnn : NNReal := ⟨C, le_of_lt hC_pos⟩
  have hmean :
      |gaussianMeanP n p (fun x =>
          centeredAtZero ψ (harmonicExtension (n := n) (r := r) f x))|
        ≤ (C : ℝ) *
          Real.sqrt (gaussianMeanP n p (fun x =>
            (harmonicExtension (n := n) (r := r) f x) ^ (2 : ℕ))) := by
    exact
      (abs_gaussianMeanP_centeredAtZero_le_lipschitz_mul_sqrt_gaussianMeanP_sq
        (n := n) (r := r) (f := f) (p := p) (C := Cnn) (ψ := ψ) hψ_lip)
  refine le_trans hbase ?_
  gcongr
  have hx_pos : 0 < xDenOf n σ := xDenOf_pos (n := n) (σ := σ) hn_pos hσ_pos
  have hx3_nonneg : 0 ≤ (xDenOf n σ) ^ (3 : ℕ) := pow_nonneg hx_pos.le _
  have hppos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.2 hp_lt_one)
  have hsqrt_pp_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.2 hppos
  have hsum_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) + 3 : ℝ) := by
    have hsqrt_inv_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) :=
      (one_div_pos.mpr hsqrt_pp_pos).le
    nlinarith
  have hint_nonneg :
      0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) := by
    exact MeasureTheory.integral_nonneg (by intro _t; exact abs_nonneg _)
  have hdiv6_nonneg :
      0 ≤ ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6 : ℝ) := by
    exact div_nonneg hint_nonneg (by norm_num)
  have hcoef_nonneg :
      0 ≤
        (((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
              ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) : ℝ) := by
    have hnum_nonneg :
        0 ≤
          ((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6 : ℝ) *
            (1 / Real.sqrt (p * (1 - p)) + 3) := by
      exact mul_nonneg hdiv6_nonneg hsum_nonneg
    exact div_nonneg hnum_nonneg (Real.sqrt_nonneg _)
  have hterm1_nonneg :
      0 ≤
        (27 : ℝ) *
            (((((∫ t : ℝ,
                      |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                  ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
                (xDenOf n σ) ^ (3 : ℕ)) : ℝ) := by
    have h27 : 0 ≤ (27 : ℝ) := by norm_num
    have hprod_nonneg :
        0 ≤
          (((∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ) : ℝ) *
              (xDenOf n σ) ^ (3 : ℕ) := by
      exact mul_nonneg hcoef_nonneg hx3_nonneg
    exact mul_nonneg h27 hprod_nonneg
  have hterm2_nonneg :
      0 ≤ (2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)) : ℝ) := by
    have hσ_inv_nonneg : 0 ≤ (1 / σ : ℝ) := (one_div_pos.mpr hσ_pos).le
    have hx_inv_nonneg : 0 ≤ ((1 : ℝ) / xDenOf n σ : ℝ) := (one_div_pos.mpr hx_pos).le
    have hprod_nonneg :
        0 ≤ (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ) := mul_nonneg hσ_inv_nonneg hx_inv_nonneg
    exact mul_nonneg (by norm_num) hprod_nonneg
  have hcoef_nonneg' :
      0 ≤
        (27 : ℝ) *
              (((((∫ t : ℝ,
                        |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6) *
                    ((1 / Real.sqrt (p * (1 - p))) + 3) / Real.sqrt (n : ℝ)) *
                  (xDenOf n σ) ^ (3 : ℕ)) : ℝ) +
            2 * ((1 / σ) * ((1 : ℝ) / xDenOf n σ)) := by
    exact add_nonneg hterm1_nonneg hterm2_nonneg
  simpa [mul_assoc] using hcoef_nonneg'

end

end

end

end Invariance.FKMW
