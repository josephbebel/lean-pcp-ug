import Invariance.FKMW.SmoothError.BoundCutoffPow4
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds
import Mathlib.Tactic
open Finset

/-!
# Splitting `√a/σ` into a main part and a cutoff part

At the cutoff width `σ`, the slice-versus-Gaussian bound contains the term `192 · C · √a/σ`, where
`a = EnSmooth_prod_triBump_mollify … σ 1 (kFromSigma σ) (kFromSigmaPow4 σ)` is the smooth
invariance error. `Invariance.FKMW.SmoothError.BoundCutoffPow4` bounds `a` by
`enSmoothCutoffPow4MainBound + σ³/64`. This file deduces, for `0 < σ ≤ 1`,
`√a/σ ≤ (√(enSmoothCutoffPow4MainBound …) + √(σ³/64)) / σ`; the second summand comes from the
radius of the cutoff mollifier.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open ForMathlib

open LipschitzSmoothApprox1D CubeGaussian

/-- For `n > 0`, `0 < p < 1` and `0 < σ ≤ 1`, the smooth invariance error
`a = EnSmooth_prod_triBump_mollify n p d τ σ 1 (kFromSigma σ) (kFromSigmaPow4 σ)` satisfies
`√a/σ ≤ (√(enSmoothCutoffPow4MainBound n p τ σ d) + √(σ³/64)) / σ`. -/
lemma sqrt_EnSmooth_over_sigma_le_of_parameterBounds_cutoffPow4
    {n : ℕ} (hn_pos : 0 < n)
    {p τ σ : ℝ} {d : ℕ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hσ_pos : 0 < σ) (hσ_le_one : σ ≤ 1) :
    let a : ℝ := EnSmooth_prod_triBump_mollify n p d τ σ 1 (kFromSigma σ) (kFromSigmaPow4 σ)
    Real.sqrt a / σ ≤
      (Real.sqrt (enSmoothCutoffPow4MainBound n p τ σ d) +
          Real.sqrt (enSmoothCutoffPow4TailBound σ)) / σ := by
  intro a
  let main : ℝ := enSmoothCutoffPow4MainBound n p τ σ d
  let tail : ℝ := enSmoothCutoffPow4TailBound σ
  have ha_le : a ≤ main + tail := by
    have h :=
      EnSmooth_prod_triBump_mollify_le_of_parameterBounds (n := n) (hn_pos := hn_pos)
        (p := p) (τ := τ) (σ := σ) (d := d) hp_pos hp_lt_one hσ_pos hσ_le_one
    simpa [a, main, tail, enSmoothCutoffPow4ParameterBound] using h
  have hmain_nonneg : 0 ≤ main := by
    simpa [main] using
      (enSmoothCutoffPow4MainBound_nonneg n p τ σ d hσ_pos hp_pos hp_lt_one)
  have htail_nonneg : 0 ≤ tail := by
    simpa [tail] using enSmoothCutoffPow4TailBound_nonneg hσ_pos
  have hsqrt_le : Real.sqrt a ≤ Real.sqrt (main + tail) := Real.sqrt_le_sqrt ha_le
  have hsqrt_div_le : Real.sqrt a / σ ≤ Real.sqrt (main + tail) / σ := by
    have hσ_pos' : 0 < (σ : ℝ) := hσ_pos
    have hσ_nonneg : 0 ≤ (σ : ℝ) := le_of_lt hσ_pos'
    exact div_le_div_of_nonneg_right hsqrt_le hσ_nonneg
  have hsqrt_add : Real.sqrt (main + tail) ≤ Real.sqrt main + Real.sqrt tail := by
    simpa [add_comm, add_left_comm, add_assoc] using sqrt_add_le hmain_nonneg htail_nonneg
  have hsqrt_a_div_le : Real.sqrt a / σ ≤ (Real.sqrt main + Real.sqrt tail) / σ :=
    le_trans hsqrt_div_le (by
      have hσ_nonneg : 0 ≤ (σ : ℝ) := le_of_lt hσ_pos
      exact div_le_div_of_nonneg_right hsqrt_add hσ_nonneg)
  simpa [a, main, tail] using hsqrt_a_div_le

end

end

end

end Invariance.FKMW
