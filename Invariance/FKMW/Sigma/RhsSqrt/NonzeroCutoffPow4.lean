import Invariance.FKMW.Sigma.RhsSqrt.ReduceCutoffPow4
import Invariance.FKMW.Sigma.NoB0Helpers
import Invariance.FKMW.SmoothError.Budget
import Mathlib.Tactic
open Finset

/-!
# Removing the `b = 0` case of the reduced `En` term, smoothing index `⌈128/σ⁴⌉`

`Invariance.FKMW.Sigma.RhsSqrt.ReduceCutoffPow4` bounds the `En/(σ/32)` contribution by

* `Cσ/2 + 32a/σ` if `b = 0`,
* `Cσ/2 + 192 C √a / σ` otherwise,

where `b = C² (E2g + E2c)` is the second-moment term of the centered function. When `b = 0` the
left-hand side is zero (the function is constant), so the term `32a/σ` can be replaced by `0`. The
resulting right-hand side is linear in `C`, as the paper's bound for `C`-Lipschitz test functions
is.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- Invariance bound with the paper's `σ` and smoothing index `⌈128/σ⁴⌉`, with the `b = 0` case of
the smooth error removed.
Assume `p = r/n ≤ 1/2`, `n ≥ d²/(p(1-p))`, `f` of degree `d > 0` with variance at most `1` and
all slice influences at most `τslice`, `ψ` `C`-Lipschitz, and the regime `I ≥ 1`, `τslice ≤ I^{-d}`,
`I^d ≤ n`, `2 ρ_p^{1/5} ≤ I^{1/60}`, `cutoffMassConst p · d^{7/5} ≤ n^{23/60}`.
Then `|𝔼_𝒢 ψ(harmonicExtension f) - 𝔼_slice ψ(f)| ≤ √(80e) C · paperRate p τslice n d + Cσ/2
  + enSmoothCutoffPow4NoB0 C b + boundedConstantDenomTerm C`, where `enSmoothCutoffPow4NoB0 C b`
is `0` if `b = 0` and `192 C √a / σ` otherwise, with `a = enSmoothCutoffPow4` and
`b = (smoothErrorBudget n r p C f).value`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0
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
    (hd_pos : 0 < d)
    (I : ℝ) (hI_ge_one : (1 : ℝ) ≤ I)
    (hτ_le : τslice ≤ I ^ (-(d : ℝ)))
    (hn_ge : (I ^ (d : ℝ)) ≤ (n : ℝ))
    (hI_big : (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60))
    (hnd :
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60)) :
    let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
    let budget : SmoothErrorBudget n r := smoothErrorBudget n r p C f
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
        (C * sigmaData.sigma) / 2 +
          sigmaData.enSmoothCutoffPow4NoB0 C budget.value +
        sigmaData.boundedConstantDenomTerm C := by
  intro sigmaData budget
  classical
  let σ : ℝ := sigmaData.sigma
  let a : ℝ := sigmaData.enSmoothCutoffPow4
  let b : ℝ := budget.value
  have hbase :=
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hd := hd) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos) (hψ_lip := hψ_lip)
      (hVar := hVar)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (I := I) (hI_ge_one := hI_ge_one)
      (hτ_le := hτ_le) (hn_ge := hn_ge) (hI_big := hI_big)
      (hnd := hnd)

  -- When `b = 0` the left-hand side is `0`.
  by_cases hb0 : b = 0
  ·
    have hLHS0 :
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| = 0 := by
      simpa [budget, b] using
        abs_gaussianMeanP_sub_sliceAvg_eq_zero_of_smoothErrorBudget_value_eq_zero
          (n := n) (r := r) (hrn := hrn) (f := f) (p := p) (ψ := ψ)
          (C := C) (hC_pos := hC_pos) hp_pos hp_lt_one hb0
    have hRHS_nonneg :
        0 ≤
          (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
              (C * σ) / 2 + sigmaData.enSmoothCutoffPow4NoB0 C b +
              sigmaData.boundedConstantDenomTerm C := by
      have hσ_pos : 0 < σ := by
        have hτ_nonneg : 0 ≤ τslice :=
          tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
        simpa [sigmaData, σ, SigmaPaperData.sigma] using
          (Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τslice) (n := n) (d := d)
            hn_pos hd_pos hτ_nonneg)
      simpa [sigmaData, σ, b, a, SigmaPaperData.enSmoothCutoffPow4NoB0,
        enSmoothCutoffPow4NoB0At,
        SigmaPaperData.boundedConstantDenomTerm, SigmaPaperData.denomBoundFactor,
        SigmaPaperData.denomBoundScale, SigmaPaperData.kernelA] using
        (paperSigma_cutoffPow4_rhs_nonneg_of_b0
          (n := n) (r := r) (d := d) (hn_pos := hn_pos) (hrn := hrn) (f := f)
          (sigmaData := sigmaData) (p := p) (τslice := τslice) (C := C) (b := b)
          (smoothTerm := 192 * C * Real.sqrt a / σ)
          (hC_pos := hC_pos) (h_low_influence := h_low_influence)
          hσ_pos hb0)
    simpa [sigmaData, budget, σ, b, a, SigmaPaperData.boundedConstantDenomTerm,
      SigmaPaperData.denomBoundFactor, SigmaPaperData.denomBoundScale, SigmaPaperData.kernelA,
      SigmaPaperData.enSmoothCutoffPow4NoB0, enSmoothCutoffPow4NoB0At, hLHS0, hb0] using
      hRHS_nonneg

  ·
    have hbase' :
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
              sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
            sigmaData.enReducedCutoffPow4 C b +
            sigmaData.boundedConstantDenomTerm C := by
      simpa [sigmaData, budget, b] using hbase
    simpa [sigmaData, budget, σ, a, b, SigmaPaperData.enReducedCutoffPow4,
      enReducedCutoffPow4At, SigmaPaperData.enSmoothCutoffPow4NoB0,
      enSmoothCutoffPow4NoB0At, hb0, add_assoc, add_left_comm, add_comm]
      using hbase'

end

end

end

end Invariance.FKMW
