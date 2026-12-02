import Invariance.FKMW.Sigma.RhsSqrt.BoundCutoffPow4
import Invariance.FKMW.Sigma.RhsSqrt.ReduceCore
import Invariance.FKMW.SmoothError.Budget
import Invariance.FKMW.SmoothError.EnReduceCutoffPow4
open Finset

/-!
# Reducing the `En` term, smoothing index `⌈128/σ⁴⌉`

In the invariance bound with the paper's `σ`, the term `En/(σ/32)` is replaced by
`enReducedCutoffPow4 C b`, which is `Cσ/2 + 32a/σ` if `b = 0` and `Cσ/2 + 192 C √a / σ` otherwise.
Here `a = enSmoothCutoffPow4` is the smooth invariance error at the paper's parameters, the `Cσ/2`
term bounds the mollifier width contribution, and `b = (smoothErrorBudget n r p C f).value` is the
second-moment term of the centered function.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- Invariance bound with the paper's `σ`, smoothing index `⌈128/σ⁴⌉`, and the `En` term reduced.
Assume `p = r/n ≤ 1/2`, `n ≥ d²/(p(1-p))`, `f` of degree `d > 0` with variance at most `1` and
all slice influences at most `τslice`, `ψ` `C`-Lipschitz, and the regime `I ≥ 1`, `τslice ≤ I^{-d}`,
`I^d ≤ n`, `2 ρ_p^{1/5} ≤ I^{1/60}`, `cutoffMassConst p · d^{7/5} ≤ n^{23/60}`.
Then `|𝔼_𝒢 ψ(harmonicExtension f) - 𝔼_slice ψ(f)| ≤ √(80e) C · paperRate p τslice n d
  + enReducedCutoffPow4 C b + boundedConstantDenomTerm C`, with
`b = (smoothErrorBudget n r p C f).value`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4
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
        sigmaData.enReducedCutoffPow4 C budget.value +
        sigmaData.boundedConstantDenomTerm C := by
  intro sigmaData budget
  classical
  let σ : ℝ := sigmaData.sigma
  let kPsi : ℕ := kFromSigma σ
  let a : ℝ := sigmaData.enSmoothCutoffPow4
  rcases
      abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_cutoffPow4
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
    with ⟨En, hEn, hbound⟩

  have hτ_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  have hσ_pos : 0 < σ := by
    simpa [sigmaData, σ, SigmaPaperData.sigma] using
      (Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τslice) (n := n) (d := d) hn_pos hd_pos hτ_nonneg)

  have hEn_over :
      En / (σ / 32) ≤ sigmaData.enReducedCutoffPow4 C budget.value := by
    -- Rewrite `En` to the canonical `EnBound_*` expression and apply the reduction lemma.
    have hEn' :
        En = EnBound_prod_triBump_chooseM_cutoffPow4 n r p budget.centered d τslice σ
          ⟨C, le_of_lt hC_pos⟩ := by
      simpa [sigmaData, budget, σ, smoothErrorBudget, SmoothErrorBudget.centered_def,
        SigmaPaperData.sigma] using hEn
    have :=
      EnBound_over_sigma_div_thirtytwo_le_sigma_half_mul_C_add_sqrt_EnSmooth_cutoffPow4
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (hVar := hVar)
        (τslice := τslice) (σ := σ) (hσ_pos := hσ_pos)
        (C := C) (hC_pos := hC_pos)
    simpa [hEn', sigmaData, budget, σ, kPsi, a, smoothErrorBudget, sigmaPaperData,
      SmoothErrorBudget.centered_def, SmoothErrorBudget.value,
      SmoothErrorBudget.gaussianSecondMoment, SmoothErrorBudget.cubeSecondMoment,
      SigmaPaperData.enReducedCutoffPow4,
      SigmaPaperData.enSmoothCutoffPow4, SigmaPaperData.tauCube, SigmaPaperData.sigma,
      enSmoothCutoffPow4At, enReducedCutoffPow4At, div_eq_mul_inv, mul_assoc, mul_left_comm,
      mul_comm] using this

  -- Replace `En/(σ/32)` inside `hbound` by the above upper bound.
  have hbound' :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          sigmaData.enReducedCutoffPow4 C budget.value +
          sigmaData.boundedConstantDenomTerm C := by
    have hbound1 :
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
            ((En / (σ / 32)) + sigmaData.boundedConstantDenomTerm C) := by
      simpa [sigmaData, σ, sigmaPaperData, SigmaPaperData.denom32, SigmaPaperData.sigma,
        SigmaPaperData.boundedConstantDenomTerm, SigmaPaperData.denomBoundFactor,
        SigmaPaperData.denomBoundScale, SigmaPaperData.kernelA, add_assoc] using hbound
    simpa [add_assoc] using
      sigmaPaper_replace_En_over
        _ _ _ hbound1
        (sigmaData.boundedConstantDenomTerm C) (En / (σ / 32))
        (sigmaData.enReducedCutoffPow4 C budget.value)
        rfl hEn_over

  simpa [add_assoc, add_left_comm, add_comm] using hbound'

end

end

end

end Invariance.FKMW
