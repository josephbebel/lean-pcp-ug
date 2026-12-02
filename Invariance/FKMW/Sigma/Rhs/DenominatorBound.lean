import Invariance.FKMW.Sigma.Rhs.DenominatorBoundCore
import Invariance.FKMW.Sigma.Rhs.Simplify
open Finset

/-!
# The denominator error term under `sigmaPaper`

In the invariance bound with the paper's cutoff width `σ = sigmaPaper p d τ n` (Filmus–Kindler–
Mossel–Wimmer, *Invariance principle on the slice*, proof of Theorem 5.8), the term coming from
the denominator of the smoothing is the centered moment term times
`((27A + 2)(1/σ)(1/xDenOf n σ)) / (σ/32)`. Using `denomErrorFactor_le_d_rpow_mul_n_rpow`, this
file bounds that factor by the rate `(27A + 2) · 32 d^{7/20} n^{-23/240}` and states the resulting
invariance bound.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- Invariance bound with the paper's `σ`, denominator term bounded by an `n, d` rate.
Assume `p = r/n ≤ 1/2`, `n ≥ d²/(p(1-p))`, `f` of degree `d > 0` with variance at most `1` and
all slice influences at most `τslice`, `ψ` `C`-Lipschitz, and the regime `I ≥ 1`, `τslice ≤ I^{-d}`,
`I^d ≤ n`, `2 ρ_p^{1/5} ≤ I^{1/60}`, `cutoffMassConst p · d^{7/5} ≤ n^{23/60}`.
Then, with `En = EnBound_prod_triBump_chooseM … (sigmaPaper p d τslice n) C`,
`|𝔼_𝒢 ψ(harmonicExtension f) - 𝔼_slice ψ(f)| ≤ √(80e) C · paperRate p τslice n d + En/(σ/32)
  + boundedCenteredDenomTerm r f C`,
where `boundedCenteredDenomTerm` is the centered moment term times
`(27A + 2) · 32 d^{7/20} n^{-23/240}`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denomBound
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
    ∃ En : ℝ,
      En =
        EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
          (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩ ∧
      let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / sigmaData.denom32) +
          sigmaData.boundedCenteredDenomTerm r f C := by
  rcases
      abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified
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
  exact
    exists_sigmaPaper_regime_simplified_denomBound_of_simplified
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d)
      (p := p)
      (ψ := ψ) (C := C) (hC_pos := hC_pos)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (EnDef := EnBound_prod_triBump_chooseM n r p (fun S => f S - avg f) d τslice
        (Invariance.FKMW.sigmaPaper p d τslice n) ⟨C, le_of_lt hC_pos⟩)
      (EnBoundCentered := En)
      hEn
      (by
        -- The two sides agree up to an elided instance argument that the closing `exact` of `simpa`
        -- rejects, so both sides are simplified and the goal is closed with `exact`.
        simp only [sigmaPaperData, SigmaPaperData.rawCenteredDenomTerm,
          SigmaPaperData.centeredMomentTerm,
          SigmaPaperData.denomRawFactor, SigmaPaperData.denom32, SigmaPaperData.denomBase,
          SigmaPaperData.kernelA, SigmaPaperData.sigma, sigmaCenteredMomentTerm, sigmaDenomBase,
          sigmaKernelA, berryEsseenKernelConst,
          gaussianCenteredSecondMoment, mul_div_assoc] at hbound ⊢
        exact hbound)

end

end

end

end Invariance.FKMW
