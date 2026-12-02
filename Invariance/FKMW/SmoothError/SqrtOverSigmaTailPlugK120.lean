import Invariance.FKMW.Sigma.RhsSqrt.NonzeroCutoffPow4
import Invariance.FKMW.Sigma.TailDeltaBoundK120
import Invariance.FKMW.SmoothError.AssembleHelpers
open Finset

/-!
# The cutoff part of `√EnSmooth/σ` in the `δ`-regime (`K = 120`)

Two bounds on the Gaussian-versus-slice difference at `σ = sigmaPaper p d τslice n`:

* `…_unfoldSqrtEnSmooth` replaces the smooth-error contribution `192·C·√a/σ` by
  `192·C·(√main + √tail)/σ` (`SigmaPaperData.enSmoothMainTailNoB0`), with `tail = σ³/64`;
* `…_tailPlug_K120` bounds `√tail/σ` by `2^{1/5}δ/8`, using
  `sqrt_tail_over_sigma_le_two_rpow_one_fifth_mul_delta_div_eight_of_paperRegime_K120`, under
  `τslice ≤ Ip^{-d} δ^120` and `Ip^d / δ^120 ≤ n`.

What remains is the main term `√main/σ`, bounded in
`Invariance.FKMW.SmoothError.Main.ContributionBoundK120`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian LipschitzSmoothApprox1D

/-- For `f` of degree `d ≥ 1` on the slice with `Var f ≤ 1` and slice influences at most
`τslice`, `p = r/n ≤ 1/2`, a `C`-Lipschitz `ψ` and the size conditions on `n`: at
`σ = sigmaPaper p d τslice n`, the Gaussian mean of `ψ ∘ f̃` and the slice average of `ψ ∘ f`
differ by at most
`√(80e)·C·paperRate p τslice n d + Cσ/2 + enSmoothMainTailNoB0 C b + 2C·denomBoundFactor`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth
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
          sigmaData.enSmoothMainTailNoB0 C budget.value +
        sigmaData.boundedConstantDenomTerm C := by
  intro sigmaData budget
  classical
  let σ : ℝ := sigmaData.sigma
  let τcube : ℝ := sigmaData.tauCube
  let a : ℝ := sigmaData.enSmoothCutoffPow4
  let main : ℝ := sigmaData.enSmoothMain
  let tail : ℝ := sigmaData.enSmoothTail
  let b : ℝ := budget.value
  have hbase :=
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0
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
  have hbase' :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (C * σ) / 2 + (if b = 0 then 0 else 192 * C * Real.sqrt a / σ) +
          sigmaData.boundedConstantDenomTerm C := by
    simpa [sigmaData, budget, σ, a, b, SigmaPaperData.enSmoothCutoffPow4NoB0,
      enSmoothCutoffPow4NoB0At, SigmaPaperData.boundedConstantDenomTerm,
      SigmaPaperData.denomBoundFactor, SigmaPaperData.denomBoundScale, SigmaPaperData.kernelA]
      using hbase
  let hs : SigmaPaperSideCond p d τslice n :=
    sigmaPaperSideCond_of_uniform_le_of_regime (n := n) (r := r) hrn hn_pos f d p τslice I hd_pos
      h_low_influence hI_ge_one hτ_le hn_ge hI_big hnd
  have hσ_pos : 0 < σ := by
    simpa [sigmaData, σ, SigmaPaperData.sigma] using hs.sigma_pos
  have hσ_le_one : σ ≤ 1 := by
    simpa [sigmaData, σ, SigmaPaperData.sigma] using hs.sigma_le_one
  have hsqrt :
      Real.sqrt a / σ ≤ (Real.sqrt main + Real.sqrt tail) / σ := by
    have hbound :=
      sqrt_EnSmooth_over_sigma_le_of_parameterBounds_cutoffPow4 (n := n) (hn_pos := hn_pos)
        (p := p) (τ := τcube) (σ := σ) (d := d) hp_pos hp_lt_one hσ_pos hσ_le_one
    have hmain_eq :
        enSmoothCutoffPow4MainBound n p τcube σ d = enSmoothMainTerm n p τcube σ d := by
      simpa [enSmoothMainUnfoldedTerm] using
        (unfoldedMain_eq_enSmoothMainTerm (n := n) (p := p) (τ := τcube) (σ := σ) (d := d))
    rw [hmain_eq] at hbound
    simpa [sigmaData, σ, τcube, a, main, tail, sigmaPaperData, SigmaPaperData.enSmoothCutoffPow4,
      SigmaPaperData.enSmoothMain, SigmaPaperData.enSmoothTail, SigmaPaperData.tauCube,
      SigmaPaperData.sigma, enSmoothCutoffPow4At]
      using hbound
  by_cases hb0 : b = 0
  ·
    simpa [sigmaData, budget, σ, b, hb0, SigmaPaperData.enSmoothMainTailNoB0,
      SigmaPaperData.boundedConstantDenomTerm,
      SigmaPaperData.denomBoundFactor, SigmaPaperData.denomBoundScale, SigmaPaperData.kernelA,
      add_assoc, add_left_comm, add_comm] using hbase'
  ·
    have hterm :
        (192 * C * Real.sqrt a / σ) ≤ (192 * C * ((Real.sqrt main + Real.sqrt tail) / σ)) := by
      have hmul_nonneg : 0 ≤ (192 : ℝ) * C := by positivity
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_left hsqrt hmul_nonneg)
    have hif :
        (if b = 0 then 0 else 192 * C * Real.sqrt a / σ) ≤
          (if b = 0 then 0 else 192 * C * ((Real.sqrt main + Real.sqrt tail) / σ)) := by
      simp [hb0, hterm]
    have hle := add_if_eq_zero_mono
      (left := (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2)
      (right := sigmaData.boundedConstantDenomTerm C)
      (b := b)
      (x := 192 * C * Real.sqrt a / σ)
      (y := 192 * C * ((Real.sqrt main + Real.sqrt tail) / σ))
      hif
    simpa [sigmaData, budget, σ, main, tail, b, SigmaPaperData.enSmoothMainTailNoB0,
      SigmaPaperData.boundedConstantDenomTerm,
      SigmaPaperData.denomBoundFactor, SigmaPaperData.denomBoundScale, SigmaPaperData.kernelA]
      using le_trans hbase' hle

/-- The bound of the `…_unfoldSqrtEnSmooth` lemma with `√tail/σ` replaced by `2^{1/5}δ/8`, under
the additional `δ`-regime hypotheses `τslice ≤ Ip^{-d} δ^120`, `Ip^d / δ^120 ≤ n`
(`0 < δ ≤ 1`, `Ip ≥ 1`, `2 ρ_p^{1/5} ≤ Ip^{1/60}`). -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120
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
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60))
    -- The `δ`-regime; it is used only for the tail term `√(σ³/64)/σ`.
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (Ip : ℝ) (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hτ_paper : τslice ≤ Ip ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
    let budget : SmoothErrorBudget n r := smoothErrorBudget n r p C f
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
        (C * sigmaData.sigma) / 2 +
          sigmaData.enSmoothMainTailDeltaNoB0 C budget.value δ +
        sigmaData.boundedConstantDenomTerm C := by
  intro sigmaData budget
  classical
  let σ : ℝ := sigmaData.sigma
  let main : ℝ := sigmaData.enSmoothMain
  let tail : ℝ := sigmaData.enSmoothTail
  let b : ℝ := budget.value
  have hbase :=
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth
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
  have hbase' :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (C * σ) / 2 +
            (if b = 0 then 0 else
              192 * C * ((Real.sqrt main + Real.sqrt tail) / σ)) +
          sigmaData.boundedConstantDenomTerm C := by
    simpa [sigmaData, budget, σ, main, tail, b, SigmaPaperData.enSmoothMainTailNoB0,
      SigmaPaperData.boundedConstantDenomTerm,
      SigmaPaperData.denomBoundFactor, SigmaPaperData.denomBoundScale, SigmaPaperData.kernelA]
      using hbase
  have hτ_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  have htail :
      Real.sqrt tail / σ ≤ ((2 : ℝ) ^ ((1 : ℝ) / 5) * δ) / 8 := by
    simpa [sigmaData, σ, tail, SigmaPaperData.enSmoothTail, SigmaPaperData.sigma,
      sigmaPaperData, enSmoothCutoffPow4TailBound] using
      (sqrt_tail_over_sigma_le_two_rpow_one_fifth_mul_delta_div_eight_of_paperRegime_K120
        (p := p) (τ := τslice) (δ := δ) (Ip := Ip) (n := n) (d := d)
        hn_pos hd_pos hτ_nonneg hδ_pos hδ_le_one hIp_ge_one hIp_big hτ_paper hn_paper)
  have hif :
      (if b = 0 then 0 else (192 * C * ((Real.sqrt main + Real.sqrt tail) / σ))) ≤
        (if b = 0 then 0 else (192 * C * (Real.sqrt main / σ + (((2 : ℝ) ^ ((1 : ℝ) / 5) * δ) / 8)))) := by
    have hmul_nonneg : 0 ≤ (192 : ℝ) * C := by positivity
    have htail' :
        (Real.sqrt main + Real.sqrt tail) / σ ≤
          Real.sqrt main / σ + ((2 : ℝ) ^ ((1 : ℝ) / 5) * δ) / 8 := by
      have hadd :
          (Real.sqrt main + Real.sqrt tail) / σ =
            Real.sqrt main / σ + Real.sqrt tail / σ := by
        simp [add_div]
      have htail'' :=
        add_le_add_left htail (Real.sqrt main / σ)
      rw [hadd]
      simpa [add_assoc, add_left_comm, add_comm] using htail''
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (if_eq_zero_mul_mono (b := b) (scale := (192 : ℝ) * C)
        hmul_nonneg htail')
  have hle :
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2 +
            (if b = 0 then 0 else 192 * C * ((Real.sqrt main + Real.sqrt tail) / σ)) +
            sigmaData.boundedConstantDenomTerm C
          ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2 +
            (if b = 0 then 0 else
              192 * C * (Real.sqrt main / σ + ((2 : ℝ) ^ ((1 : ℝ) / 5) * δ) / 8)) +
            sigmaData.boundedConstantDenomTerm C := by
    simpa using
      (add_if_eq_zero_mono
        (left := (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2)
        (right := sigmaData.boundedConstantDenomTerm C)
        (b := b)
        (x := 192 * C * ((Real.sqrt main + Real.sqrt tail) / σ))
        (y := 192 * C * (Real.sqrt main / σ + ((2 : ℝ) ^ ((1 : ℝ) / 5) * δ) / 8))
        hif)
  simpa [sigmaData, budget, σ, main, b, SigmaPaperData.enSmoothTailDeltaK120,
    enSmoothTailDeltaK120Term, SigmaPaperData.enSmoothMainTailDeltaNoB0] using
    le_trans hbase' hle

end

end

end

end Invariance.FKMW
