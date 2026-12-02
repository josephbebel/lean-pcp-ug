import Invariance.FKMW.SmoothError.Budget
import Invariance.FKMW.SmoothError.SplitTermAssemblyK120
import Invariance.FKMW.SmoothError.SqrtOverSigmaTailPlugK120
import Invariance.FKMW.Sigma.Setup
open Finset

/-!
# The main smooth-error contribution in the `δ`-regime (`K = 120`)

In the regime `τslice ≤ Ip^{-d} δ^120`, `n ≥ Ip^d / δ^120` (`0 < δ ≤ 1`), the slice-versus-Gaussian
bound at `σ = sigmaPaper p d τslice n` from
`abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120`
contains the term `192·C·(√main/σ + 2^{1/5}δ/8)` (or `0` when the second-moment value `b` is `0`),
where `main = SigmaPaperData.enSmoothMain`.

* The `…_splitMain` lemma bounds `√main/σ` by the four-term sum
  `enSmoothSplitMain = √(enSmoothMainPref p) · (√T₁ + √T₂ + √T₃ + √T₄)/σ`.
* The `…_splitMain_paperBound` lemma bounds that sum by `enSmoothMainSplitPaperBoundMain p δ`,
  which is linear in `δ` and depends only on `p`, using
  `enSmoothMain_split_pref_mul_over_sigmaPaper_le_const_mul_delta_K120`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian LipschitzSmoothApprox1D

/-- Under the hypotheses of the `…_tailPlug_K120` bound, the difference between the Gaussian mean
of `ψ ∘ f̃` and the slice average of `ψ ∘ f` is at most
`√(80e)·C·paperRate p τslice n d + Cσ/2 + enSmoothSplitTailDeltaNoB0 C b δ + 2C·denomBoundFactor`,
with `σ = sigmaPaper p d τslice n` and the main smooth-error term split into four summands. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120_splitMain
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
          sigmaData.enSmoothSplitTailDeltaNoB0 C budget.value δ +
        sigmaData.boundedConstantDenomTerm C := by
  intro sigmaData budget
  classical
  let σ : ℝ := sigmaData.sigma
  let τcube : ℝ := sigmaData.tauCube
  let main : ℝ := sigmaData.enSmoothMain
  let b : ℝ := budget.value
  have hbase :=
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120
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
      (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
      (Ip := Ip) (hIp_ge_one := hIp_ge_one) (hIp_big := hIp_big)
      (hτ_paper := hτ_paper) (hn_paper := hn_paper)
  have hbase' :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (C * σ) / 2 +
            (if b = 0 then 0 else
              192 * C * (Real.sqrt main / σ + sigmaData.enSmoothTailDeltaK120 δ)) +
          sigmaData.boundedConstantDenomTerm C := by
    simpa [sigmaData, budget, σ, main, b, SigmaPaperData.enSmoothTailDeltaK120,
      SigmaPaperData.enSmoothMainTailDeltaNoB0,
      SigmaPaperData.boundedConstantDenomTerm, SigmaPaperData.denomBoundFactor,
      SigmaPaperData.denomBoundScale, SigmaPaperData.kernelA] using hbase
  let hs : SigmaPaperSideCond p d τslice n :=
    sigmaPaperSideCond_of_uniform_le_of_regime (n := n) (r := r) hrn hn_pos f d p τslice I hd_pos
      h_low_influence hI_ge_one hτ_le hn_ge hI_big hnd
  have hσ_pos : 0 < σ := by
    simpa [sigmaData, σ, SigmaPaperData.sigma] using hs.sigma_pos
  have hsplit :
      Real.sqrt main / σ ≤ sigmaData.enSmoothSplitMain := by
    simpa [sigmaData, σ, τcube, main, sigmaPaperData, SigmaPaperData.enSmoothMain,
      SigmaPaperData.enSmoothSplitMain, SigmaPaperData.tauCube, SigmaPaperData.sigma] using
      (sqrt_enSmoothMainTerm_over_sigma_le_sum (n := n) (p := p) (τ := τcube) (σ := σ) (d := d)
        hσ_pos hp_pos hp_lt_one)
  have hif :
      (if b = 0 then 0 else
            (192 * C * (Real.sqrt main / σ + sigmaData.enSmoothTailDeltaK120 δ)))
        ≤
      (if b = 0 then 0 else
            (192 * C * (sigmaData.enSmoothSplitMain + sigmaData.enSmoothTailDeltaK120 δ))) := by
    have hmul_nonneg : 0 ≤ (192 : ℝ) * C := by positivity
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (if_eq_zero_mul_add_mono
        (b := b)
        (scale := (192 : ℝ) * C)
        (tail := sigmaData.enSmoothTailDeltaK120 δ)
        hmul_nonneg
        hsplit)
  have hle :
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2 +
            (if b = 0 then 0 else
              192 * C * (Real.sqrt main / σ + sigmaData.enSmoothTailDeltaK120 δ)) +
            sigmaData.boundedConstantDenomTerm C
          ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2 +
            (if b = 0 then 0 else
              192 * C * (sigmaData.enSmoothSplitMain + sigmaData.enSmoothTailDeltaK120 δ)) +
            sigmaData.boundedConstantDenomTerm C := by
    simpa using
      (add_if_eq_zero_mono
        (left := (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2)
        (right := sigmaData.boundedConstantDenomTerm C)
        (b := b)
        (x := 192 * C * (Real.sqrt main / σ + sigmaData.enSmoothTailDeltaK120 δ))
        (y := 192 * C * (sigmaData.enSmoothSplitMain + sigmaData.enSmoothTailDeltaK120 δ))
        hif)
  simpa [sigmaData, budget, σ, b, SigmaPaperData.enSmoothSplitTailDeltaNoB0] using
    le_trans hbase' hle

/-- Under the same hypotheses, the difference between the Gaussian mean of `ψ ∘ f̃` and the slice
average of `ψ ∘ f` is at most
`√(80e)·C·paperRate p τslice n d + Cσ/2 + enSmoothSplitPaperBoundNoB0 C b δ + 2C·denomBoundFactor`,
where the third term is `192·C·(enSmoothMainSplitPaperBoundMain p δ + 2^{1/5}δ/8)` (or `0` when
`b = 0`), an explicit multiple of `C·δ` depending only on `p`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120_splitMain_paperBound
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
    -- The `δ`-regime: `τslice ≤ Ip^{-d} δ^120` and `n ≥ Ip^d / δ^120`, with `0 < δ ≤ 1`.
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
          sigmaData.enSmoothSplitPaperBoundNoB0 C budget.value δ +
        sigmaData.boundedConstantDenomTerm C := by
  intro sigmaData budget
  classical
  let σ : ℝ := sigmaData.sigma
  let τcube : ℝ := sigmaData.tauCube
  let b : ℝ := budget.value
  have hsplitMain :=
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120_splitMain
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
      (δ := δ) (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
      (Ip := Ip) (hIp_ge_one := hIp_ge_one) (hIp_big := hIp_big)
      (hτ_paper := hτ_paper) (hn_paper := hn_paper)
  have hsplitMain' :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (C * σ) / 2 +
            (if b = 0 then 0 else
              192 * C * (sigmaData.enSmoothSplitMain + sigmaData.enSmoothTailDeltaK120 δ)) +
          sigmaData.boundedConstantDenomTerm C := by
    simpa [sigmaData, budget, σ, b, SigmaPaperData.boundedConstantDenomTerm,
      SigmaPaperData.denomBoundFactor, SigmaPaperData.denomBoundScale,
      SigmaPaperData.kernelA, SigmaPaperData.enSmoothSplitTailDeltaNoB0] using hsplitMain
  have hτslice_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  have hmainBound :=
    enSmoothMain_split_pref_mul_over_sigmaPaper_le_const_mul_delta_K120
      (n := n) (p := p) (τslice := τslice) (δ := δ) (Ip := Ip) (d := d)
      (hn_pos := hn_pos) (hd_pos := hd_pos) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hτslice_nonneg := hτslice_nonneg) (hn_large := hn_large)
      (hδ_pos := hδ_pos) (hδ_le_one := hδ_le_one)
      (hIp_ge_one := hIp_ge_one) (hIp_big := hIp_big)
      (hτ_paper := hτ_paper) (hn_paper := hn_paper)
  have hif :
      (if b = 0 then 0 else
            192 * C * (sigmaData.enSmoothSplitMain + sigmaData.enSmoothTailDeltaK120 δ))
        ≤ (if b = 0 then 0 else enSmoothMainSplitPaperBoundTerm p C δ) := by
    have hmul_nonneg : 0 ≤ (192 : ℝ) * C := by positivity
    have hmainBound' :
        sigmaData.enSmoothSplitMain ≤ enSmoothMainSplitPaperBoundMain p δ := by
      simpa [sigmaData, σ, τcube, sigmaPaperData, SigmaPaperData.enSmoothSplitMain,
        SigmaPaperData.tauCube,
        SigmaPaperData.sigma, mul_assoc, mul_left_comm, mul_comm, add_assoc] using hmainBound
    have hmul :
        (if b = 0 then 0 else
          (192 : ℝ) * C *
            (sigmaData.enSmoothSplitMain + sigmaData.enSmoothTailDeltaK120 δ))
          ≤
        (if b = 0 then 0 else
          (192 : ℝ) * C *
            (enSmoothMainSplitPaperBoundMain p δ + sigmaData.enSmoothTailDeltaK120 δ)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (if_eq_zero_mul_add_mono
          (b := b)
          (scale := (192 : ℝ) * C)
          (tail := sigmaData.enSmoothTailDeltaK120 δ)
          hmul_nonneg
          hmainBound')
    have hterm :
        (192 : ℝ) * C *
              (enSmoothMainSplitPaperBoundMain p δ + sigmaData.enSmoothTailDeltaK120 δ) =
          enSmoothMainSplitPaperBoundTerm p C δ := by
      simp [enSmoothMainSplitPaperBoundTerm, SigmaPaperData.enSmoothTailDeltaK120,
        enSmoothTailDeltaK120Term]
    simpa [hterm] using hmul
  -- Replace the split sum by the explicit bound `enSmoothMainSplitPaperBoundTerm p C δ`.
  have hle :
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2 +
            (if b = 0 then 0 else
              192 * C * (sigmaData.enSmoothSplitMain + sigmaData.enSmoothTailDeltaK120 δ)) +
            sigmaData.boundedConstantDenomTerm C
          ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2 +
            (if b = 0 then 0 else enSmoothMainSplitPaperBoundTerm p C δ) +
            sigmaData.boundedConstantDenomTerm C := by
    let leftPart : ℝ :=
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d + (C * σ) / 2
    simpa [leftPart] using
      (add_if_eq_zero_mono
        (left := leftPart)
        (right := sigmaData.boundedConstantDenomTerm C)
        (b := b)
        (x := 192 * C * (sigmaData.enSmoothSplitMain + sigmaData.enSmoothTailDeltaK120 δ))
        (y := enSmoothMainSplitPaperBoundTerm p C δ)
        hif)
  simpa [sigmaData, budget, σ, b, sigmaPaperData, SigmaPaperData.sigma,
    SigmaPaperData.enSmoothSplitPaperBoundNoB0] using
    le_trans hsplitMain' hle

end

end

end

end Invariance.FKMW
