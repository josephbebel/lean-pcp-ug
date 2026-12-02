import Invariance.FKMW.SmoothError.Main.ContributionBoundK120
import Invariance.FKMW.Regime.DeltaBounds
import Invariance.FKMW.Regime.UniformConstants
import Mathlib.Tactic
open Finset

/-!
# Gaussian-versus-slice error `O_p(C·δ)` in the `δ`-regime (`K = 120`)

Starting from the explicit bound `…_tailPlug_K120_splitMain_paperBound` of
`Invariance.FKMW.SmoothError.Main.ContributionBoundK120`, this file uses the regime inequalities
of `Invariance.FKMW.Regime.DeltaBounds` (`paperRate ≤ 2δ`, `σ ≤ 2δ` and
`d^{7/20} n^{-23/240} ≤ δ`, valid when `τslice ≤ Ip^{-d} δ^120` and `n ≥ Ip^d / δ^120`) to bound
each of the four summands by a multiple of `C·δ`. The result is
`|E_G ψ(f̃) - E_slice ψ(f)| ≤ CpPaperGaussian p · C · δ`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian LipschitzSmoothApprox1D

/-- For `f` of degree `d ≥ 1` on the slice with `Var f ≤ 1` and all slice influences at most
`τslice`, `p = r/n ≤ 1/2`, a `C`-Lipschitz `ψ`, the size conditions on `n` (`hn_large`, `hn_ge`,
`hnd`) and the `δ`-regime `τslice ≤ Ip^{-d} δ^120`, `n ≥ Ip^d / δ^120` with `0 < δ ≤ 1`: the
Gaussian mean of `ψ ∘ f̃` and the slice average of `ψ ∘ f` differ by at most
`CpPaperGaussian p · C · δ`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120_splitMain_paperDeltaAbsorb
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
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        CpPaperGaussian p * C * δ := by
  classical
  let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
  let budget : SmoothErrorBudget n r := smoothErrorBudget n r p C f
  let σ : ℝ := sigmaData.sigma
  let b : ℝ := budget.value
  have hτslice_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hC_nonneg : 0 ≤ C := le_of_lt hC_pos

  -- The regime inequalities, applied with `K = 120 ≥ 60`.
  have hK_ge : (60 : ℝ) ≤ (120 : ℝ) := by norm_num

  have hpaperRate :
      paperRate p τslice n d ≤ (2 : ℝ) * δ :=
    paperRate_le_two_mul_delta_of_paperRegime (n := n) (d := d) (p := p) (τ := τslice) (δ := δ) (K := (120 : ℝ))
      hd_pos hτslice_nonneg hδ_pos hδ_le_one hK_ge hIp_ge_one hIp_big hτ_paper hn_paper

  have hσ_le :
      σ ≤ (2 : ℝ) * δ := by
    simpa [sigmaData, σ, SigmaPaperData.sigma] using
      (sigmaPaper_le_two_mul_delta_of_paperRegime (n := n) (d := d) (p := p) (τ := τslice) (δ := δ)
        (K := (120 : ℝ)) (Ip := Ip)
        hd_pos hτslice_nonneg hδ_pos hδ_le_one hK_ge hIp_ge_one hIp_big hτ_paper hn_paper)

  have hdn_le :
      (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240) ≤ δ := by
    simpa using
      (d_rpow_seven_twentieth_mul_n_rpow_neg_le_delta_of_paperRegime (n := n) (d := d) (p := p) (δ := δ)
        (K := (120 : ℝ)) (Ip := Ip)
        hd_pos hδ_pos hδ_le_one hK_ge hIp_ge_one hIp_big hn_paper)

  have hbase :=
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120_splitMain_paperBound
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
            (if b = 0 then 0 else enSmoothMainSplitPaperBoundTerm p C δ) +
          sigmaData.boundedConstantDenomTerm C := by
    simpa [sigmaData, budget, σ, b, sigmaPaperData, SigmaPaperData.sigma,
      SigmaPaperData.boundedConstantDenomTerm,
      SigmaPaperData.denomBoundFactor, SigmaPaperData.denomBoundScale,
      SigmaPaperData.kernelA, SigmaPaperData.enSmoothSplitPaperBoundNoB0] using hbase

  -- The `p`-dependent coefficient of `C·δ`, one summand per term of the bound.
  let coeffRate : ℝ := CpPaperGaussian_coeffRate
  let coeffSigma : ℝ := CpPaperGaussian_coeffSigma
  let coeffEnSmooth : ℝ := CpPaperGaussian_coeffEnSmooth p
  let coeffLast : ℝ := CpPaperGaussian_coeffLast p
  let Cp : ℝ := coeffRate + coeffSigma + coeffEnSmooth + coeffLast

  have htermRate :
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d ≤ coeffRate * C * δ := by
    have hmul_nonneg : 0 ≤ Real.sqrt (80 * Real.exp 1) * C := by positivity
    have hle := mul_le_mul_of_nonneg_left hpaperRate hmul_nonneg
    have : (Real.sqrt (80 * Real.exp 1) * C) * ((2 : ℝ) * δ) = coeffRate * C * δ := by
      dsimp [coeffRate, CpPaperGaussian_coeffRate]
      ring_nf
    exact le_trans (by simpa [mul_assoc] using hle) (le_of_eq this)

  have htermSigma :
      (C * σ) / 2 ≤ coeffSigma * C * δ := by
    dsimp [coeffSigma, CpPaperGaussian_coeffSigma]
    -- `σ ≤ 2δ` gives `Cσ/2 ≤ Cδ` since `C ≥ 0`.
    have hscale_nonneg : 0 ≤ C / 2 := by positivity
    have :=
      mul_le_mul_of_nonneg_left hσ_le hscale_nonneg
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this

  have htermEnSmooth :
      (if b = 0 then 0 else enSmoothMainSplitPaperBoundTerm p C δ) ≤ coeffEnSmooth * C * δ := by
    have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.2 hp_lt_one
    have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
    have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp1p_pos
    have hcoeff_nonneg : 0 ≤ coeffEnSmooth := by
      dsimp [coeffEnSmooth]
      have hI1_nonneg : 0 ≤ (∫ t : ℝ, |deriv (mollifierKernel 0) t|) :=
        MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
      have hI2_nonneg : 0 ≤ (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|) :=
        MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
      have hI3_nonneg : 0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|) :=
        MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
      have hp_fac_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
        have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity [hp1p_nonneg]
        exact add_nonneg this (by positivity)
      exact mul_nonneg (by norm_num)
        (add_nonneg
          (mul_nonneg (Real.sqrt_nonneg _)
            (by positivity [hp1p_nonneg, hI1_nonneg, hI2_nonneg, hI3_nonneg,
              paperPVariance_nonneg hp_pos hp_lt_one]))
          (by positivity))
    by_cases hb0 : b = 0
    ·
      simp [hb0]
      exact mul_nonneg (mul_nonneg hcoeff_nonneg hC_nonneg) hδ_nonneg
    ·
      have hEq : enSmoothMainSplitPaperBoundTerm p C δ = coeffEnSmooth * C * δ := by
        simpa [coeffEnSmooth] using enSmoothMainSplitPaperBoundTerm_eq p C δ
      simp [hb0, hEq]

  have htermLast :
        sigmaData.boundedConstantDenomTerm C ≤
        coeffLast * C * δ := by
    -- The last term, using `d^{7/20} n^{-23/240} ≤ δ`.
    dsimp [coeffLast, CpPaperGaussian_coeffLast]
    let Adef : ℝ := sigmaKernelA p
    let X : ℝ := (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240)
    have hX : X ≤ δ := by simpa [X] using hdn_le
    have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.2 hp_lt_one
    have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
    have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp1p_pos
    have hAdef_nonneg : 0 ≤ Adef := by
      have hI3_nonneg :
          0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) :=
        MeasureTheory.integral_nonneg (fun _t => abs_nonneg _)
      have hdiv_nonneg :
          0 ≤ (∫ t : ℝ, |iteratedDeriv 3 (LipschitzSmoothApprox1D.mollifierKernel 0) t|) / 6 := by
        exact div_nonneg hI3_nonneg (by norm_num : (0 : ℝ) ≤ 6)
      have hp_fac_nonneg : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) + 3 := by
        have : 0 ≤ (1 / Real.sqrt (p * (1 - p)) : ℝ) := by positivity [hp1p_nonneg]
        exact add_nonneg this (by positivity)
      exact mul_nonneg hdiv_nonneg hp_fac_nonneg
    have h27Adef_add2_nonneg : 0 ≤ (27 : ℝ) * Adef + 2 := by
      have : 0 ≤ (27 : ℝ) * Adef := mul_nonneg (by norm_num) hAdef_nonneg
      exact add_nonneg this (by positivity)
    have hfac_nonneg : 0 ≤ (C * (64 : ℝ)) * ((27 : ℝ) * Adef + 2) := by
      exact mul_nonneg (mul_nonneg hC_nonneg (by norm_num)) h27Adef_add2_nonneg
    have hmul := mul_le_mul_of_nonneg_left hX hfac_nonneg
    have hmul0 :
        (C * (64 : ℝ) * ((27 : ℝ) * Adef + 2)) * X ≤ (C * (64 : ℝ) * ((27 : ℝ) * Adef + 2)) * δ := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    have hLHS :
        (C * 2) * (((27 : ℝ) * Adef + 2) * (32 * X)) = (C * (64 : ℝ) * ((27 : ℝ) * Adef + 2)) * X := by
      ring_nf
    have hRHS :
        (64 : ℝ) * ((27 : ℝ) * Adef + 2) * C * δ = (C * (64 : ℝ) * ((27 : ℝ) * Adef + 2)) * δ := by
      ring_nf
    have hmul' :
        (C * 2) * (((27 : ℝ) * Adef + 2) * (32 * X)) ≤ (64 : ℝ) * ((27 : ℝ) * Adef + 2) * C * δ := by
      rw [hLHS, hRHS]
      exact hmul0
    simpa [sigmaData, Adef, X, sigmaPaperData, SigmaPaperData.boundedConstantDenomTerm,
      SigmaPaperData.denomBoundFactor, SigmaPaperData.denomBoundScale,
      SigmaPaperData.kernelA] using hmul'

  have hRHS :
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
            (C * σ) / 2 +
              (if b = 0 then 0 else enSmoothMainSplitPaperBoundTerm p C δ) +
            sigmaData.boundedConstantDenomTerm C ≤
        Cp * C * δ := by
    have hsum :
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
              (C * σ) / 2 +
                (if b = 0 then 0 else enSmoothMainSplitPaperBoundTerm p C δ) +
              sigmaData.boundedConstantDenomTerm C ≤
          coeffRate * C * δ + coeffSigma * C * δ +
              coeffEnSmooth * C * δ + coeffLast * C * δ := by
      simpa [add_assoc, add_left_comm, add_comm] using
        add_le_add (add_le_add htermRate htermSigma) (add_le_add htermEnSmooth htermLast)
    calc
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
              (C * σ) / 2 +
                (if b = 0 then 0 else enSmoothMainSplitPaperBoundTerm p C δ) +
              sigmaData.boundedConstantDenomTerm C
          ≤ coeffRate * C * δ + coeffSigma * C * δ +
              coeffEnSmooth * C * δ + coeffLast * C * δ := hsum
      _ = Cp * C * δ := by
            dsimp [Cp]
            ring

  have hfinal : |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))|
        ≤ Cp * C * δ :=
    le_trans hbase' hRHS
  have hCp_eq : Cp = CpPaperGaussian p := by
    simp [Cp, CpPaperGaussian, coeffRate, coeffSigma, coeffEnSmooth, coeffLast]
  simpa [hCp_eq] using hfinal

end

end

end

end Invariance.FKMW
