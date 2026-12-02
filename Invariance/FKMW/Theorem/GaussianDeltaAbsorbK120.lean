import Invariance.FKMW.SmoothError.Main.DeltaAbsorbK120
import Invariance.FKMW.Regime.Constants
import Mathlib.Tactic
open Finset

/-!
# The Gaussian bound at the constant `I = IpPaper p` (`K = 120`)

`abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_IpPaper_K120` specializes the
parameters `I` and `Ip` of the bound `…_paperDeltaAbsorb`
(`Invariance.FKMW.SmoothError.Main.DeltaAbsorbK120`) to the paper's constant `IpPaper p`. Its
side conditions `n ≥ d²/(p(1-p))`, `cutoffMassConst p · d^{7/5} ≤ n^{23/60}`, `τslice ≤ I^{-d}`
and `I^d ≤ n` follow from `τslice ≤ I^{-d} δ^120` and `I^d / δ^120 ≤ n`, since `δ ≤ 1`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian LipschitzSmoothApprox1D

set_option maxHeartbeats 20000 in
/-- For `f` of degree `d ≥ 1` on the slice with `Var f ≤ 1`, `p = r/n ≤ 1/2`, a `C`-Lipschitz `ψ`
(`C > 0`) and `0 < δ ≤ 1`: if every slice influence of `f` is at most `IpPaper p ^ (-d) · δ^120`
and `IpPaper p ^ d / δ^120 ≤ n`, then the Gaussian mean of `ψ ∘ f̃` and the slice average of
`ψ ∘ f` differ by at most `CpPaperGaussian p · C · δ`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_paperRegime_IpPaper_K120
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C) (hψ_lip : LipschitzWith ⟨C, le_of_lt hC_pos⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    -- The `δ`-regime at `I = IpPaper p`.
    (δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hτ_paper : τslice ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        CpPaperGaussian p * C * δ := by
  let I : ℝ := IpPaper p
  have hI_ge_one : (1 : ℝ) ≤ I := by
    simpa [I] using one_le_IpPaper p
  have hI_big :
      (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ I ^ ((1 : ℝ) / 60) := by
    simpa [I] using hIpPaper_big p

  -- Since `δ ≤ 1`, `Ip^d / δ^120 ≤ n` implies `Ip^d ≤ n`.
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hδ_pow_le_one : δ ^ (120 : ℝ) ≤ (1 : ℝ) :=
    Real.rpow_le_one hδ_nonneg hδ_le_one (by norm_num : (0 : ℝ) ≤ (120 : ℝ))
  have hIp_pow_le : (I : ℝ) ^ (d : ℕ) ≤ (n : ℝ) := by
    have hI_nonneg : 0 ≤ I := IpPaper_nonneg p
    have hI_pow_nonneg : 0 ≤ (I : ℝ) ^ (d : ℕ) := by positivity
    have hdiv_ge :
        (I : ℝ) ^ (d : ℕ) ≤ ((I : ℝ) ^ (d : ℕ)) / (δ ^ (120 : ℝ)) := by
      have hδpow_pos : 0 < δ ^ (120 : ℝ) := by
        exact Real.rpow_pos_of_pos hδ_pos _
      have hinv_ge_one : (1 : ℝ) ≤ (1 : ℝ) / (δ ^ (120 : ℝ)) := by
        have : (δ ^ (120 : ℝ)) ≤ (1 : ℝ) := hδ_pow_le_one
        simpa [one_div] using (one_div_le_one_div_of_le hδpow_pos this)
      simpa [div_eq_mul_inv, one_div, mul_assoc] using
        (mul_le_mul_of_nonneg_left hinv_ge_one hI_pow_nonneg)
    have hn_paper' : ((I : ℝ) ^ (d : ℕ)) / (δ ^ (120 : ℝ)) ≤ (n : ℝ) := by
      simpa [I, Real.rpow_natCast] using hn_paper
    exact le_trans hdiv_ge hn_paper'

  have hn_large :
      (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)) := by
    have hn_ge' : (IpPaper p) ^ d ≤ (n : ℝ) := by simpa [I] using hIp_pow_le
    exact hn_large_of_n_ge_IpPaper_pow (n := n) (d := d) (p := p) hp_pos hp_lt_one hd_pos hn_ge'

  have hnd :
      Invariance.FKMW.cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60) := by
    have hn_ge' : (IpPaper p) ^ d ≤ (n : ℝ) := by simpa [I] using hIp_pow_le
    simpa using (hnd_of_n_ge_IpPaper_pow (n := n) (d := d) (p := p) hd_pos hn_ge')

  have hτ_le : τslice ≤ I ^ (-(d : ℝ)) := by
    have hmul_le :
        I ^ (-(d : ℝ)) * δ ^ (120 : ℝ) ≤ I ^ (-(d : ℝ)) := by
      have hI_pow_nonneg : 0 ≤ I ^ (-(d : ℝ)) := Real.rpow_nonneg (IpPaper_nonneg p) _
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hδ_pow_le_one hI_pow_nonneg
    exact le_trans hτ_paper hmul_le

  have hn_ge : (I ^ (d : ℝ)) ≤ (n : ℝ) := by
    simpa [Real.rpow_natCast, I] using hIp_pow_le

  simpa [I] using
    (abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_enReduced_cutoffPow4_noB0_unfoldSqrtEnSmooth_tailPlug_K120_splitMain_paperDeltaAbsorb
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
      (Ip := I) (hIp_ge_one := hI_ge_one) (hIp_big := hI_big)
      (hτ_paper := by simpa [I] using hτ_paper)
      (hn_paper := by simpa [I] using hn_paper))

end

end

end

end Invariance.FKMW
