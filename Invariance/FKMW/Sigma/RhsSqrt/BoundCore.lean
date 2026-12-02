import Invariance.FKMW.Sigma.Rhs.DenominatorBoundCore
import Invariance.FKMW.Sigma.SqrtTermBound

/-!
# The centered moment term under `sigmaPaper`: algebraic step

In the invariance bound with the paper's cutoff width, the denominator error term is
`C √(𝔼_𝒢[(F - avg f)²])` times `(27A + 2) · 32 d^{7/20} n^{-23/240}`, where `F` is the harmonic
extension of `f`. For `f` of degree at most `d` with variance at most `1` and
`n ≥ d²/(p(1-p))`, the square root is at most `2`
(`sqrt_gaussianMeanP_harmonicExtension_sub_avg_sq_le_two`), so the term is at most
`boundedConstantDenomTerm C = 2C · (27A + 2) · 32 d^{7/20} n^{-23/240}`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- If `|𝔼_𝒢 ψ(harmonicExtension f) - 𝔼_slice ψ(f)|` is at most
`√(80e) C · paperRate + En/(σ/32) + boundedCenteredDenomTerm r f C` for some `En` satisfying
`EnProp`, then the same holds with `boundedCenteredDenomTerm r f C` replaced by
`boundedConstantDenomTerm C`. Assumes `p = r/n ∈ (0, 1)`, `n ≥ d²/(p(1-p))`, `f` of
degree at most `d` and variance at most `1`, and `C > 0`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_core
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (τslice : ℝ)
    (EnProp : ℝ → Prop)
    (hbase :
      ∃ En : ℝ,
        EnProp En ∧
        let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
            (En / sigmaData.denom32) +
            sigmaData.boundedCenteredDenomTerm r f C) :
    ∃ En : ℝ,
      EnProp En ∧
      let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / sigmaData.denom32) +
          sigmaData.boundedConstantDenomTerm C := by
  rcases hbase with ⟨En, hEn, hbound⟩
  refine ⟨En, hEn, ?_⟩
  let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
  have hsqrt_le :
      Real.sqrt (gaussianMeanP n p (fun x =>
        (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ))) ≤ (2 : ℝ) :=
    sqrt_gaussianMeanP_harmonicExtension_sub_avg_sq_le_two
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hn_large := hn_large) (hVar := hVar)
  set A : ℝ := sigmaKernelA p
  set rate : ℝ := (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240)
  have hA_nonneg : 0 ≤ A := by
    simpa [A] using sigmaKernelA_nonneg p
  have hfactor_nonneg :
      0 ≤ (((27 : ℝ) * A + 2) * ((32 : ℝ) * rate) : ℝ) := by
    have h1 : 0 ≤ ((27 : ℝ) * A + 2) := by
      exact add_nonneg (mul_nonneg (by norm_num) hA_nonneg) (by norm_num)
    have hrate : 0 ≤ rate := by
      have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have hn0 : 0 ≤ (n : ℝ) := le_of_lt (show (0 : ℝ) < (n : ℝ) by exact_mod_cast hn_pos)
      exact mul_nonneg (Real.rpow_nonneg hd0 _) (Real.rpow_nonneg hn0 _)
    exact mul_nonneg h1 (mul_nonneg (by norm_num) hrate)
  have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
  have hCsqrt_le :
      C * Real.sqrt (gaussianMeanP n p (fun x =>
        (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ))) ≤ C * (2 : ℝ) :=
    mul_le_mul_of_nonneg_left hsqrt_le hC_nonneg
  have hlast_le :
      (C *
            Real.sqrt (gaussianMeanP n p (fun x =>
              (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
          (((27 : ℝ) * A + 2) * ((32 : ℝ) * rate)) ≤
        (C * (2 : ℝ)) * (((27 : ℝ) * A + 2) * ((32 : ℝ) * rate)) :=
    mul_le_mul_of_nonneg_right hCsqrt_le hfactor_nonneg
  have hbound' :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) +
          ((C *
                Real.sqrt (gaussianMeanP n p (fun x =>
                  (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
              (((27 : ℝ) * A + 2) * ((32 : ℝ) * rate))) := by
    -- The two sides agree up to an elided instance argument that the closing `exact` of `simpa`
    -- rejects, so both sides are simplified and the goal is closed with `exact`.
    simp only [ A, rate, sigmaPaperData, SigmaPaperData.boundedCenteredDenomTerm,
      SigmaPaperData.centeredMomentTerm, SigmaPaperData.denomBoundFactor,
      SigmaPaperData.denomBoundScale, SigmaPaperData.denom32, SigmaPaperData.kernelA,
      SigmaPaperData.sigma, sigmaKernelA, berryEsseenKernelConst,
      sigmaCenteredMomentTerm, gaussianCenteredSecondMoment,
      mul_assoc, mul_left_comm, mul_comm] at hbound ⊢
    exact hbound
  have hfinal :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) +
          ((C * (2 : ℝ)) * (((27 : ℝ) * A + 2) * ((32 : ℝ) * rate))) := by
    have hRHS :
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
            (En / ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) +
            ((C *
                  Real.sqrt (gaussianMeanP n p (fun x =>
                    (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))) *
                (((27 : ℝ) * A + 2) * ((32 : ℝ) * rate))) ≤
          (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
            (En / ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)) +
            ((C * (2 : ℝ)) * (((27 : ℝ) * A + 2) * ((32 : ℝ) * rate))) := by
      have htmp :=
        add_le_add_left hlast_le
          ((Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
            (En / ((Invariance.FKMW.sigmaPaper p d τslice n) / 32)))
      simpa [add_assoc, mul_assoc, mul_left_comm, mul_comm] using htmp
    exact le_trans hbound' hRHS
  simpa only [sigmaData, A, rate, sigmaPaperData, SigmaPaperData.boundedConstantDenomTerm,
    SigmaPaperData.denomBoundFactor, SigmaPaperData.denomBoundScale,
    SigmaPaperData.denom32, SigmaPaperData.kernelA, SigmaPaperData.sigma,
    sigmaKernelA, berryEsseenKernelConst, pLikeKernelConst,
    mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hfinal

/-- The same statement as
`abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_core`. -/
lemma exists_sigmaPaper_regime_simplified_denom_sqrtBound_of_denomBound
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (τslice : ℝ)
    (EnProp : ℝ → Prop)
    (hbase :
      ∃ En : ℝ,
        EnProp En ∧
        let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
        |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
            sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
          (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
            (En / sigmaData.denom32) +
            sigmaData.boundedCenteredDenomTerm r f C) :
    ∃ En : ℝ,
      EnProp En ∧
      let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / sigmaData.denom32) +
          sigmaData.boundedConstantDenomTerm C := by
  exact
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denom_sqrtBound_core
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f)
      (d := d) (hdeg := hdeg)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one)
      (hn_large := hn_large)
      (ψ := ψ) (C := C) (hC_pos := hC_pos)
      (hVar := hVar)
      (τslice := τslice)
      (EnProp := EnProp) (hbase := hbase)

end

end

end

end Invariance.FKMW
