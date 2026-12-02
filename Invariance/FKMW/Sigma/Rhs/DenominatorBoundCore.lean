import Invariance.FKMW.Sigma.Rhs.SimplifyCore
import Invariance.FKMW.Sigma.Denominator.TermBound

/-!
# The denominator error term under `sigmaPaper`: algebraic step

Given an invariance bound with the paper's cutoff width `σ` whose last term is
`rawCenteredDenomTerm` (the centered moment term times `((27A + 2)(1/σ)(1/xDenOf n σ)) / (σ/32)`),
replace that term by `boundedCenteredDenomTerm` (the centered moment term times
`(27A + 2) · 32 d^{7/20} n^{-23/240}`), using `denomErrorFactor_le_d_rpow_mul_n_rpow`. The
existential form `exists_sigmaPaper_regime_simplified_denomBound_of_simplified` is used in
`Invariance.FKMW.Sigma.Rhs.DenominatorBound` and its `cutoffPow4` variant.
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

/-- If `|𝔼_𝒢 ψ(harmonicExtension f) - 𝔼_slice ψ(f)| ≤ √(80e) C · paperRate + E/(σ/32)
+ rawCenteredDenomTerm r f C`, then the same holds with `rawCenteredDenomTerm` replaced by
`boundedCenteredDenomTerm`, for `n, d > 0`, `C > 0` and slice influences bounded by `τslice`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denomBound_core
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (p : ℝ)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    (EnBoundCentered : ℝ)
    (hbase :
      let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (EnBoundCentered / sigmaData.denom32) +
          sigmaData.rawCenteredDenomTerm r f C) :
    let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
        (EnBoundCentered / sigmaData.denom32) +
        sigmaData.boundedCenteredDenomTerm r f C := by
  dsimp at hbase ⊢
  have hτ_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  set σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
  set A : ℝ := sigmaKernelA p
  set base : ℝ := (1 / σ : ℝ) * ((1 : ℝ) / xDenOf n σ)
  set sqrtTerm : ℝ :=
    Real.sqrt (gaussianMeanP n p (fun x =>
      (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)))
  have hdenomFactor :
      (((((27 : ℝ) * A + 2) * base) / (σ / 32)) : ℝ) ≤
        (((27 : ℝ) * A + 2) *
            ((32 : ℝ) * ((d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240)))) := by
    have h := denomErrorFactor_le_d_rpow_mul_n_rpow
      (p := p) (τ := τslice) (n := n) (d := d) hn_pos hd_pos hτ_nonneg
    simpa [σ, A, base] using h
  have hmul_nonneg : 0 ≤ (C * sqrtTerm : ℝ) := by
    have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
    have hsqrt_nonneg : 0 ≤ sqrtTerm := by
      simp [sqrtTerm]
    exact mul_nonneg hC_nonneg hsqrt_nonneg
  have hdenomTerm_le :
      (C * sqrtTerm) * ((((27 : ℝ) * A + 2) * base) / (σ / 32)) ≤
        (C * sqrtTerm) *
          (((27 : ℝ) * A + 2) *
            ((32 : ℝ) * ((d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240)))) := by
    exact mul_le_mul_of_nonneg_left hdenomFactor hmul_nonneg
  have hRHS :
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (EnBoundCentered / (σ / 32)) +
          ((C * sqrtTerm) * ((((27 : ℝ) * A + 2) * base) / (σ / 32))) ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (EnBoundCentered / (σ / 32)) +
          ((C * sqrtTerm) *
            (((27 : ℝ) * A + 2) *
              ((32 : ℝ) * ((d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240))))) := by
    have := add_le_add_left
      (add_le_add_left hdenomTerm_le (EnBoundCentered / (σ / 32)))
      ((Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d)
    simpa [add_assoc, mul_assoc, mul_left_comm, mul_comm] using this
  have hbound' :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (EnBoundCentered / (σ / 32)) +
          ((C * sqrtTerm) * ((((27 : ℝ) * A + 2) * base) / (σ / 32))) := by
    -- The two sides agree up to an elided instance argument that the closing `exact` of `simpa`
    -- rejects, so both sides are simplified and the goal is closed with `exact`.
    simp only [σ, A, base, sqrtTerm, sigmaPaperData, SigmaPaperData.denomBase,
      SigmaPaperData.kernelA, SigmaPaperData.sigma, sigmaKernelA, berryEsseenKernelConst,
       SigmaPaperData.rawCenteredDenomTerm,
      SigmaPaperData.centeredMomentTerm, SigmaPaperData.denomRawFactor,
      SigmaPaperData.denom32, sigmaCenteredMomentTerm, gaussianCenteredSecondMoment,
      add_assoc,  add_comm,
      mul_assoc, mul_left_comm, mul_comm] at hbase ⊢
    exact hbase
  have hfinal :
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (EnBoundCentered / (σ / 32)) +
          ((C * sqrtTerm) *
            (((27 : ℝ) * A + 2) *
              ((32 : ℝ) * ((d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240))))) :=
    le_trans hbound' hRHS
  simp only [σ, A, sqrtTerm, sigmaPaperData, SigmaPaperData.boundedCenteredDenomTerm,
    SigmaPaperData.kernelA,
    SigmaPaperData.centeredMomentTerm, SigmaPaperData.denomBoundFactor,
    SigmaPaperData.denomBoundScale,
    sigmaKernelA, berryEsseenKernelConst,
    sigmaCenteredMomentTerm, gaussianCenteredSecondMoment,
    add_assoc,  add_comm, mul_assoc, mul_left_comm, mul_comm] at hfinal ⊢
  exact hfinal

/-- Existential form of
`abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denomBound_core`: the bound
with `boundedCenteredDenomTerm` holds for some `En` equal to the given `EnDef`. -/
lemma exists_sigmaPaper_regime_simplified_denomBound_of_base
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (p : ℝ)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    (EnDef EnBoundCentered : ℝ)
    (hEn : EnBoundCentered = EnDef)
    (hbase :
      let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (EnBoundCentered / sigmaData.denom32) +
          sigmaData.rawCenteredDenomTerm r f C) :
    ∃ En : ℝ,
      En = EnDef ∧
      let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / sigmaData.denom32) +
          sigmaData.boundedCenteredDenomTerm r f C := by
  refine ⟨EnBoundCentered, hEn, ?_⟩
  exact
    abs_gaussianMeanP_sub_sliceAvg_le_of_sigmaPaper_of_regime_simplified_denomBound_core
      (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
      (f := f) (d := d)
      (p := p)
      (ψ := ψ) (C := C) (hC_pos := hC_pos)
      (τslice := τslice) (h_low_influence := h_low_influence)
      (hd_pos := hd_pos)
      (EnBoundCentered := EnBoundCentered)
      hbase

/-- The same statement as `exists_sigmaPaper_regime_simplified_denomBound_of_base`. -/
lemma exists_sigmaPaper_regime_simplified_denomBound_of_simplified
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ)
    (p : ℝ)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_pos : 0 < C)
    (τslice : ℝ)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hd_pos : 0 < d)
    (EnDef EnBoundCentered : ℝ)
    (hEn : EnBoundCentered = EnDef)
    (hbase :
      let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (EnBoundCentered / sigmaData.denom32) +
          sigmaData.rawCenteredDenomTerm r f C) :
    ∃ En : ℝ,
      En = EnDef ∧
      let sigmaData : SigmaPaperData := sigmaPaperData p d τslice n
      |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
          sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| ≤
        (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
          (En / sigmaData.denom32) +
          sigmaData.boundedCenteredDenomTerm r f C := by
  exact exists_sigmaPaper_regime_simplified_denomBound_of_base
    (n := n) (r := r) (hrn := hrn) (hn_pos := hn_pos)
    (f := f) (d := d)
    (p := p)
    (ψ := ψ) (C := C) (hC_pos := hC_pos)
    (τslice := τslice) (h_low_influence := h_low_influence)
    (hd_pos := hd_pos)
    (EnDef := EnDef) (EnBoundCentered := EnBoundCentered) hEn hbase

end

end

end

end Invariance.FKMW
