import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Sigma.Rhs.SimplifyCore
import Invariance.FKMW.SmoothError.BudgetFacts

/-!
# The degenerate case `b = 0`

Here `b = C² (𝔼_𝒢[F²] + 𝔼_{μ_p}[F²])` is the second-moment term of the smooth error bound
(`smoothErrorBudget`), where `F` is the harmonic extension of the centered function `f - avg f`.
If `b = 0`, then `f - avg f = 0`, so `f` is constant and the Gaussian and slice expectations of
`ψ ∘ f` coincide: the left-hand side of the invariance inequality is `0`
(`abs_gaussianMeanP_sub_sliceAvg_eq_zero_of_smoothErrorBudget_value_eq_zero`). The right-hand side
of the bound with the paper's `σ` is nonnegative when `b = 0`
(`paperSigma_cutoffPow4_rhs_nonneg_of_b0`).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Probability Slice

open CubeGaussian

lemma secondMoment_sum_eq_zero_of_budget_eq_zero
    {C E2g E2c : ℝ}
    (hC_pos : 0 < C)
    (hb0 : (((⟨C, le_of_lt hC_pos⟩ : NNReal) : ℝ) ^ (2 : ℕ)) * (E2g + E2c) = 0) :
    E2g + E2c = 0 := by
  have hC_ne : ((⟨C, le_of_lt hC_pos⟩ : NNReal) : ℝ) ^ (2 : ℕ) ≠ 0 := by
    have : (0 : ℝ) < (((⟨C, le_of_lt hC_pos⟩ : NNReal) : ℝ) ^ (2 : ℕ)) := by
      have hpos : (0 : ℝ) < ((⟨C, le_of_lt hC_pos⟩ : NNReal) : ℝ) := by
        simpa using hC_pos
      positivity
    exact ne_of_gt this
  exact (mul_eq_zero.mp hb0).resolve_left hC_ne

lemma cubeMeanP_harmonicExtensionBool_sq_eq_zero_imp_pointwise_zero
    {n r : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (g : Slice n r → ℝ)
    (hE2c0 : cubeMeanP n p (fun x : Fin n → Bool =>
      (harmonicExtensionBool (n := n) (r := r) g x) ^ 2) = 0) :
    ∀ x : Fin n → Bool, harmonicExtensionBool (n := n) (r := r) g x = 0 := by
  intro x
  have hsum' :
      (∑ y : Fin n → Bool,
            (harmonicExtensionBool (n := n) (r := r) g y) ^ 2 *
              ∏ i : Fin n, if y i then p else (1 - p)) = 0 := by
    simpa [cubeMeanP] using hE2c0
  have hnonneg :
      ∀ y : Fin n → Bool,
        0 ≤
          (harmonicExtensionBool (n := n) (r := r) g y) ^ 2 *
            ∏ i : Fin n, if y i then p else (1 - p) := by
    intro y
    refine mul_nonneg (sq_nonneg _) ?_
    refine Finset.prod_nonneg ?_
    intro i _hi
    split_ifs with hi
    · exact le_of_lt hp_pos
    · exact le_of_lt (sub_pos.mpr hp_lt_one)
  have hterm0 :
      ∀ y : Fin n → Bool,
        (harmonicExtensionBool (n := n) (r := r) g y) ^ 2 *
            (∏ i : Fin n, if y i then p else (1 - p)) = 0 := by
    have hzero :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => hnonneg y)).1 (by simpa using hsum')
    intro y
    exact hzero y (by simp)
  have hw_pos :
      0 < (∏ i : Fin n, if x i then p else (1 - p)) := by
    refine Finset.prod_pos ?_
    intro i _hi
    split_ifs with hi
    · exact hp_pos
    · exact sub_pos.mpr hp_lt_one
  have hw_ne : (∏ i : Fin n, if x i then p else (1 - p)) ≠ 0 := ne_of_gt hw_pos
  have hsq : (harmonicExtensionBool (n := n) (r := r) g x) ^ 2 = 0 := by
    have hmul0 := hterm0 x
    rcases mul_eq_zero.mp hmul0 with h | h
    · exact h
    · exact (hw_ne h).elim
  exact sq_eq_zero_iff.mp hsq

lemma centered_eq_zero_of_harmonicExtensionBool_centered_eq_zero
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (hheb0 : ∀ x : Fin n → Bool,
      harmonicExtensionBool (n := n) (r := r) (fun S => f S - avg f) x = 0) :
    (fun S : Slice n r => f S - avg f) = 0 := by
  funext S
  simpa [harmonicExtensionBool_sliceToBool_eq] using (hheb0 (sliceToBool S))

/-- If `f` is constant (its centered version vanishes), the Gaussian expectation of
`ψ ∘ harmonicExtension f` equals the slice average of `ψ ∘ f`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_eq_zero_of_centered_eq_zero
    {n r : ℕ}
    (hrn : r ≤ n)
    (f : Slice n r → ℝ)
    (p : ℝ)
    (ψ : ℝ → ℝ)
    (hf0 : (fun S : Slice n r => f S - avg f) = 0) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| = 0 := by
  have hf_const : f = fun _S : Slice n r => avg f := by
    funext S
    have hf0S : (fun S : Slice n r => f S - avg f) S = 0 := by
      simpa using congrFun hf0 S
    exact sub_eq_zero.mp hf0S
  have hHE :
      harmonicExtension (n := n) (r := r) f = fun _x => avg f := by
    set c : ℝ := avg f
    have hf_const_c : f = fun _S : Slice n r => c := by
      simpa [c] using hf_const
    have : harmonicExtension (n := n) (r := r) f = fun _x => c := by
      rw [hf_const_c]
      simpa using (harmonicExtension_const (n := n) (r := r) (hrn := hrn) c)
    simpa [c] using this
  have hHEb :
      harmonicExtensionBool (n := n) (r := r) f = fun _x => avg f := by
    funext x
    simp [harmonicExtensionBool, hHE]
  have hgauss : gaussianMeanP n p (fun _x : Fin n → ℝ => ψ (avg f)) = ψ (avg f) := by
    unfold gaussianMeanP
    change _root_.gaussianMean n (fun _z : Fin n → ℝ => ψ (avg f)) = ψ (avg f)
    unfold _root_.gaussianMean
    simp
  have hslice :
      sliceAvgBool n r (fun _x : Fin n → Bool => ψ (avg f)) = ψ (avg f) :=
    SliceCutoffMixture.sliceAvgBool_const (n := n) (k := r) (c := ψ (avg f)) hrn
  simp [hHE, hHEb, hgauss, hslice]

lemma paperRate_nonneg
    {p τ : ℝ} {n d : ℕ}
    (hτ_nonneg : 0 ≤ τ) :
    0 ≤ paperRate p τ n d := by
  dsimp [paperRate]
  have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p :=
    le_trans (by norm_num : (0 : ℝ) ≤ 1) (one_le_replaceOnK (p0 := p))
  have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hρr : 0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := Real.rpow_nonneg hρ_nonneg _
  have hτr : 0 ≤ τ ^ ((1 : ℝ) / 30) := Real.rpow_nonneg hτ_nonneg _
  have hnr : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 60) := Real.rpow_nonneg hn_nonneg _
  have hdr : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 10) := Real.rpow_nonneg hd_nonneg _
  exact mul_nonneg (mul_nonneg hρr (add_nonneg hτr hnr)) hdr

lemma paperSigma_cutoffPow4_boundedConstantDenomTerm_nonneg
    (sigmaData : SigmaPaperData) {C : ℝ}
    (hC_nonneg : 0 ≤ C) :
    0 ≤ sigmaData.boundedConstantDenomTerm C := by
  let Aterm : ℝ := sigmaData.kernelA
  have hAterm_nonneg : 0 ≤ Aterm := by
    simpa [Aterm, SigmaPaperData.kernelA] using sigmaKernelA_nonneg sigmaData.p
  have hn_nonneg : 0 ≤ (sigmaData.n : ℝ) := by exact_mod_cast (Nat.zero_le sigmaData.n)
  have hd_nonneg : 0 ≤ (sigmaData.d : ℝ) := by exact_mod_cast (Nat.zero_le sigmaData.d)
  have hpow1 : 0 ≤ (sigmaData.d : ℝ) ^ ((7 : ℝ) / 20) := Real.rpow_nonneg hd_nonneg _
  have hpow2 : 0 ≤ (sigmaData.n : ℝ) ^ (-(23 : ℝ) / 240) := Real.rpow_nonneg hn_nonneg _
  have hprod_nonneg :
      0 ≤ (sigmaData.d : ℝ) ^ ((7 : ℝ) / 20) *
        (sigmaData.n : ℝ) ^ (-(23 : ℝ) / 240) :=
    mul_nonneg hpow1 hpow2
  have h32_nonneg :
      0 ≤ (32 : ℝ) *
        ((sigmaData.d : ℝ) ^ ((7 : ℝ) / 20) *
          (sigmaData.n : ℝ) ^ (-(23 : ℝ) / 240)) := by
    exact mul_nonneg (by norm_num) hprod_nonneg
  have h27A2_nonneg : 0 ≤ (27 : ℝ) * Aterm + 2 := by positivity
  have hinner_nonneg :
      0 ≤ ((27 : ℝ) * Aterm + 2) *
          ((32 : ℝ) *
            ((sigmaData.d : ℝ) ^ ((7 : ℝ) / 20) *
              (sigmaData.n : ℝ) ^ (-(23 : ℝ) / 240))) :=
    mul_nonneg h27A2_nonneg h32_nonneg
  have hC2_nonneg : 0 ≤ C * (2 : ℝ) := by
    positivity
  simpa [Aterm, SigmaPaperData.boundedConstantDenomTerm, SigmaPaperData.denomBoundFactor,
    SigmaPaperData.denomBoundScale] using mul_nonneg hC2_nonneg hinner_nonneg

lemma abs_gaussianMeanP_sub_sliceAvg_eq_zero_of_cutoffPow4_b0
    {n r : ℕ}
    (hrn : r ≤ n)
    (f : Slice n r → ℝ)
    (p : ℝ)
    (ψ : ℝ → ℝ)
    (C : ℝ) (hC_pos : 0 < C)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hb0 :
      (((⟨C, le_of_lt hC_pos⟩ : NNReal) : ℝ) ^ (2 : ℕ)) *
        (Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            (harmonicExtension (n := n) (r := r) (fun S => f S - avg f)
              (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
          cubeMeanP n p (fun x : Fin n → Bool =>
            (harmonicExtensionBool (n := n) (r := r) (fun S => f S - avg f) x) ^ 2)) = 0) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| = 0 := by
  let f0 : Slice n r → ℝ := fun S => f S - avg f
  let E2g : ℝ :=
    Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
      (harmonicExtension (n := n) (r := r) f0 (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ))
  let E2c : ℝ :=
    cubeMeanP n p (fun x : Fin n → Bool => (harmonicExtensionBool (n := n) (r := r) f0 x) ^ 2)
  have hsum0 : E2g + E2c = 0 := by
    simpa [f0, E2g, E2c] using secondMoment_sum_eq_zero_of_budget_eq_zero hC_pos hb0
  have hE2c_nonneg : 0 ≤ E2c := by
    unfold E2c cubeMeanP
    refine Finset.sum_nonneg ?_
    intro x _hx
    exact mul_nonneg (sq_nonneg _) (cubeWeight_nonneg n p hp_pos hp_lt_one x)
  have hE2g_nonneg : 0 ≤ E2g := by
    simp [E2g, Gaussian.gaussianMean]
    exact MeasureTheory.integral_nonneg (fun _z => sq_nonneg _)
  have hE2c0 : E2c = 0 := by linarith
  have hheb0 : ∀ x : Fin n → Bool, harmonicExtensionBool (n := n) (r := r) f0 x = 0 := by
    simpa [E2c] using
      (cubeMeanP_harmonicExtensionBool_sq_eq_zero_imp_pointwise_zero
        (n := n) (r := r) (p := p) hp_pos hp_lt_one f0 hE2c0)
  have hf0 : f0 = 0 := by
    simpa [f0] using
      (centered_eq_zero_of_harmonicExtensionBool_centered_eq_zero
        (n := n) (r := r) f hheb0)
  exact abs_gaussianMeanP_sub_sliceAvg_eq_zero_of_centered_eq_zero
    (n := n) (r := r) hrn f p ψ (by simpa [f0] using hf0)

/-- If the second-moment term `(smoothErrorBudget n r p C f).value` vanishes, then the Gaussian
expectation of `ψ ∘ harmonicExtension f` equals the slice average of `ψ ∘ f`. -/
lemma abs_gaussianMeanP_sub_sliceAvg_eq_zero_of_smoothErrorBudget_value_eq_zero
    {n r : ℕ}
    (hrn : r ≤ n)
    (f : Slice n r → ℝ)
    (p : ℝ)
    (ψ : ℝ → ℝ)
    (C : ℝ) (hC_pos : 0 < C)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hb0 : (smoothErrorBudget n r p C f).value = 0) :
    |gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) -
        sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x))| = 0 := by
  have hb0raw :
      (((⟨C, le_of_lt hC_pos⟩ : NNReal) : ℝ) ^ (2 : ℕ)) *
        (Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
            (harmonicExtension (n := n) (r := r) (fun S => f S - avg f)
              (fun i => Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) +
          cubeMeanP n p (fun x : Fin n → Bool =>
            (harmonicExtensionBool (n := n) (r := r) (fun S => f S - avg f) x) ^ 2)) = 0 := by
    simpa [smoothErrorBudget, SmoothErrorBudget.value, SmoothErrorBudget.gaussianSecondMoment,
      SmoothErrorBudget.cubeSecondMoment, SmoothErrorBudget.centered_def] using hb0
  exact abs_gaussianMeanP_sub_sliceAvg_eq_zero_of_cutoffPow4_b0
    (n := n) (r := r) hrn f p ψ C hC_pos hp_pos hp_lt_one hb0raw

/-- When `b = 0`, the right-hand side
`√(80e) C · paperRate + Cσ/2 + (if b = 0 then 0 else smoothTerm) + boundedConstantDenomTerm C`
of the invariance bound with the paper's `σ` is nonnegative. -/
lemma paperSigma_cutoffPow4_rhs_nonneg_of_b0
    {n r d : ℕ}
    (hn_pos : 0 < n)
    (hrn : r ≤ n)
    (f : Slice n r → ℝ)
    (sigmaData : SigmaPaperData)
    (p τslice C b smoothTerm : ℝ)
    (hC_pos : 0 < C)
    (h_low_influence : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τslice)
    (hσ_pos : 0 < sigmaData.sigma)
    (hb0 : b = 0) :
    0 ≤
      (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d +
        (C * sigmaData.sigma) / 2 + (if b = 0 then 0 else smoothTerm) +
        sigmaData.boundedConstantDenomTerm C := by
  have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
  have hτ_nonneg : 0 ≤ τslice :=
    tauSlice_nonneg_of_uniform_le (n := n) (r := r) hn_pos hrn f τslice h_low_influence
  have hpaper_nonneg : 0 ≤ paperRate p τslice n d :=
    paperRate_nonneg (p := p) (τ := τslice) (n := n) (d := d) hτ_nonneg
  have hD_nonneg : 0 ≤ sigmaData.boundedConstantDenomTerm C :=
    paperSigma_cutoffPow4_boundedConstantDenomTerm_nonneg sigmaData hC_nonneg
  have hterm1 : 0 ≤ (Real.sqrt (80 * Real.exp 1) * C) * paperRate p τslice n d := by
    have hsq : 0 ≤ Real.sqrt (80 * Real.exp 1) := Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg hsq hC_nonneg) hpaper_nonneg
  have hterm2 : 0 ≤ (C * sigmaData.sigma) / 2 := by positivity
  have hterm3 : 0 ≤ (if b = 0 then 0 else smoothTerm) := by
    simp [hb0]
  exact add_nonneg (add_nonneg (add_nonneg hterm1 hterm2) hterm3) hD_nonneg

end

end

end

end Invariance.FKMW
