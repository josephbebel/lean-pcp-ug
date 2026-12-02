import Invariance.FKMW.SmoothError.AssembleHelpers
import Invariance.FKMW.SmoothError.Budget
import Invariance.FKMW.SmoothError.Main.T1Bound
import Invariance.FKMW.SmoothError.Main.T2Bound
import Invariance.FKMW.SmoothError.Main.T3Bound
import Invariance.FKMW.SmoothError.Main.T4Bound
import Invariance.FKMW.SmoothError.SplitTermBoundsK120
import Invariance.FKMW.SmoothError.Main.T1CoreK120
import Invariance.FKMW.SmoothError.Main.T3CoreK120

/-!
# The four-term split of the main smooth-error term is `O_p(δ)` (`K = 120`)

`enSmoothMain_split_pref_mul_over_sigmaPaper_le_const_mul_delta_K120`: at
`σ = sigmaPaper p d τslice n`, under `τslice ≤ Ip^{-d} δ^120` and `Ip^d / δ^120 ≤ n`, the
four-term split `√(enSmoothMainPref p) · (√T₁/σ + √T₂/σ + √T₃/σ + √T₄/σ)` is at most
`enSmoothMainSplitPaperBoundMain p δ`, which is linear in `δ`. The file also gives the closed
form of the split sum (`sqrt_enSmoothMain_split_over_sigma_eq`) and the `T₁` and `T₃` bounds
with the prefactor `√(enSmoothMainPref p)` and the kernel constants attached.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

open CubeGaussian LipschitzSmoothApprox1D

/-- The closed form of `√pref · (√T₁/σ + √T₂/σ + √T₃/σ + √T₄/σ)` for `n > 0` and `σ > 0`,
obtained from the closed forms of each `√Tᵢ/σ`. -/
lemma sqrt_enSmoothMain_split_over_sigma_eq
    {n : ℕ} {p τ σ : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hσ_pos : 0 < σ) :
    Real.sqrt (enSmoothMainPref p) *
        (Real.sqrt (enSmoothMainT1 p τ σ d) / σ +
          Real.sqrt (enSmoothMainT2 n p σ d) / σ +
          Real.sqrt (enSmoothMainT3 n p σ d) / σ +
          Real.sqrt (enSmoothMainT4 n σ) / σ)
      =
    Real.sqrt (enSmoothMainPref p) * (
        (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
              (σ⁻¹ ^ (4 : ℕ)) * Real.sqrt (magTerm p τ d) +
          (Real.sqrt
                ((3 : ℝ) *
                  (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
                    (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)))) *
              (σ⁻¹ ^ (5 : ℕ)) *
              Real.sqrt (1 / Real.sqrt (n : ℝ)) *
              Real.sqrt (magTerm_twoThird p d) +
            (Real.sqrt
                  ((3 : ℝ) *
                    (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                      (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)))) *
                (σ⁻¹ ^ (6 : ℕ)) *
                (1 / Real.sqrt (n : ℝ)) *
                Real.sqrt (magTerm_oneThird n p d) +
              (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
                (σ⁻¹ ^ (7 : ℕ)) * Real.sqrt (1 / Real.sqrt (n : ℝ))) := by
  rw [sqrt_enSmoothMainT1_over_sigma_eq (p := p) (τ := τ) (σ := σ) (d := d) hσ_pos]
  rw [sqrt_enSmoothMainT2_over_sigma_eq (n := n) (p := p) (σ := σ) (d := d) hn_pos hσ_pos]
  rw [sqrt_enSmoothMainT3_over_sigma_eq (n := n) (p := p) (σ := σ) (d := d) hn_pos hσ_pos]
  rw [sqrt_enSmoothMainT4_over_sigma_eq (n := n) (σ := σ) hn_pos hσ_pos]

/-- The `T₃` part of the split sum, with its prefactor and kernel constant, is at most that
constant times `√(10/(p(1-p))) · δ` when `Ip^d / δ^120 ≤ n`. -/
lemma enSmoothMainT3_pref_mul_over_sigmaPaper_le_const_mul_delta_K120
    {n : ℕ} {p τslice δ Ip : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτslice_nonneg : 0 ≤ τslice)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
    Real.sqrt (enSmoothMainPref p) *
        ((Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                  (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)))) *
            (σ⁻¹ ^ (6 : ℕ)) *
            (1 / Real.sqrt (n : ℝ)) *
            Real.sqrt (magTerm_oneThird n p d))
      ≤
    (Real.sqrt (enSmoothMainPref p) *
          (Real.sqrt
              ((3 : ℝ) *
                (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
                  (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)))) *
        Real.sqrt (10 / (p * (1 - p)))) * δ := by
  intro σ
  have hcore :
      (σ⁻¹ : ℝ) ^ (6 : ℕ) * (1 / Real.sqrt (n : ℝ)) * Real.sqrt (magTerm_oneThird n p d) ≤
        Real.sqrt (10 / (p * (1 - p))) * δ := by
    simpa [σ] using
      (enSmoothMainT3_over_sigmaPaper_core_le_const_mul_delta_K120
        (n := n) (p := p) (τslice := τslice) (δ := δ) (Ip := Ip) (d := d)
        hn_pos hd_pos hp_pos hp_lt_one hτslice_nonneg hδ_pos hδ_le_one hIp_ge_one hIp_big hn_paper)
  have hker_nonneg :
      0 ≤
        Real.sqrt
          ((3 : ℝ) *
            (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
              (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|))) := by
    positivity
  have hpref_nonneg : 0 ≤ Real.sqrt (enSmoothMainPref p) := by positivity
  have hmul1 := mul_le_mul_of_nonneg_left hcore hker_nonneg
  have hmul2 := mul_le_mul_of_nonneg_left hmul1 hpref_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmul2

/-- The `T₁` part of the split sum, with its prefactor and kernel constant, is at most that
constant times `√(10/(p(1-p))) · ((20/(p(1-p)))^{1/4} + (40/(p(1-p)))^{1/4}) · δ` in the
`δ`-regime. -/
lemma enSmoothMainT1_pref_mul_over_sigmaPaper_le_const_mul_delta_K120
    {n : ℕ} {p τslice δ Ip : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτslice_nonneg : 0 ≤ τslice)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hτ_paper : τslice ≤ Ip ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
    let τcube : ℝ := τcubeCCC2016 n p d τslice
    Real.sqrt (enSmoothMainPref p) *
        ((Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
              (σ⁻¹ ^ (4 : ℕ)) * Real.sqrt (magTerm p τcube d))
      ≤
    (Real.sqrt (enSmoothMainPref p) *
        (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
        (Real.sqrt (10 / (p * (1 - p)))) *
          (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) + ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)))) * δ := by
  intro σ τcube
  have hcore :
      (σ⁻¹ : ℝ) ^ (4 : ℕ) * Real.sqrt (magTerm p τcube d) ≤
        Real.sqrt (10 / (p * (1 - p))) *
          (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) + (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) := by
    simpa [σ, τcube] using
      (enSmoothMainT1_over_sigmaPaper_core_le_const_mul_delta_K120
        (n := n) (p := p) (τslice := τslice) (δ := δ) (Ip := Ip) (d := d)
        hn_pos hd_pos hp_pos hp_lt_one hτslice_nonneg hn_large hδ_pos hδ_le_one hIp_ge_one hIp_big hτ_paper hn_paper)
  have hpref_nonneg : 0 ≤ Real.sqrt (enSmoothMainPref p) := by positivity
  have hker_nonneg :
      0 ≤ Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)) := by
    positivity
  have hmul :=
    mul_le_mul_of_nonneg_left hcore (by positivity : 0 ≤ Real.sqrt (enSmoothMainPref p) *
      Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|)))
  simpa [mul_assoc, mul_left_comm, mul_comm] using hmul

/-- In the `δ`-regime `τslice ≤ Ip^{-d} δ^120`, `Ip^d / δ^120 ≤ n` (with `0 < δ ≤ 1`, `Ip ≥ 1`,
`2 ρ_p^{1/5} ≤ Ip^{1/60}`, `n ≥ d²/(p(1-p))`, `d ≥ 1`), the four-term split at
`σ = sigmaPaper p d τslice n` and `τcube = τcubeCCC2016 n p d τslice` is at most
`enSmoothMainSplitPaperBoundMain p δ`. -/
lemma enSmoothMain_split_pref_mul_over_sigmaPaper_le_const_mul_delta_K120
    {n : ℕ} {p τslice δ Ip : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτslice_nonneg : 0 ≤ τslice)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hτ_paper : τslice ≤ Ip ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
    let τcube : ℝ := τcubeCCC2016 n p d τslice
    Real.sqrt (enSmoothMainPref p) *
        (Real.sqrt (enSmoothMainT1 p τcube σ d) / σ +
          Real.sqrt (enSmoothMainT2 n p σ d) / σ +
          Real.sqrt (enSmoothMainT3 n p σ d) / σ +
          Real.sqrt (enSmoothMainT4 n σ) / σ)
      ≤
    enSmoothMainSplitPaperBoundMain p δ := by
  intro σ τcube
  have hσ_pos : 0 < σ := by
    simpa [σ] using
      (Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τslice) (n := n) (d := d) hn_pos hd_pos hτslice_nonneg)
  have hrew :=
    sqrt_enSmoothMain_split_over_sigma_eq (n := n) (p := p) (τ := τcube) (σ := σ) (d := d) hn_pos hσ_pos
  have hT1 :=
    enSmoothMainT1_pref_mul_over_sigmaPaper_le_const_mul_delta_K120 (n := n) (p := p) (τslice := τslice)
      (δ := δ) (Ip := Ip) (d := d)
      hn_pos hd_pos hp_pos hp_lt_one hτslice_nonneg hn_large hδ_pos hδ_le_one hIp_ge_one hIp_big hτ_paper hn_paper
  have hT2 :=
    enSmoothMainT2_pref_mul_over_sigmaPaper_le_const_mul_delta_K120 (n := n) (p := p) (τslice := τslice)
      (δ := δ) (Ip := Ip) (d := d)
      hn_pos hd_pos hp_pos hp_lt_one hτslice_nonneg hδ_pos hδ_le_one hIp_ge_one hIp_big hn_paper
  have hT3 :=
    enSmoothMainT3_pref_mul_over_sigmaPaper_le_const_mul_delta_K120 (n := n) (p := p) (τslice := τslice)
      (δ := δ) (Ip := Ip) (d := d)
      hn_pos hd_pos hp_pos hp_lt_one hτslice_nonneg hδ_pos hδ_le_one hIp_ge_one hIp_big hn_paper
  have hT4 :=
    enSmoothMainT4_pref_mul_over_sigmaPaper_le_const_mul_delta_K120 (n := n) (p := p) (τslice := τslice)
      (δ := δ) (Ip := Ip) (d := d)
      hn_pos hd_pos hτslice_nonneg hδ_pos hδ_le_one hIp_ge_one hIp_big hn_paper
  rw [hrew]
  set pref : ℝ := Real.sqrt (enSmoothMainPref p)
  set a1 : ℝ :=
    (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
      (σ⁻¹ ^ (4 : ℕ)) * Real.sqrt (magTerm p τcube d)
  set a2 : ℝ :=
    (Real.sqrt
          ((3 : ℝ) *
            (((130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)) *
              (130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)))) *
        (σ⁻¹ ^ (5 : ℕ)) *
        Real.sqrt (1 / Real.sqrt (n : ℝ)) *
        Real.sqrt (magTerm_twoThird p d)
  set a3 : ℝ :=
    (Real.sqrt
          ((3 : ℝ) *
            (((130 : ℝ) * (∫ t : ℝ, |deriv (mollifierKernel 0) t|)) *
              (130 : ℝ) ^ (2 : ℕ) * (∫ t : ℝ, |iteratedDeriv 2 (mollifierKernel 0) t|)))) *
        (σ⁻¹ ^ (6 : ℕ)) *
        (1 / Real.sqrt (n : ℝ)) *
        Real.sqrt (magTerm_oneThird n p d)
  set a4 : ℝ :=
    (Real.sqrt ((130 : ℝ) ^ (3 : ℕ) * (∫ t : ℝ, |iteratedDeriv 3 (mollifierKernel 0) t|))) *
      (σ⁻¹ ^ (7 : ℕ)) * Real.sqrt (1 / Real.sqrt (n : ℝ))
  simpa [pref, a1, a2, a3, a4, enSmoothMainSplitPaperBoundMain,
    mul_assoc, mul_left_comm, mul_comm, add_assoc] using
    (pref_mul_four_sum_le hT1 hT2 hT3 hT4)

end
end

end

end Invariance.FKMW
