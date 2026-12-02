import Invariance.FKMW.SmoothError.Arithmetic
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Helpers.ExponentArith
import Invariance.FKMW.Regime.DeltaPowers
import Invariance.FKMW.Regime.DeltaPowersK120
import Invariance.FKMW.SmoothError.RpowAbsorption
import Invariance.FKMW.SmoothError.SplitTermBoundsK120

/-!
# The `T₃` summand is `O_p(δ)` in the `δ`-regime (`K = 120`)

`enSmoothMainT3_over_sigmaPaper_core_le_const_mul_delta_K120`: if `Ip^d / δ^120 ≤ n`, the
`σ`- and `n`-dependent part `σ⁻⁶ · n^{-1/2} · √(magTerm_oneThird n p d)` of `√T₃/σ`, with
`σ = sigmaPaper p d τslice n`, is at most `√(10/(p(1-p))) · δ`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

open CubeGaussian LipschitzSmoothApprox1D

/-- If `Ip^d / δ^120 ≤ n` (with `0 < δ ≤ 1`, `Ip ≥ 1`, `2 ρ_p^{1/5} ≤ Ip^{1/60}`, `d ≥ 1`), then at
`σ = sigmaPaper p d τslice n`:
`σ⁻⁶ · (1/√n) · √(magTerm_oneThird n p d) ≤ √(10/(p(1-p))) · δ`. -/
lemma enSmoothMainT3_over_sigmaPaper_core_le_const_mul_delta_K120
    {n : ℕ} {p τslice δ Ip : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτslice_nonneg : 0 ≤ τslice)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    let σ : ℝ := Invariance.FKMW.sigmaPaper p d τslice n
    (σ⁻¹ : ℝ) ^ (6 : ℕ) * (1 / Real.sqrt (n : ℝ)) * Real.sqrt (magTerm_oneThird n p d) ≤
      Real.sqrt (10 / (p * (1 - p))) * δ := by
  intro σ
  have hσ_pos : 0 < σ := by
    simpa [σ] using
      (Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τslice) (n := n) (d := d) hn_pos hd_pos hτslice_nonneg)
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
  have hρ_ge_one : (1 : ℝ) ≤ replaceOnK p := one_le_replaceOnK (p0 := p)
  have hρ_nonneg : 0 ≤ replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hp1p_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp1p_pos
  have hconst_nonneg : 0 ≤ (10 / (p * (1 - p)) : ℝ) := by
    exact div_nonneg (by norm_num) hp1p_nonneg
  have hconst_ge_one : (1 : ℝ) ≤ (10 / (p * (1 - p)) : ℝ) :=
    one_le_ten_div_p_mul_one_sub_p hp_pos hp_lt_one
  have hIp_rpow_ge_two : (2 : ℝ) ≤ Ip ^ ((1 : ℝ) / 60) :=
    two_le_Ip_rpow_one_sixtieth_of_hIp_big hIp_big
  have hmag :
      Real.sqrt (magTerm_oneThird n p d) =
        (replaceOnK p) ^ ((d : ℝ) / 6) *
          Real.sqrt (Real.sqrt (n : ℝ)) *
          Real.sqrt (Real.sqrt (enSmoothT p d)) := by
    simpa using (sqrt_magTerm_oneThird_eq (n := n) (p := p) (d := d) hp_pos hp_lt_one)
  have hInv :
      (1 : ℝ) / σ ≤
        (d : ℝ) ^ ((1 : ℝ) / 5) *
          ((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
          (n : ℝ) ^ ((1 : ℝ) / 60) := by
    simpa [σ] using
      (inv_sigmaPaper_le_replaceOnK_inv_mul_d_rpow_mul_n_rpow (p := p) (τ := τslice) (n := n) (d := d)
        hn_pos hd_pos hτslice_nonneg)
  have hInv_nonneg : 0 ≤ (1 : ℝ) / σ := one_div_nonneg.2 (le_of_lt hσ_pos)
  have hpow6 :
      ((1 : ℝ) / σ) ^ (6 : ℕ) ≤
        ((d : ℝ) ^ ((1 : ℝ) / 5) *
            ((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
            (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (6 : ℕ) := by
    exact pow_le_pow_left₀ hInv_nonneg hInv 6
  have hσinv6 :
      (σ⁻¹ : ℝ) ^ (6 : ℕ) ≤
        ((d : ℝ) ^ ((1 : ℝ) / 5) *
            ((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
            (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (6 : ℕ) := by
    simpa [one_div] using hpow6
  have hn_rpow' :
      (n : ℝ) ^ (-(3 : ℝ) / 20) ≤ δ ^ (18 : ℝ) * Ip ^ (-((d : ℝ) * ((3 : ℝ) / 20))) := by
    exact paperRegimeNRpowNegLe_three_twentieths_K120 hδ_pos hIp_ge_one hn_paper
  have hsqrt_sqrtT :
      Real.sqrt (Real.sqrt (enSmoothT p d)) ≤
        (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (10 / (p * (1 - p))) := by
    have hT_nonneg : 0 ≤ enSmoothT p d := enSmoothT_nonneg (p := p) (d := d) hp_pos hp_lt_one
    have hT_eq : enSmoothT p d = (d : ℝ) * (10 / (p * (1 - p))) := by
      dsimp [enSmoothT]
      ring_nf
    calc
      Real.sqrt (Real.sqrt (enSmoothT p d)) = (enSmoothT p d) ^ ((4 : ℝ)⁻¹) := by
        simpa using (sqrt_sqrt_eq_rpow_quarter (x := enSmoothT p d) hT_nonneg)
      _ = ((d : ℝ) * (10 / (p * (1 - p)))) ^ ((4 : ℝ)⁻¹) := by rw [hT_eq]
      _ = (d : ℝ) ^ ((4 : ℝ)⁻¹) * (10 / (p * (1 - p))) ^ ((4 : ℝ)⁻¹) := by
        have hd0 : 0 ≤ (d : ℝ) := hd_nonneg
        have hconst0 : 0 ≤ (10 / (p * (1 - p)) : ℝ) := hconst_nonneg
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Real.mul_rpow (x := (d : ℝ)) (y := (10 / (p * (1 - p)) : ℝ)) (z := ((4 : ℝ)⁻¹)) hd0 hconst0)
      _ ≤ (d : ℝ) ^ ((4 : ℝ)⁻¹) * (10 / (p * (1 - p))) ^ ((2 : ℝ)⁻¹) := by
        have hle : ((4 : ℝ)⁻¹) ≤ ((2 : ℝ)⁻¹) := by norm_num
        have hconst_le :
            (10 / (p * (1 - p)) : ℝ) ^ ((4 : ℝ)⁻¹) ≤ (10 / (p * (1 - p)) : ℝ) ^ ((2 : ℝ)⁻¹) :=
          Real.rpow_le_rpow_of_exponent_le hconst_ge_one hle
        have hd_nonneg' : 0 ≤ (d : ℝ) ^ ((4 : ℝ)⁻¹) := Real.rpow_nonneg hd_nonneg _
        exact mul_le_mul_of_nonneg_left hconst_le hd_nonneg'
      _ = (d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (10 / (p * (1 - p))) := by
        simp [Real.sqrt_eq_rpow, one_div]
  rw [hmag]
  have hnfac :
      (1 / Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
    have hn0 : 0 ≤ (n : ℝ) := hn_nonneg
    have h1 : (1 / Real.sqrt (n : ℝ) : ℝ) = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
      calc
        (1 / Real.sqrt (n : ℝ) : ℝ) = (Real.sqrt (n : ℝ))⁻¹ := by simp [one_div]
        _ = ((n : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by simp [Real.sqrt_eq_rpow, one_div]
        _ = (n : ℝ) ^ (-((1 : ℝ) / 2)) := by
              simpa using (Real.rpow_neg (x := (n : ℝ)) (hx := hn0) ((1 : ℝ) / 2)).symm
        _ = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
              have hexp : (-((2 : ℝ)⁻¹)) = (-(1 : ℝ) / 2) := by norm_num
              simp [one_div, hexp]
    have h2 : Real.sqrt (Real.sqrt (n : ℝ)) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
      simpa [one_div] using (sqrt_sqrt_eq_rpow_quarter (x := (n : ℝ)) hn0)
    rw [h1, h2]
    have hadd := (Real.rpow_add hn_posR (-(1 : ℝ) / 2) ((1 : ℝ) / 4)).symm
    have hexp : (-(1 : ℝ) / 2) + (4 : ℝ)⁻¹ = (-(1 : ℝ) / 4) := by norm_num
    simpa [one_div, hexp] using hadd
  have hrew :
      (σ⁻¹ : ℝ) ^ (6 : ℕ) * (1 / Real.sqrt (n : ℝ)) *
          (replaceOnK p ^ ((d : ℝ) / 6) * Real.sqrt (Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (enSmoothT p d))) =
        (σ⁻¹ : ℝ) ^ (6 : ℕ) * replaceOnK p ^ ((d : ℝ) / 6) *
          ((1 / Real.sqrt (n : ℝ)) * Real.sqrt (Real.sqrt (n : ℝ))) * Real.sqrt (Real.sqrt (enSmoothT p d)) := by
    ac_rfl
  rw [hrew, hnfac]
  have hσinv6' :
      (σ⁻¹ : ℝ) ^ (6 : ℕ) ≤
        ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (6 : ℕ) *
          (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ) *
          ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (6 : ℕ) := by
    simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hσinv6
  have hd_simp : ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (6 : ℕ) = (d : ℝ) ^ ((6 : ℝ) / 5) := by
    have hnat :
        ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (6 : ℕ) = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (6 : ℝ) := by
      simp
    calc
      ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (6 : ℕ) = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (6 : ℝ) := hnat
      _ = (d : ℝ) ^ (((1 : ℝ) / 5) * (6 : ℝ)) := by
            simp [Real.rpow_mul hd_nonneg]
      _ = (d : ℝ) ^ ((6 : ℝ) / 5) := by ring_nf
  have hn_simp : ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (6 : ℕ) = (n : ℝ) ^ ((1 : ℝ) / 10) := by
    have hnat :
        ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (6 : ℕ) = ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (6 : ℝ) := by
      simp
    calc
      ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (6 : ℕ) = ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (6 : ℝ) := hnat
      _ = (n : ℝ) ^ (((1 : ℝ) / 60) * (6 : ℝ)) := by
            simp [Real.rpow_mul hn_nonneg]
      _ = (n : ℝ) ^ ((1 : ℝ) / 10) := by norm_num
  have hn_pow :
      (n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ (-(1 : ℝ) / 4) = (n : ℝ) ^ (-(3 : ℝ) / 20) := by
    have h :=
      (Real.rpow_add hn_posR ((1 : ℝ) / 10) (-(1 : ℝ) / 4)).symm
    have hexp0 : (1 : ℝ) / 10 + (-(1 : ℝ) / 4) = (-(3 : ℝ) / 20) := by ring
    have hexp : (10 : ℝ)⁻¹ + (-(1 : ℝ) / 4) = (-(3 : ℝ) / 20) := by
      simpa [one_div] using hexp0
    simpa [one_div, hexp, mul_assoc] using h
  have hρ_simp :
      (replaceOnK p) ^ ((d : ℝ) / 6) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ) ≤ 1 := by
    have h :=
      replaceOnK_rpow_mul_inv_pow_le_one (p := p) (d := d) (m := 6)
        (a := ((1 : ℝ) / 6)) (b := ((1 : ℝ) / 5)) hd_nonneg
        (by norm_num : ((1 : ℝ) / 6) - (6 : ℝ) * ((1 : ℝ) / 5) ≤ 0)
        hρ_ge_one hρ_nonneg
    convert h using 1; ring_nf
  have hδ18 : δ ^ (18 : ℝ) ≤ δ := by
    exact delta_rpow_eighteen_le_self hδ_pos hδ_le_one
  have hd_pow_le : (d : ℝ) ^ ((29 : ℝ) / 20) ≤ (4 : ℝ) ^ d := by
    exact d_rpow_le_four_pow_of_exponent_le_two (d := d) hd_pos (by norm_num)
  have hIp_pow9 :
      (2 : ℝ) ^ (9 * d) ≤ Ip ^ (((9 : ℝ) / 60) * (d : ℝ)) := by
    exact two_pow_mul_le_Ip_rpow_mul_div_sixty_of_two_le
      (Ip := Ip) (c := 9) (d := d) hIp_nonneg hIp_rpow_ge_two
  have h4_le_2pow : (4 : ℝ) ^ d ≤ (2 : ℝ) ^ (9 * d) := by
    exact four_pow_le_two_pow_mul (c := 9) (d := d) (by decide)
  have hdIp_le_one : (d : ℝ) ^ ((29 : ℝ) / 20) * Ip ^ (-((d : ℝ) * ((3 : ℝ) / 20))) ≤ (1 : ℝ) := by
    have hraw := d_rpow_mul_Ip_rpow_neg_mul_div_sixty_le_one
      (Ip := Ip) (a := ((29 : ℝ) / 20)) (d := d) (c := 9) hIp_nonneg
      (le_trans hd_pow_le h4_le_2pow) hIp_pow9
    have hexp : -(((9 : ℝ) / 60) * (d : ℝ)) = -((d : ℝ) * ((3 : ℝ) / 20)) := by
      ring
    simpa [hexp] using hraw
  have hdn :
      (d : ℝ) ^ ((29 : ℝ) / 20) * (n : ℝ) ^ (-(3 : ℝ) / 20) ≤ δ := by
    have h := mul_le_mul_of_nonneg_left hn_rpow' (by positivity : 0 ≤ (d : ℝ) ^ ((29 : ℝ) / 20))
    calc
      (d : ℝ) ^ ((29 : ℝ) / 20) * (n : ℝ) ^ (-(3 : ℝ) / 20)
          ≤ (d : ℝ) ^ ((29 : ℝ) / 20) * (δ ^ (18 : ℝ) * Ip ^ (-(↑d * ((3 : ℝ) / 20)))) := by
            simpa [mul_assoc] using h
      _ = ((d : ℝ) ^ ((29 : ℝ) / 20) * Ip ^ (-(↑d * ((3 : ℝ) / 20)))) * δ ^ (18 : ℝ) := by
            ac_rfl
      _ ≤ (1 : ℝ) * δ ^ (18 : ℝ) := by
            exact mul_le_mul_of_nonneg_right hdIp_le_one (by positivity : 0 ≤ δ ^ (18 : ℝ))
      _ = δ ^ (18 : ℝ) := by simp
      _ ≤ δ := hδ18
  have hσ_piece :
      (σ⁻¹ : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6)
        ≤ (d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20) := by
    have hσ0 :
        (σ⁻¹ : ℝ) ^ (6 : ℕ) ≤
          (d : ℝ) ^ ((6 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have hσinv6'' := hσinv6'
      rw [hd_simp, hn_simp] at hσinv6''
      simpa [mul_assoc, mul_left_comm, mul_comm] using hσinv6''
    have hmul :=
      mul_le_mul_of_nonneg_right hσ0 (by positivity : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6))
    have hstep1 :
        (σ⁻¹ : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6)
            ≤
          (d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20) *
              ((replaceOnK p) ^ ((d : ℝ) / 6) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ)) := by
      have hmul' :
          (σ⁻¹ : ℝ) ^ (6 : ℕ) * ((n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6))
              ≤
            (d : ℝ) ^ ((6 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ) *
                (n : ℝ) ^ ((1 : ℝ) / 10) * ((n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6)) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
      have hrew :
          (d : ℝ) ^ ((6 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ) *
              (n : ℝ) ^ ((1 : ℝ) / 10) * ((n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6))
            =
          (d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20) *
              ((replaceOnK p) ^ ((d : ℝ) / 6) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ)) := by
        rw [show (d : ℝ) ^ ((6 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ) *
            (n : ℝ) ^ ((1 : ℝ) / 10) * ((n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6)) =
            (d : ℝ) ^ ((6 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ) *
              ((n : ℝ) ^ ((1 : ℝ) / 10) * (n : ℝ) ^ (-(1 : ℝ) / 4)) * (replaceOnK p) ^ ((d : ℝ) / 6) by ring]
        rw [hn_pow]
        ring
      simpa [mul_assoc, mul_left_comm, mul_comm] using hmul'.trans_eq hrew
    have hdrop :
        (d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20) *
            ((replaceOnK p) ^ ((d : ℝ) / 6) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (6 : ℕ))
          ≤
        (d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20) := by
      have hnonneg : 0 ≤ (d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20) := by positivity
      have hdrop' := mul_le_mul_of_nonneg_left hρ_simp hnonneg
      simpa using hdrop'
    exact le_trans hstep1 hdrop
  have hfinal :
      (σ⁻¹ : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6) *
          Real.sqrt (Real.sqrt (enSmoothT p d)) ≤
        Real.sqrt (10 / (p * (1 - p))) * δ := by
    have hmul1 :=
      mul_le_mul_of_nonneg_right hσ_piece (by positivity : 0 ≤ Real.sqrt (Real.sqrt (enSmoothT p d)))
    have hmul2 :=
      mul_le_mul_of_nonneg_left hsqrt_sqrtT (by positivity : 0 ≤ (d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20))
    have hd_pow :
        (d : ℝ) ^ ((6 : ℝ) / 5) * (d : ℝ) ^ ((1 : ℝ) / 4) = (d : ℝ) ^ ((29 : ℝ) / 20) := by
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hexp0 : (6 : ℝ) / 5 + (1 : ℝ) / 4 = (29 : ℝ) / 20 := by ring
      have hexp : (6 : ℝ) / 5 + (4 : ℝ)⁻¹ = (29 : ℝ) / 20 := by simpa [one_div] using hexp0
      simpa [hexp, mul_assoc] using (Real.rpow_add hd_posR ((6 : ℝ) / 5) ((1 : ℝ) / 4)).symm
    have hstep :
        (σ⁻¹ : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6) *
            Real.sqrt (Real.sqrt (enSmoothT p d))
          ≤
        (d : ℝ) ^ ((29 : ℝ) / 20) * (n : ℝ) ^ (-(3 : ℝ) / 20) * Real.sqrt (10 / (p * (1 - p))) := by
      have hstep' :
          (σ⁻¹ : ℝ) ^ (6 : ℕ) * (n : ℝ) ^ (-(1 : ℝ) / 4) * (replaceOnK p) ^ ((d : ℝ) / 6) *
              Real.sqrt (Real.sqrt (enSmoothT p d))
            ≤
          ((d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20)) *
              ((d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (10 / (p * (1 - p)))) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (mul_le_mul hσ_piece hsqrt_sqrtT (by positivity) (by positivity))
      have hrew :
          ((d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20)) *
              ((d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (10 / (p * (1 - p))))
            =
          (d : ℝ) ^ ((29 : ℝ) / 20) * (n : ℝ) ^ (-(3 : ℝ) / 20) * Real.sqrt (10 / (p * (1 - p))) := by
        rw [show ((d : ℝ) ^ ((6 : ℝ) / 5) * (n : ℝ) ^ (-(3 : ℝ) / 20)) *
            ((d : ℝ) ^ ((1 : ℝ) / 4) * Real.sqrt (10 / (p * (1 - p)))) =
            ((d : ℝ) ^ ((6 : ℝ) / 5) * (d : ℝ) ^ ((1 : ℝ) / 4)) *
              ((n : ℝ) ^ (-(3 : ℝ) / 20) * Real.sqrt (10 / (p * (1 - p)))) by ring]
        rw [hd_pow]
        ring
      simpa [mul_assoc, mul_left_comm, mul_comm] using hstep'.trans_eq hrew
    have hmulδ :
        (d : ℝ) ^ ((29 : ℝ) / 20) * (n : ℝ) ^ (-(3 : ℝ) / 20) * Real.sqrt (10 / (p * (1 - p)))
          ≤ Real.sqrt (10 / (p * (1 - p))) * δ := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (10 / (p * (1 - p))) := Real.sqrt_nonneg _
      have h :=
        mul_le_mul_of_nonneg_left hdn hsqrt_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using h
    exact le_trans hstep hmulδ
  simpa [mul_assoc, mul_left_comm, mul_comm] using hfinal

end
end

end

end Invariance.FKMW
