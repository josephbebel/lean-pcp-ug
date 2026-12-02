import Invariance.FKMW.SmoothError.Arithmetic
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Helpers.ExponentArith
import Invariance.FKMW.Regime.DeltaPowers
import Invariance.FKMW.Regime.DeltaPowersK120
import Invariance.FKMW.SmoothError.RpowAbsorption
import Invariance.FKMW.SmoothError.SplitTermBoundsK120
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The `T₁` summand is `O_p(δ)` in the `δ`-regime (`K = 120`)

`enSmoothMainT1_over_sigmaPaper_core_le_const_mul_delta_K120`: under `τslice ≤ Ip^{-d} δ^120`
and `Ip^d / δ^120 ≤ n`, the `σ`- and `τ`-dependent part `σ⁻⁴ · √(magTerm p τcube d)` of `√T₁/σ`,
with `σ = sigmaPaper p d τslice n` and `τcube = τcubeCCC2016 n p d τslice`, is at most
`√(10/(p(1-p))) · ((20/(p(1-p)))^{1/4} + (40/(p(1-p)))^{1/4}) · δ`. The auxiliary lemma
`tauCubeCCC2016_rpow_quarter_le_split` bounds the fourth root of the cube-influence bound
`τcube` by the sum of the fourth roots of its two parts.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

open CubeGaussian LipschitzSmoothApprox1D

/-- For `0 < p < 1`, `τslice ≥ 0` and `n ≥ d²/(p(1-p))`,
`τcube^{1/4} ≤ (20 τslice/(p(1-p)))^{1/4} + (40d/(p(1-p)n))^{1/4}`,
where `τcube = τcubeCCC2016 n p d τslice`. -/
lemma tauCubeCCC2016_rpow_quarter_le_split
    {n : ℕ} {p τslice : ℝ} {d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hτslice_nonneg : 0 ≤ τslice)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    (τcubeCCC2016 n p d τslice) ^ ((1 : ℝ) / 4)
      ≤
    (((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) +
      (((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hτcube_nonneg :
      0 ≤ τcubeCCC2016 n p d τslice := by
    exact tauCubeCCC2016_nonneg (n := n) (p := p) (τslice := τslice) (d := d)
      hn_pos hd_pos hp_pos hp_lt_one hτslice_nonneg hn_large
  have hτcube_le :
      τcubeCCC2016 n p d τslice ≤ (20 / (p * (1 - p))) * τslice + (40 / (p * (1 - p))) * ((d : ℝ) / n) :=
    tauCubeCCC2016_le (n := n) (p := p) (τslice := τslice) (d := d)
      hn_pos hp_pos hp_lt_one hτslice_nonneg hn_large
  have hA_nonneg : 0 ≤ (20 / (p * (1 - p))) * τslice := by positivity
  have hB_nonneg : 0 ≤ (40 / (p * (1 - p))) * ((d : ℝ) / n) := by
    have : 0 ≤ (d : ℝ) / n := div_nonneg hd_nonneg hn_nonneg
    positivity
  have hmono :
      (τcubeCCC2016 n p d τslice) ^ ((1 : ℝ) / 4) ≤
        ((20 / (p * (1 - p))) * τslice + (40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hτcube_nonneg hτcube_le (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ))
  have hsplit :
      ((20 / (p * (1 - p))) * τslice + (40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)
        ≤
      ((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4) +
        ((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4) := by
    simpa [add_comm, add_left_comm, add_assoc] using
      (Real.rpow_add_le_add_rpow (a := (20 / (p * (1 - p))) * τslice)
        (b := (40 / (p * (1 - p))) * ((d : ℝ) / n)) hA_nonneg hB_nonneg
        (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ)) (by norm_num : ((1 / 4 : ℝ) ≤ 1)))
  exact le_trans hmono hsplit

lemma nested_mul_split_le_add_of_le_add
    {s r x y z t : ℝ}
    (hs : 0 ≤ s) (hrt : 0 ≤ r * t) (h : x ≤ y + z) :
    s * (r * (x * t)) ≤ s * (r * (y * t)) + s * (r * (z * t)) := by
  have hright : x * (r * t) ≤ (y + z) * (r * t) :=
    mul_le_mul_of_nonneg_right h hrt
  have hleft : s * (x * (r * t)) ≤ s * ((y + z) * (r * t)) :=
    mul_le_mul_of_nonneg_left hright hs
  calc
    s * (r * (x * t)) = s * (x * (r * t)) := by ring
    _ ≤ s * ((y + z) * (r * t)) := hleft
    _ = s * (r * (y * t)) + s * (r * (z * t)) := by ring

lemma left_mul_add_mul_delta (a b c δ : ℝ) :
    a * (b * δ) + a * (c * δ) = a * ((b + c) * δ) := by
  ring

/-- In the `δ`-regime `τslice ≤ Ip^{-d} δ^120`, `Ip^d / δ^120 ≤ n` (with `0 < δ ≤ 1`, `Ip ≥ 1`,
`2 ρ_p^{1/5} ≤ Ip^{1/60}`, `n ≥ d²/(p(1-p))`), at `σ = sigmaPaper p d τslice n`:
`σ⁻⁴ · √(magTerm p τcube d) ≤ √(10/(p(1-p))) · ((20/(p(1-p)))^{1/4} + (40/(p(1-p)))^{1/4}) · δ`. -/
lemma enSmoothMainT1_over_sigmaPaper_core_le_const_mul_delta_K120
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
    (σ⁻¹ : ℝ) ^ (4 : ℕ) * Real.sqrt (magTerm p τcube d) ≤
      Real.sqrt (10 / (p * (1 - p))) *
        (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) + (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) := by
  intro σ τcube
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
  have hIp_rpow_ge_two : (2 : ℝ) ≤ Ip ^ ((1 : ℝ) / 60) :=
    two_le_Ip_rpow_one_sixtieth_of_hIp_big hIp_big
  have hτcube_nonneg :
      0 ≤ τcube := by
    simpa [τcube] using
      (tauCubeCCC2016_nonneg (n := n) (p := p) (τslice := τslice) (d := d)
        hn_pos hd_pos hp_pos hp_lt_one hτslice_nonneg hn_large)
  have hmag :
      Real.sqrt (magTerm p τcube d) =
        (replaceOnK p) ^ ((d : ℝ) / 2) * τcube ^ ((1 : ℝ) / 4) * Real.sqrt (enSmoothT p d) := by
    simpa [τcube] using
      (sqrt_magTerm_eq (p := p) (τ := τcube) (d := d) hp_pos hp_lt_one hτcube_nonneg)
  have hτcube_split :
      τcube ^ ((1 : ℝ) / 4) ≤
        ((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4) +
          ((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4) := by
    simpa [τcube, mul_assoc, mul_left_comm, mul_comm] using
      (tauCubeCCC2016_rpow_quarter_le_split (n := n) (p := p) (τslice := τslice) (d := d)
        hn_pos hd_pos hp_pos hp_lt_one hτslice_nonneg hn_large)
  have hsqrtT :
      Real.sqrt (enSmoothT p d) ≤ (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) :=
    sqrt_enSmoothT_le hp_pos hp_lt_one hd_pos
  have hInv_n :
      (1 : ℝ) / σ ≤
        (d : ℝ) ^ ((1 : ℝ) / 5) *
          ((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
          (n : ℝ) ^ ((1 : ℝ) / 60) := by
    simpa [σ] using
      (inv_sigmaPaper_le_replaceOnK_inv_mul_d_rpow_mul_n_rpow (p := p) (τ := τslice) (n := n) (d := d)
        hn_pos hd_pos hτslice_nonneg)
  have hInv_nonneg : 0 ≤ (1 : ℝ) / σ := one_div_nonneg.2 (le_of_lt hσ_pos)
  have hσinv4_n :
      (σ⁻¹ : ℝ) ^ (4 : ℕ) ≤
        ((d : ℝ) ^ ((1 : ℝ) / 5) *
            ((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
            (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (4 : ℕ) := by
    have hpow4_n := pow_le_pow_left₀ hInv_nonneg hInv_n 4
    simpa [one_div] using hpow4_n
  have hτ_rpow :
      τslice ^ ((7 : ℝ) / 60) ≤ δ ^ (14 : ℝ) * Ip ^ (-((7 : ℝ) / 60) * (d : ℝ)) := by
    have hraw :=
      paperRegimeTauRpowLe (d := d) (τ := τslice) (δ := δ) (K := (120 : ℝ))
        (Ip := Ip) (a := ((7 : ℝ) / 60))
        (by norm_num : (0 : ℝ) ≤ (7 : ℝ) / 60) hδ_pos hIp_ge_one hτslice_nonneg hτ_paper
    have hδpow : δ ^ ((120 : ℝ) * ((7 : ℝ) / 60)) = δ ^ (14 : ℝ) := by
      congr 1
      norm_num
    have hexp : -(d : ℝ) * ((7 : ℝ) / 60) = -((7 : ℝ) / 60) * (d : ℝ) := by
      ring
    calc
      τslice ^ ((7 : ℝ) / 60)
          ≤ Ip ^ (-(d : ℝ) * ((7 : ℝ) / 60)) *
              δ ^ ((120 : ℝ) * ((7 : ℝ) / 60)) := hraw
      _ = δ ^ (14 : ℝ) * Ip ^ (-((7 : ℝ) / 60) * (d : ℝ)) := by
            rw [hδpow, hexp]
            ring_nf
  have hn_rpow :
      (n : ℝ) ^ (-(11 : ℝ) / 60) ≤ δ ^ (22 : ℝ) * Ip ^ (-((11 : ℝ) / 60) * (d : ℝ)) := by
    have hraw :=
      paperRegimeNRpowNegLe (n := n) (d := d) (δ := δ) (K := (120 : ℝ))
        (Ip := Ip) (a := ((11 : ℝ) / 60))
        (by norm_num : (0 : ℝ) ≤ (11 : ℝ) / 60) hδ_pos hIp_ge_one hn_paper
    have hδpow : δ ^ ((120 : ℝ) * ((11 : ℝ) / 60)) = δ ^ (22 : ℝ) := by
      congr 1
      norm_num
    have hexp : -((d : ℝ) * ((11 : ℝ) / 60)) = -((11 : ℝ) / 60) * (d : ℝ) := by
      ring
    have hraw' :
        (n : ℝ) ^ (-(11 : ℝ) / 60)
          ≤ δ ^ ((120 : ℝ) * ((11 : ℝ) / 60)) *
              Ip ^ (-((d : ℝ) * ((11 : ℝ) / 60))) := by
      have hleft :
          (n : ℝ) ^ (-(11 : ℝ) / 60) = (n : ℝ) ^ (-((11 : ℝ) / 60)) := by
        congr 1
        ring
      rw [hleft]
      exact hraw
    calc
      (n : ℝ) ^ (-(11 : ℝ) / 60)
          ≤ δ ^ ((120 : ℝ) * ((11 : ℝ) / 60)) *
              Ip ^ (-((d : ℝ) * ((11 : ℝ) / 60))) := hraw'
      _ = δ ^ (22 : ℝ) * Ip ^ (-((11 : ℝ) / 60) * (d : ℝ)) := by
            rw [hδpow, hexp]
  have hδ14 : δ ^ (14 : ℝ) ≤ δ := by
    exact delta_rpow_ge_one_le_self hδ_pos hδ_le_one (by norm_num)
  have hδ22 : δ ^ (22 : ℝ) ≤ δ := by
    exact delta_rpow_ge_one_le_self hδ_pos hδ_le_one (by norm_num)
  have hpow_d4 : (d : ℝ) ^ ((9 : ℝ) / 5) ≤ (4 : ℝ) ^ d := by
    exact d_rpow_le_four_pow_of_exponent_le_two (d := d) hd_pos (by norm_num)
  have hpow_d_big : (d : ℝ) ^ ((41 : ℝ) / 20) ≤ (8 : ℝ) ^ d := by
    exact d_rpow_le_eight_pow_of_exponent_le_three (d := d) hd_pos (by norm_num)
  have hIp_pow7 :
      (2 : ℝ) ^ (7 * d) ≤ Ip ^ (((7 : ℝ) / 60) * (d : ℝ)) := by
    exact two_pow_mul_le_Ip_rpow_mul_div_sixty_of_two_le
      (Ip := Ip) (c := 7) (d := d) hIp_nonneg hIp_rpow_ge_two
  have hIp_pow11 :
      (2 : ℝ) ^ (11 * d) ≤ Ip ^ (((11 : ℝ) / 60) * (d : ℝ)) := by
    exact two_pow_mul_le_Ip_rpow_mul_div_sixty_of_two_le
      (Ip := Ip) (c := 11) (d := d) hIp_nonneg hIp_rpow_ge_two
  have h4_le_2pow7 : (4 : ℝ) ^ d ≤ (2 : ℝ) ^ (7 * d) := by
    exact four_pow_le_two_pow_mul (c := 7) (d := d) (by decide)
  have h8_le_2pow11 : (8 : ℝ) ^ d ≤ (2 : ℝ) ^ (11 * d) := by
    exact eight_pow_le_two_pow_mul (c := 11) (d := d) (by decide)
  have hdIp7_le_one :
      (d : ℝ) ^ ((9 : ℝ) / 5) * Ip ^ (-((7 : ℝ) / 60) * (d : ℝ)) ≤ (1 : ℝ) := by
    have h := d_rpow_mul_Ip_rpow_neg_mul_div_sixty_le_one
      (Ip := Ip) (a := ((9 : ℝ) / 5)) (d := d) (c := 7) hIp_nonneg
      (le_trans hpow_d4 h4_le_2pow7) hIp_pow7
    convert h using 1; ring_nf
  have hdIp11_le_one :
      (d : ℝ) ^ ((41 : ℝ) / 20) * Ip ^ (-((11 : ℝ) / 60) * (d : ℝ)) ≤ (1 : ℝ) := by
    have h := d_rpow_mul_Ip_rpow_neg_mul_div_sixty_le_one
      (Ip := Ip) (a := ((41 : ℝ) / 20)) (d := d) (c := 11) hIp_nonneg
      (le_trans hpow_d_big h8_le_2pow11) hIp_pow11
    convert h using 1; ring_nf
  rw [hmag]
  have hρ_piece :
      (replaceOnK p) ^ ((d : ℝ) / 2) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) ≤ 1 := by
    have h :=
      replaceOnK_rpow_mul_inv_pow_le_one (p := p) (d := d) (m := 4)
        (a := ((1 : ℝ) / 2)) (b := ((1 : ℝ) / 5)) hd_nonneg
        (by norm_num : ((1 : ℝ) / 2) - (4 : ℝ) * ((1 : ℝ) / 5) ≤ 0)
        hρ_ge_one hρ_nonneg
    convert h using 1; ring_nf
  have hτ_piece :
      (σ⁻¹ : ℝ) ^ (4 : ℕ) *
          ((replaceOnK p) ^ ((d : ℝ) / 2) *
              (((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4) * Real.sqrt (enSmoothT p d))) ≤
        Real.sqrt (10 / (p * (1 - p))) * ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ := by
    by_cases hτ0 : τslice = 0
    ·
      have hpos :
          0 ≤ Real.sqrt (10 / (p * (1 - p))) * ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ := by
        positivity
      simpa [hτ0, mul_assoc, mul_left_comm, mul_comm] using hpos
    ·
      have hτ_pos : 0 < τslice := lt_of_le_of_ne hτslice_nonneg (Ne.symm hτ0)
      have hInv_τ :
          (1 : ℝ) / σ ≤
            (d : ℝ) ^ ((1 : ℝ) / 5) *
              ((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
              τslice ^ (-(1 : ℝ) / 30) := by
        simpa [σ] using
          (inv_sigmaPaper_le_replaceOnK_inv_mul_d_rpow_mul_tau_rpow (p := p) (τ := τslice) (n := n) (d := d)
            hn_pos hd_pos hτ_pos)
      have hσinv4_τ :
          (σ⁻¹ : ℝ) ^ (4 : ℕ) ≤
            ((d : ℝ) ^ ((1 : ℝ) / 5) *
                ((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
                τslice ^ (-(1 : ℝ) / 30)) ^ (4 : ℕ) := by
        have hpow4_τ := pow_le_pow_left₀ hInv_nonneg hInv_τ 4
        simpa [one_div] using hpow4_τ
      have hd_simp4 : ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) = (d : ℝ) ^ ((4 : ℝ) / 5) := by
        have hnat :
            ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℝ) := by simp
        calc
          ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℝ) := hnat
          _ = (d : ℝ) ^ (((1 : ℝ) / 5) * (4 : ℝ)) := by
                simp [Real.rpow_mul hd_nonneg]
          _ = (d : ℝ) ^ ((4 : ℝ) / 5) := by ring_nf
      have hτ_simp4 : (τslice ^ (-(1 : ℝ) / 30)) ^ (4 : ℕ) = τslice ^ (-(2 : ℝ) / 15) := by
        have hnat :
            (τslice ^ (-(1 : ℝ) / 30)) ^ (4 : ℕ) = (τslice ^ (-(1 : ℝ) / 30)) ^ (4 : ℝ) := by simp
        calc
          (τslice ^ (-(1 : ℝ) / 30)) ^ (4 : ℕ) = (τslice ^ (-(1 : ℝ) / 30)) ^ (4 : ℝ) := hnat
          _ = τslice ^ ((-(1 : ℝ) / 30) * (4 : ℝ)) := by
                simp [Real.rpow_mul hτslice_nonneg]
          _ = τslice ^ (-(2 : ℝ) / 15) := by
                have hexp : (-(1 : ℝ) / 30) * (4 : ℝ) = (-(2 : ℝ) / 15) := by norm_num
                rw [hexp]
      have hσ_simp :
          (σ⁻¹ : ℝ) ^ (4 : ℕ) ≤
            (d : ℝ) ^ ((4 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) * τslice ^ (-(2 : ℝ) / 15) := by
        calc
          (σ⁻¹ : ℝ) ^ (4 : ℕ)
              ≤ ((d : ℝ) ^ ((1 : ℝ) / 5) *
                    ((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
                    τslice ^ (-(1 : ℝ) / 30)) ^ (4 : ℕ) := hσinv4_τ
          _ = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) *
                ((((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) * (τslice ^ (-(1 : ℝ) / 30)) ^ (4 : ℕ)) := by
                  simp [mul_pow, mul_left_comm, mul_comm]
          _ = (d : ℝ) ^ ((4 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) * τslice ^ (-(2 : ℝ) / 15) := by
                  rw [hd_simp4, hτ_simp4]
                  ring
      have hterm1 :
          (((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4))
            = (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * τslice ^ ((1 : ℝ) / 4) := by
        have hA_nonneg : 0 ≤ (20 / (p * (1 - p)) : ℝ) := by positivity
        have hB_nonneg : 0 ≤ τslice := hτslice_nonneg
        simpa [mul_assoc, mul_left_comm, mul_comm] using
          (Real.mul_rpow (x := (20 / (p * (1 - p)) : ℝ)) (y := τslice) (z := ((1 : ℝ) / 4)) hA_nonneg hB_nonneg)
      have hτexp :
          τslice ^ (-(2 : ℝ) / 15) * τslice ^ ((1 : ℝ) / 4) = τslice ^ ((7 : ℝ) / 60) := by
        have hexp0 : (-(2 : ℝ) / 15) + (1 : ℝ) / 4 = (7 : ℝ) / 60 := by ring
        have hexp' : (-(2 : ℝ) / 15) + (4 : ℝ)⁻¹ = (7 : ℝ) / 60 := by simpa [one_div] using hexp0
        simpa [hexp', mul_assoc] using (Real.rpow_add hτ_pos (-(2 : ℝ) / 15) ((1 : ℝ) / 4)).symm
      have hd_mul :
          (d : ℝ) ^ ((4 : ℝ) / 5) * (d : ℝ) = (d : ℝ) ^ ((9 : ℝ) / 5) := by
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hexp : (4 : ℝ) / 5 + 1 = (9 : ℝ) / 5 := by ring
        simpa [hexp, mul_assoc] using (Real.rpow_add hd_posR ((4 : ℝ) / 5) (1 : ℝ)).symm
      have hdn : (d : ℝ) ^ ((9 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) ≤ δ := by
        have h :
            (d : ℝ) ^ ((9 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) ≤
              (d : ℝ) ^ ((9 : ℝ) / 5) * (δ ^ (14 : ℝ) * Ip ^ (-((7 : ℝ) / 60) * (d : ℝ))) := by
          exact mul_le_mul_of_nonneg_left hτ_rpow (by positivity : 0 ≤ (d : ℝ) ^ ((9 : ℝ) / 5))
        have h' :
            (d : ℝ) ^ ((9 : ℝ) / 5) * (δ ^ (14 : ℝ) * Ip ^ (-((7 : ℝ) / 60) * (d : ℝ)))
              = ((d : ℝ) ^ ((9 : ℝ) / 5) * Ip ^ (-((7 : ℝ) / 60) * (d : ℝ))) * δ ^ (14 : ℝ) := by
          ac_rfl
        have hδ14_nonneg : 0 ≤ δ ^ (14 : ℝ) := by positivity
        have h2 :
            ((d : ℝ) ^ ((9 : ℝ) / 5) * Ip ^ (-((7 : ℝ) / 60) * (d : ℝ))) * δ ^ (14 : ℝ) ≤ δ := by
          have hmul := mul_le_mul_of_nonneg_left hdIp7_le_one hδ14_nonneg
          calc
            ((d : ℝ) ^ ((9 : ℝ) / 5) * Ip ^ (-((7 : ℝ) / 60) * (d : ℝ))) * δ ^ (14 : ℝ)
                ≤ (1 : ℝ) * δ ^ (14 : ℝ) := by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
            _ = δ ^ (14 : ℝ) := by simp
            _ ≤ δ := hδ14
        exact le_trans (by simpa [h', mul_assoc, mul_left_comm, mul_comm] using h) h2
      have hX_nonneg :
          0 ≤ (((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d) := by positivity
      have hstep1 := mul_le_mul_of_nonneg_right hσ_simp hX_nonneg
      have hρmul :=
        mul_le_mul_of_nonneg_right hρ_piece
          (by positivity : 0 ≤ (((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))
      have hρmul' :
          (replaceOnK p) ^ ((d : ℝ) / 2) * ((((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) *
              ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
            ≤ (((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d) := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hρmul
      have hρdrop :=
        mul_le_mul_of_nonneg_left hρ_piece
          (by positivity : 0 ≤ (d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ (-(2 : ℝ) / 15))
      have hstep2 :
          (σ⁻¹ : ℝ) ^ (4 : ℕ) *
              ((replaceOnK p) ^ ((d : ℝ) / 2) *
                  ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
            ≤ (d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ (-(2 : ℝ) / 15) *
                ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)) := by
        have hrew :
            (d : ℝ) ^ ((4 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) * τslice ^ (-(2 : ℝ) / 15) *
                ((replaceOnK p) ^ ((d : ℝ) / 2) *
                  ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
              =
            (d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ (-(2 : ℝ) / 15) *
              ((replaceOnK p) ^ ((d : ℝ) / 2) * ((((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) *
                ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))) := by
          ac_rfl
        have htmp := mul_le_mul_of_nonneg_right hσ_simp
          (by positivity : 0 ≤ (replaceOnK p) ^ ((d : ℝ) / 2) *
              ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
        calc
          (σ⁻¹ : ℝ) ^ (4 : ℕ) *
              ((replaceOnK p) ^ ((d : ℝ) / 2) *
                  ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
              ≤
            (d : ℝ) ^ ((4 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) * τslice ^ (-(2 : ℝ) / 15) *
              ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))) := by
                  simpa only [mul_assoc, mul_left_comm, mul_comm] using htmp
          _ = (d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ (-(2 : ℝ) / 15) *
              ((replaceOnK p) ^ ((d : ℝ) / 2) * ((((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) *
                ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))) := by
                  rw [hrew]
          _ ≤ (d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ (-(2 : ℝ) / 15) *
              ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)) := by
                  exact mul_le_mul_of_nonneg_left hρmul' (by positivity)
      have hstep3 :
          (d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ (-(2 : ℝ) / 15) *
              ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))
            =
          ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) *
            ((d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) * Real.sqrt (enSmoothT p d)) := by
        calc
          (d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ (-(2 : ℝ) / 15) *
              ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))
              =
            (d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ (-(2 : ℝ) / 15) *
              (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * τslice ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)) := by
                rw [hterm1]
          _ =
            ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) *
              ((d : ℝ) ^ ((4 : ℝ) / 5) * (τslice ^ (-(2 : ℝ) / 15) * τslice ^ ((1 : ℝ) / 4)) *
                Real.sqrt (enSmoothT p d)) := by ring
          _ =
            ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) *
              ((d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) * Real.sqrt (enSmoothT p d)) := by
                rw [hτexp]
      have hstep4 :
          ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) *
              ((d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) * Real.sqrt (enSmoothT p d))
            ≤ Real.sqrt (10 / (p * (1 - p))) * ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ := by
        have hsqrtT' : Real.sqrt (enSmoothT p d) ≤ (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := hsqrtT
        have hA : (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) = (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) := by rfl
        have hpref_nonneg : 0 ≤ (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60)) := by
          positivity
        have hmul := mul_le_mul_of_nonneg_left hsqrtT' hpref_nonneg
        have hrew2 :
            (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
                ((d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) * ((d : ℝ) * Real.sqrt (10 / (p * (1 - p)))))
              =
            Real.sqrt (10 / (p * (1 - p))) *
              ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) ^ ((9 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60))) := by
          calc
            (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
                ((d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) * ((d : ℝ) * Real.sqrt (10 / (p * (1 - p)))))
                =
              (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
                (((d : ℝ) ^ ((4 : ℝ) / 5) * (d : ℝ)) * τslice ^ ((7 : ℝ) / 60) * Real.sqrt (10 / (p * (1 - p)))) := by
                  ring
            _ =
              (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
                ((d : ℝ) ^ ((9 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) * Real.sqrt (10 / (p * (1 - p)))) := by
                  rw [hd_mul]
            _ =
              Real.sqrt (10 / (p * (1 - p))) *
                ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) ^ ((9 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60))) := by
                  ring
        calc
          ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) *
              ((d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) * Real.sqrt (enSmoothT p d))
            ≤
          (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
              ((d : ℝ) ^ ((4 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60) * ((d : ℝ) * Real.sqrt (10 / (p * (1 - p))))) := by
                simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
          _ = Real.sqrt (10 / (p * (1 - p))) *
              ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) ^ ((9 : ℝ) / 5) * τslice ^ ((7 : ℝ) / 60))) := by
                rw [hrew2]
          _ ≤ Real.sqrt (10 / (p * (1 - p))) * ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * δ) := by
                have hfinal1 :=
                  mul_le_mul_of_nonneg_left hdn
                    (by positivity : 0 ≤ Real.sqrt (10 / (p * (1 - p))) * (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4))
                simpa only [mul_assoc, mul_left_comm, mul_comm] using hfinal1
          _ = Real.sqrt (10 / (p * (1 - p))) * (20 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * δ := by
                ring
      exact le_trans hstep2 (by rw [hstep3]; exact hstep4)
  have hn_piece :
      (σ⁻¹ : ℝ) ^ (4 : ℕ) *
          ((replaceOnK p) ^ ((d : ℝ) / 2) *
              ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))) ≤
        Real.sqrt (10 / (p * (1 - p))) * ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ := by
    have hd_simp4 : ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) = (d : ℝ) ^ ((4 : ℝ) / 5) := by
      have hnat :
          ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℝ) := by simp
      calc
        ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℝ) := hnat
        _ = (d : ℝ) ^ (((1 : ℝ) / 5) * (4 : ℝ)) := by
              simp [Real.rpow_mul hd_nonneg]
        _ = (d : ℝ) ^ ((4 : ℝ) / 5) := by ring_nf
    have hn_simp4 : ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (4 : ℕ) = (n : ℝ) ^ ((1 : ℝ) / 15) := by
      have hnat :
          ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (4 : ℕ) = ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (4 : ℝ) := by simp
      calc
        ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (4 : ℕ) = ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (4 : ℝ) := hnat
        _ = (n : ℝ) ^ (((1 : ℝ) / 60) * (4 : ℝ)) := by simp [Real.rpow_mul hn_nonneg]
        _ = (n : ℝ) ^ ((1 : ℝ) / 15) := by norm_num
    have hσ_simp :
        (σ⁻¹ : ℝ) ^ (4 : ℕ) ≤
          (d : ℝ) ^ ((4 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 15) := by
      calc
        (σ⁻¹ : ℝ) ^ (4 : ℕ)
            ≤ ((d : ℝ) ^ ((1 : ℝ) / 5) *
                  ((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
                  (n : ℝ) ^ ((1 : ℝ) / 60)) ^ (4 : ℕ) := hσinv4_n
        _ = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ (4 : ℕ) *
              ((((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) * ((n : ℝ) ^ ((1 : ℝ) / 60)) ^ (4 : ℕ)) := by
                simp [mul_pow, mul_left_comm, mul_comm]
        _ = (d : ℝ) ^ ((4 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 15) := by
                rw [hd_simp4, hn_simp4]
                ring
    have hterm2 :
        (((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4))
          = (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) := by
      have hA_nonneg : 0 ≤ (40 / (p * (1 - p)) : ℝ) := by positivity
      have hB_nonneg : 0 ≤ (d : ℝ) / n := div_nonneg hd_nonneg hn_nonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (Real.mul_rpow (x := (40 / (p * (1 - p)) : ℝ)) (y := ((d : ℝ) / n)) (z := ((1 : ℝ) / 4)) hA_nonneg hB_nonneg)
    have hnexp :
        (n : ℝ) ^ ((1 : ℝ) / 15) * (n : ℝ) ^ (-(1 : ℝ) / 4) = (n : ℝ) ^ (-(11 : ℝ) / 60) := by
      have hexp0 : (1 : ℝ) / 15 + (-(1 : ℝ) / 4) = (-(11 : ℝ) / 60) := by ring
      have hexp : (15 : ℝ)⁻¹ + (-(1 : ℝ) / 4) = (-(11 : ℝ) / 60) := by simpa [one_div] using hexp0
      simpa [hexp, mul_assoc] using (Real.rpow_add hn_posR ((1 : ℝ) / 15) (-(1 : ℝ) / 4)).symm
    have hdexp21 :
        (d : ℝ) ^ ((4 : ℝ) / 5) * (d : ℝ) ^ ((1 : ℝ) / 4)
          = (d : ℝ) ^ ((21 : ℝ) / 20) := by
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have h1 := (Real.rpow_add hd_posR ((4 : ℝ) / 5) ((1 : ℝ) / 4)).symm
      have hexp10 : (4 : ℝ) / 5 + (1 : ℝ) / 4 = (21 : ℝ) / 20 := by ring
      have hexp1 : (4 : ℝ) / 5 + (4 : ℝ)⁻¹ = (21 : ℝ) / 20 := by simpa [one_div] using hexp10
      simpa [hexp1, mul_assoc] using h1
    have hdexp :
        (d : ℝ) ^ ((21 : ℝ) / 20) * (d : ℝ) = (d : ℝ) ^ ((41 : ℝ) / 20) := by
      have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have h2 := (Real.rpow_add hd_posR ((21 : ℝ) / 20) (1 : ℝ)).symm
      have hexp2 : (21 : ℝ) / 20 + 1 = (41 : ℝ) / 20 := by ring
      simpa [hexp2, mul_assoc] using h2
    have hdn : (d : ℝ) ^ ((41 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60) ≤ δ := by
      have h :
          (d : ℝ) ^ ((41 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60) ≤
            (d : ℝ) ^ ((41 : ℝ) / 20) * (δ ^ (22 : ℝ) * Ip ^ (-((11 : ℝ) / 60) * (d : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hn_rpow (by positivity : 0 ≤ (d : ℝ) ^ ((41 : ℝ) / 20))
      have hrew :
          (d : ℝ) ^ ((41 : ℝ) / 20) * (δ ^ (22 : ℝ) * Ip ^ (-((11 : ℝ) / 60) * (d : ℝ)))
            = ((d : ℝ) ^ ((41 : ℝ) / 20) * Ip ^ (-((11 : ℝ) / 60) * (d : ℝ))) * δ ^ (22 : ℝ) := by
        ac_rfl
      have h' :
          (d : ℝ) ^ ((41 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60)
            ≤ ((d : ℝ) ^ ((41 : ℝ) / 20) * Ip ^ (-((11 : ℝ) / 60) * (d : ℝ))) * δ ^ (22 : ℝ) := by
        simpa [hrew, mul_assoc, mul_left_comm, mul_comm] using h
      have hδ22_nonneg : 0 ≤ δ ^ (22 : ℝ) := by positivity
      have h2 :
          ((d : ℝ) ^ ((41 : ℝ) / 20) * Ip ^ (-((11 : ℝ) / 60) * (d : ℝ))) * δ ^ (22 : ℝ) ≤ δ := by
        have hmul := mul_le_mul_of_nonneg_left hdIp11_le_one hδ22_nonneg
        calc
          ((d : ℝ) ^ ((41 : ℝ) / 20) * Ip ^ (-((11 : ℝ) / 60) * (d : ℝ))) * δ ^ (22 : ℝ)
              ≤ (1 : ℝ) * δ ^ (22 : ℝ) := by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
          _ = δ ^ (22 : ℝ) := by simp
          _ ≤ δ := hδ22
      exact le_trans h' h2
    have hX_nonneg :
        0 ≤ (((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d) := by
      positivity
    have hstep1 := mul_le_mul_of_nonneg_right hσ_simp hX_nonneg
    have hρmul :=
      mul_le_mul_of_nonneg_right hρ_piece
        (by positivity :
          0 ≤ (((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))
    have hρmul' :
        (replaceOnK p) ^ ((d : ℝ) / 2) * ((((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) *
            ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
          ≤ (((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hρmul
    have hstep2 :
        (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
          ≤ (d : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 15) *
              (((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4) * Real.sqrt (enSmoothT p d)) := by
      have htmp := mul_le_mul_of_nonneg_right hσ_simp
        (by positivity : 0 ≤ (replaceOnK p) ^ ((d : ℝ) / 2) *
            ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
      calc
        (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
            ≤
          (d : ℝ) ^ ((4 : ℝ) / 5) * (((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 15) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
              ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))) := by
                simpa only [mul_assoc, mul_left_comm, mul_comm] using htmp
        _ =
          (d : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 15) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) * ((((replaceOnK p) ^ ((d : ℝ) / 5))⁻¹) ^ (4 : ℕ) *
              ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))) := by
              ac_rfl
        _ ≤ (d : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 15) *
            ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)) := by
              exact mul_le_mul_of_nonneg_left hρmul' (by positivity)
    have hstep3 :
        (d : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 15) *
            ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))
          =
            (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
          ((d : ℝ) ^ ((21 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60) * Real.sqrt (enSmoothT p d)) := by
      have hsplit_dn :
          ((d : ℝ) / n) ^ ((1 : ℝ) / 4) = (d : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by
        have hd0 : 0 ≤ (d : ℝ) := hd_nonneg
        have hn0 : 0 ≤ (n : ℝ) := hn_nonneg
        have hdiv : (d : ℝ) / n = (d : ℝ) * (n : ℝ)⁻¹ := by field_simp [hn_posR.ne']
        have hmulr :
            ((d : ℝ) * (n : ℝ)⁻¹) ^ ((1 : ℝ) / 4) =
              (d : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 4) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (Real.mul_rpow (x := (d : ℝ)) (y := (n : ℝ)⁻¹) (z := ((1 : ℝ) / 4)) hd0 (by positivity))
        have hinv :
            ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 4) = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
          have h1 : ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 4) = ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ := by
            simpa using (Real.inv_rpow hn_nonneg ((1 : ℝ) / 4))
          have h2 : ((n : ℝ) ^ ((1 : ℝ) / 4))⁻¹ = (n : ℝ) ^ (-(1 : ℝ) / 4) := by
            have hneg := (Real.rpow_neg (x := (n : ℝ)) (hx := hn_nonneg) ((1 : ℝ) / 4)).symm
            have hexp : (-(4 : ℝ)⁻¹) = (-(1 : ℝ) / 4) := by norm_num
            simpa [one_div, hexp] using hneg
          exact h1.trans h2
        calc
          ((d : ℝ) / n) ^ ((1 : ℝ) / 4) = ((d : ℝ) * (n : ℝ)⁻¹) ^ ((1 : ℝ) / 4) := by rw [hdiv]
          _ = (d : ℝ) ^ ((1 : ℝ) / 4) * ((n : ℝ)⁻¹) ^ ((1 : ℝ) / 4) := hmulr
          _ = (d : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 4) := by rw [hinv]
      calc
        (d : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 15) *
            ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))
            =
          (d : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 15) *
            (((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)) := by
              rw [hterm2]
        _ =
          (d : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 15) *
            (((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ (-(1 : ℝ) / 4))) *
              Real.sqrt (enSmoothT p d)) := by rw [hsplit_dn]
        _ =
          (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
            (((d : ℝ) ^ ((4 : ℝ) / 5) * (d : ℝ) ^ ((1 : ℝ) / 4)) * ((n : ℝ) ^ ((1 : ℝ) / 15) * (n : ℝ) ^ (-(1 : ℝ) / 4)) *
              Real.sqrt (enSmoothT p d)) := by ring
        _ =
          (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
            ((d : ℝ) ^ ((21 : ℝ) / 20) * ((n : ℝ) ^ (-(11 : ℝ) / 60)) * Real.sqrt (enSmoothT p d)) := by
              rw [hdexp21, hnexp]
    have hstep4 :
        (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
            ((d : ℝ) ^ ((21 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60) * Real.sqrt (enSmoothT p d))
          ≤ Real.sqrt (10 / (p * (1 - p))) * ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ := by
      have hsqrtT' : Real.sqrt (enSmoothT p d) ≤ (d : ℝ) * Real.sqrt (10 / (p * (1 - p))) := hsqrtT
      have hnonneg : 0 ≤ (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) ^ ((21 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60)) := by
        positivity
      have hmul := mul_le_mul_of_nonneg_left hsqrtT' hnonneg
      have hrew2 :
          (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
              ((d : ℝ) ^ ((21 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60) * ((d : ℝ) * Real.sqrt (10 / (p * (1 - p)))))
            =
          Real.sqrt (10 / (p * (1 - p))) *
              ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) ^ ((41 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60))) := by
        calc
          (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
              ((d : ℝ) ^ ((21 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60) * ((d : ℝ) * Real.sqrt (10 / (p * (1 - p)))))
              =
            (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
              (((d : ℝ) ^ ((21 : ℝ) / 20) * (d : ℝ)) * (n : ℝ) ^ (-(11 : ℝ) / 60) * Real.sqrt (10 / (p * (1 - p)))) := by
                ring
          _ =
            (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
              ((d : ℝ) ^ ((41 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60) * Real.sqrt (10 / (p * (1 - p)))) := by
                rw [hdexp]
          _ =
            Real.sqrt (10 / (p * (1 - p))) *
              ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) ^ ((41 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60))) := by
                ring
      calc
        (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
            ((d : ℝ) ^ ((21 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60) * Real.sqrt (enSmoothT p d))
          ≤
        (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) *
            ((d : ℝ) ^ ((21 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60) * ((d : ℝ) * Real.sqrt (10 / (p * (1 - p))))) := by
              simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul
        _ = Real.sqrt (10 / (p * (1 - p))) *
            ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * ((d : ℝ) ^ ((41 : ℝ) / 20) * (n : ℝ) ^ (-(11 : ℝ) / 60))) := by
              rw [hrew2]
        _ ≤ Real.sqrt (10 / (p * (1 - p))) * ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * δ) := by
              have hfinal2 :=
                mul_le_mul_of_nonneg_left hdn
                  (by positivity : 0 ≤ Real.sqrt (10 / (p * (1 - p))) * (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4))
              simpa only [mul_assoc, mul_left_comm, mul_comm] using hfinal2
        _ = Real.sqrt (10 / (p * (1 - p))) * (40 / (p * (1 - p))) ^ ((1 : ℝ) / 4) * δ := by
              ring
    exact le_trans hstep2 (by rw [hstep3]; exact hstep4)
  have hsum :
      (σ⁻¹ : ℝ) ^ (4 : ℕ) *
          ((replaceOnK p) ^ ((d : ℝ) / 2) *
              (τcube ^ ((1 : ℝ) / 4) * Real.sqrt (enSmoothT p d)))
        ≤
      Real.sqrt (10 / (p * (1 - p))) *
        ((((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) + ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4))) * δ) := by
    have hsplit_bound :
        (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                (τcube ^ ((1 : ℝ) / 4) * Real.sqrt (enSmoothT p d)))
          ≤
        (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))) +
          (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))) := by
      have hnonneg : 0 ≤ (σ⁻¹ : ℝ) ^ (4 : ℕ) := by positivity
      have hρT_nonneg :
          0 ≤ (replaceOnK p) ^ ((d : ℝ) / 2) * Real.sqrt (enSmoothT p d) := by positivity
      exact nested_mul_split_le_add_of_le_add
        (s := (σ⁻¹ : ℝ) ^ (4 : ℕ))
        (r := (replaceOnK p) ^ ((d : ℝ) / 2))
        (x := τcube ^ ((1 : ℝ) / 4))
        (y := ((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4))
        (z := ((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4))
        (t := Real.sqrt (enSmoothT p d))
        hnonneg hρT_nonneg hτcube_split
    have hτ_piece' :
        (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
          ≤ Real.sqrt (10 / (p * (1 - p))) * (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) := by
      calc
        (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
          ≤ Real.sqrt (10 / (p * (1 - p))) * ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ := hτ_piece
        _ = Real.sqrt (10 / (p * (1 - p))) * (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) := by
          ring
    have hn_piece' :
        (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
          ≤ Real.sqrt (10 / (p * (1 - p))) * (((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) := by
      calc
        (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
          ≤ Real.sqrt (10 / (p * (1 - p))) * ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ := hn_piece
        _ = Real.sqrt (10 / (p * (1 - p))) * (((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) := by
          ring
    have hpieces :
        (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((20 / (p * (1 - p))) * τslice) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d))) +
          (σ⁻¹ : ℝ) ^ (4 : ℕ) *
            ((replaceOnK p) ^ ((d : ℝ) / 2) *
                ((((40 / (p * (1 - p))) * ((d : ℝ) / n)) ^ ((1 : ℝ) / 4)) * Real.sqrt (enSmoothT p d)))
          ≤
        Real.sqrt (10 / (p * (1 - p))) * (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) +
          Real.sqrt (10 / (p * (1 - p))) * (((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) := by
      exact add_le_add hτ_piece' hn_piece'
    have hpack :
        Real.sqrt (10 / (p * (1 - p))) * (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) +
            Real.sqrt (10 / (p * (1 - p))) * (((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ)
          =
        Real.sqrt (10 / (p * (1 - p))) *
          ((((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) + ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4))) * δ) := by
      exact left_mul_add_mul_delta
        (Real.sqrt (10 / (p * (1 - p))))
        ((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4))
        ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4))
        δ
    have hpacked :
        Real.sqrt (10 / (p * (1 - p))) * (((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ) +
            Real.sqrt (10 / (p * (1 - p))) * (((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) * δ)
          ≤
        Real.sqrt (10 / (p * (1 - p))) *
          ((((20 / (p * (1 - p))) ^ ((1 : ℝ) / 4)) + ((40 / (p * (1 - p))) ^ ((1 : ℝ) / 4))) * δ) := by
      exact le_of_eq hpack
    exact le_trans hsplit_bound (le_trans hpieces hpacked)
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hsum

end
end

end

end Invariance.FKMW
