import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Helpers.ExponentArith
import Invariance.FKMW.Regime.DeltaPowers
import Invariance.FKMW.Sigma.Rhs.Simplify
import Invariance.FKMW.Regime.Constants
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open Finset

/-!
# From the parameter regime of the invariance theorem to bounds in `δ`

The invariance theorem of Filmus–Kindler–Mossel–Wimmer (Theorem 5.8) assumes

* `τ ≤ Ip^{-d} · δ^K` and `Ip^d / δ^K ≤ n`.

This file proves the elementary inequalities that turn these assumptions into the bounds
`paperRate p τ n d ≤ 2δ`, `sigmaPaper p d τ n ≤ 2δ` and `d^{7/20} · n^{-23/240} ≤ δ` (for
`K ≥ 60` and `Ip` large compared with `replaceOnK p`). These convert the explicit error bounds of
the proof into the `O_p(C·δ)` form of the theorem.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

open CubeGaussian

/-! ### Simple growth lemmas -/

lemma nat_le_two_pow (d : ℕ) : d ≤ 2 ^ d := by
  cases d with
  | zero => simp
  | succ d =>
      -- `d+1 < 2^(d+1)` for `2 > 1`.
      exact Nat.le_of_lt (Nat.lt_pow_self (a := (2 : ℕ)) (by decide : 1 < (2 : ℕ)))

lemma d_rpow_three_tenths_le_two_pow {d : ℕ} (hd_pos : 0 < d) :
    (d : ℝ) ^ ((3 : ℝ) / 10) ≤ (2 : ℝ) ^ d := by
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
  have h310_le_one : ((3 : ℝ) / 10) ≤ (1 : ℝ) := by norm_num
  have hpow_le : (d : ℝ) ^ ((3 : ℝ) / 10) ≤ (d : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd_ge_one h310_le_one
  have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    have hn : d ≤ 2 ^ d := nat_le_two_pow d
    have : (d : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hn
    simpa using this
  exact le_trans hpow_le (by simpa [Real.rpow_one] using hd_le)

lemma d_rpow_seven_twentieth_le_two_pow {d : ℕ} (hd_pos : 0 < d) :
    (d : ℝ) ^ ((7 : ℝ) / 20) ≤ (2 : ℝ) ^ d := by
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
  have h720_le_one : ((7 : ℝ) / 20) ≤ (1 : ℝ) := by norm_num
  have hpow_le : (d : ℝ) ^ ((7 : ℝ) / 20) ≤ (d : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd_ge_one h720_le_one
  have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ d := by
    have hn : d ≤ 2 ^ d := nat_le_two_pow d
    exact_mod_cast hn
  exact le_trans (by simpa [Real.rpow_one] using hpow_le) hd_le

lemma d_rpow_one_half_ge_one {d : ℕ} (hd_pos : 0 < d) :
    (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) := by
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
  exact Real.one_le_rpow hd_ge_one (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ))

lemma sigmaPaper_nonneg
    {p τ : ℝ} {n d : ℕ}
    (hτ_nonneg : 0 ≤ τ) :
    0 ≤ sigmaPaper p d τ n := by
  have hρ0 : 0 ≤ replaceOnK p :=
    le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (one_le_replaceOnK (p0 := p))
  have hn0 : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  have hd0 : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  dsimp [sigmaPaper]
  have hmid_nonneg :
      0 ≤ (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    have hτterm : 0 ≤ τ ^ ((1 : ℝ) / 12) := Real.rpow_nonneg hτ_nonneg _
    have hnterm : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) := Real.rpow_nonneg hn0 _
    exact Real.rpow_nonneg (add_nonneg hτterm hnterm) _
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg hρ0 _) hmid_nonneg)
    (Real.rpow_nonneg hd0 _)

lemma sigmaPaper_le_paperRate
    {p τ : ℝ} {n d : ℕ}
    (hd_pos : 0 < d) (hτ_nonneg : 0 ≤ τ) :
    sigmaPaper p d τ n ≤ paperRate p τ n d := by
  have hd_sqrt_ge_one : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 2) :=
    d_rpow_one_half_ge_one (d := d) hd_pos
  have hσ_nonneg : 0 ≤ sigmaPaper p d τ n :=
    sigmaPaper_nonneg (p := p) (τ := τ) (n := n) (d := d) hτ_nonneg
  have hσ_le : sigmaPaper p d τ n ≤ sigmaPaper p d τ n * (d : ℝ) ^ ((1 : ℝ) / 2) :=
    self_le_mul_of_one_le_of_nonneg hσ_nonneg hd_sqrt_ge_one
  have hσ_mul :
      sigmaPaper p d τ n * (d : ℝ) ^ ((1 : ℝ) / 2) ≤ paperRate p τ n d := by
    simpa [paperRate, mul_assoc, mul_left_comm, mul_comm] using
      (sigmaPaper_mul_d_rpow_one_half_le_paperRate (p := p) (τ := τ) (n := n) (d := d)
        hd_pos hτ_nonneg)
  exact le_trans hσ_le hσ_mul

/-! ### Bounds in `δ` under the parameter regime -/

lemma replaceOnK_rpow_d_div_five_mul_Ip_rpow_neg_d_div_sixty_le_inv_two_pow
    {p Ip : ℝ} {d : ℕ}
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60)) :
    (replaceOnK p) ^ ((d : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) ≤ (1 : ℝ) / (2 : ℝ) ^ d := by
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
  have hρ_nonneg : 0 ≤ replaceOnK p :=
    le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (one_le_replaceOnK (p0 := p))
  -- First, `ρ^(1/5) ≤ Ip^(1/60)/2`.
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hρ1 :
      (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60) / 2 := by
    have := mul_le_mul_of_nonneg_left hIp_big (le_of_lt hhalf_pos)
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  -- Raise to `d` (Nat power) and rewrite as `ρ^(d/5) ≤ Ip^(d/60) / 2^d`.
  have hρpow :
      (replaceOnK p) ^ ((d : ℝ) / 5) ≤ (Ip ^ ((d : ℝ) / 60)) / (2 : ℝ) ^ d := by
    have hbase_nonneg : 0 ≤ (replaceOnK p) ^ ((1 : ℝ) / 5) := Real.rpow_nonneg hρ_nonneg _
    have hpow := pow_le_pow_left₀ hbase_nonneg hρ1 d
    have hL :
        ((replaceOnK p) ^ ((1 : ℝ) / 5)) ^ d = (replaceOnK p) ^ ((d : ℝ) / 5) := by
      -- `a^d = a^(d:ℝ)` then commute via `rpow_mul`.
      have := (Real.rpow_natCast ((replaceOnK p) ^ ((1 : ℝ) / 5)) d)
      have h0 :
          ((replaceOnK p) ^ ((1 : ℝ) / 5)) ^ d = ((replaceOnK p) ^ ((1 : ℝ) / 5)) ^ (d : ℝ) := by
        simp
      -- Now `((x^a)^(d:ℝ)) = x^(a*d)`.
      have h1 :
          ((replaceOnK p) ^ ((1 : ℝ) / 5)) ^ (d : ℝ) = (replaceOnK p) ^ (((1 : ℝ) / 5) * (d : ℝ)) := by
        simpa using
          (Real.rpow_mul (hx := hρ_nonneg) (x := replaceOnK p) (y := ((1 : ℝ) / 5)) (z := (d : ℝ))).symm
      calc
        ((replaceOnK p) ^ ((1 : ℝ) / 5)) ^ d
            = (replaceOnK p) ^ (((1 : ℝ) / 5) * (d : ℝ)) := by simpa [h0] using h1
        _ = (replaceOnK p) ^ ((d : ℝ) / 5) := by ring_nf
    have hR :
        (Ip ^ ((1 : ℝ) / 60) / 2) ^ d = (Ip ^ ((d : ℝ) / 60)) / (2 : ℝ) ^ d := by
      have hIp0 : 0 ≤ Ip := hIp_nonneg
      have h0 : (Ip ^ ((1 : ℝ) / 60)) ^ d = Ip ^ ((d : ℝ) / 60) := by
        calc
          (Ip ^ ((1 : ℝ) / 60)) ^ d
              = (Ip ^ ((1 : ℝ) / 60)) ^ (d : ℝ) := by
                  simp
          _ = Ip ^ (((1 : ℝ) / 60) * (d : ℝ)) := by
                simpa using
                  (Real.rpow_mul (hx := hIp0) (x := Ip) (y := ((1 : ℝ) / 60)) (z := (d : ℝ))).symm
          _ = Ip ^ ((d : ℝ) / 60) := by ring_nf
      have h0' : (Ip ^ ((60 : ℝ)⁻¹)) ^ d = Ip ^ ((d : ℝ) / 60) := by
        simpa [one_div] using h0
      calc
        (Ip ^ ((1 : ℝ) / 60) / 2) ^ d = (Ip ^ ((1 : ℝ) / 60)) ^ d / (2 : ℝ) ^ d := by
          simp [div_pow]
        _ = (Ip ^ ((d : ℝ) / 60)) / (2 : ℝ) ^ d := by simp [h0']
    calc
      (replaceOnK p) ^ ((d : ℝ) / 5)
          = ((replaceOnK p) ^ ((1 : ℝ) / 5)) ^ d := by simpa using hL.symm
      _ ≤ (Ip ^ ((1 : ℝ) / 60) / 2) ^ d := hpow
      _ = (Ip ^ ((d : ℝ) / 60)) / (2 : ℝ) ^ d := hR
  -- Multiply by `Ip^(-d/60)` and cancel inside `simp` below.
  calc
    (replaceOnK p) ^ ((d : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60)
        ≤ ((Ip ^ ((d : ℝ) / 60)) / (2 : ℝ) ^ d) * Ip ^ (-(d : ℝ) / 60) := by
            exact mul_le_mul_of_nonneg_right hρpow (Real.rpow_nonneg hIp_nonneg _)
    _ = (1 : ℝ) / (2 : ℝ) ^ d := by
          -- `Ip^(d/60) * Ip^(-(d/60)) = 1`, then cancel.
          have hIp_pos : 0 < Ip := lt_of_lt_of_le (by norm_num) hIp_ge_one
          set a : ℝ := (d : ℝ) / 60
          have hexp' : (-(d : ℝ) / 60) = -a := by
            -- `-(d/60)` vs `(-d)/60`.
            dsimp [a]
            ring_nf
          have hprod : Ip ^ a * Ip ^ (-a) = (1 : ℝ) := by
            have hadd := Real.rpow_add (hx := hIp_pos) (x := Ip) (y := a) (z := -a)
            have hexp : a + (-a) = 0 := by ring
            simpa [hexp, Real.rpow_zero] using hadd.symm
          calc
            ((Ip ^ ((d : ℝ) / 60)) / (2 : ℝ) ^ d) * Ip ^ (-(d : ℝ) / 60)
                = ((Ip ^ a) / (2 : ℝ) ^ d) * Ip ^ (-a) := by simp [a, hexp']
            _ = ((Ip ^ a) * Ip ^ (-a)) / (2 : ℝ) ^ d := by
                  simp [div_eq_mul_inv, mul_assoc, mul_comm]
            _ = (1 : ℝ) / (2 : ℝ) ^ d := by simp [hprod]

lemma paperRegime_tau_rpow_one_thirtieth_le
    {d : ℕ} {τ δ K Ip : ℝ}
    (hτ_nonneg : 0 ≤ τ)
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hτ_paper : τ ≤ Ip ^ (-(d : ℝ)) * δ ^ K) :
    τ ^ ((1 : ℝ) / 30) ≤ Ip ^ (-(d : ℝ) / 30) * δ ^ (K / 30) := by
  have hτ_term' :=
    paperRegimeTauRpowLe (d := d) (τ := τ) (δ := δ) (K := K) (Ip := Ip)
      (a := (1 : ℝ) / 30)
      (by positivity : 0 ≤ ((1 : ℝ) / 30)) hδ_pos hIp_ge_one hτ_nonneg hτ_paper
  have hτ_term'' :
      τ ^ ((1 : ℝ) / 30) ≤ Ip ^ (-((d : ℝ) * ((1 : ℝ) / 30))) *
          δ ^ (K * ((1 : ℝ) / 30)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hτ_term'
  convert hτ_term'' using 1
  · ring_nf

lemma paperRegime_nat_rpow_neg_one_sixtieth_le
    {n d : ℕ} {δ K Ip : ℝ}
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ K ≤ (n : ℝ)) :
    (n : ℝ) ^ (-(1 : ℝ) / 60) ≤ δ ^ (K / 60) * Ip ^ (-(d : ℝ) / 60) := by
  have hn_term' :
      (n : ℝ) ^ (-((1 : ℝ) / 60)) ≤ δ ^ (K * ((1 : ℝ) / 60)) *
          Ip ^ (-((d : ℝ) * ((1 : ℝ) / 60))) := by
    simpa [mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using
      (paperRegimeNRpowNegLe (n := n) (d := d) (δ := δ) (K := K) (Ip := Ip)
        (a := (1 : ℝ) / 60) (by positivity : 0 ≤ ((1 : ℝ) / 60))
        hδ_pos hIp_ge_one hn_paper)
  convert hn_term' using 1
  · ring_nf
  · ring_nf

lemma delta_rpow_K_div_sixty_le_self
    {δ K : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hK_ge : (60 : ℝ) ≤ K) :
    δ ^ (K / 60) ≤ δ := by
  simpa [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one (one_le_K_div_sixty hK_ge))

lemma delta_rpow_K_div_thirty_le_self
    {δ K : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hK_ge : (60 : ℝ) ≤ K) :
    δ ^ (K / 30) ≤ δ := by
  simpa [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one (one_le_K_div_thirty hK_ge))

lemma Ip_rpow_neg_d_div_thirty_le_neg_d_div_sixty
    {d : ℕ} {Ip : ℝ}
    (hIp_ge_one : (1 : ℝ) ≤ Ip) :
    Ip ^ (-(d : ℝ) / 30) ≤ Ip ^ (-(d : ℝ) / 60) := by
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
  have hexp : (-(d : ℝ) / 30) ≤ (-(d : ℝ) / 60) := by
    simpa [neg_div] using neg_div_thirty_le_neg_div_sixty hd_nonneg
  exact Real.rpow_le_rpow_of_exponent_le hIp_ge_one hexp

lemma two_pow_le_Ip_rpow_d_div_sixty_of_hIp_big
    {d : ℕ} {p Ip : ℝ}
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60)) :
    (2 : ℝ) ^ d ≤ Ip ^ ((d : ℝ) / 60) := by
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
  have hIp_60_ge_two : (2 : ℝ) ≤ Ip ^ ((1 : ℝ) / 60) :=
    two_le_Ip_rpow_one_sixtieth_of_hIp_big hIp_big
  have hpow : (2 : ℝ) ^ d ≤ (Ip ^ ((1 : ℝ) / 60)) ^ d :=
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) hIp_60_ge_two d
  have hR : (Ip ^ ((1 : ℝ) / 60)) ^ d = Ip ^ ((d : ℝ) / 60) := by
    calc
      (Ip ^ ((1 : ℝ) / 60)) ^ d = (Ip ^ ((1 : ℝ) / 60)) ^ (d : ℝ) := by
            simp
      _ = Ip ^ (((1 : ℝ) / 60) * (d : ℝ)) := by
            simpa using
              (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := ((1 : ℝ) / 60)) (z := (d : ℝ))).symm
      _ = Ip ^ ((d : ℝ) * ((1 : ℝ) / 60)) := by simp [mul_comm]
      _ = Ip ^ ((d : ℝ) / 60) := by simp [div_eq_mul_inv]
  exact le_trans hpow (le_of_eq hR)

lemma rpow_mul_nat_neg_comm_cancel
    {x a : ℝ} {d : ℕ}
    (hx : 0 < x) :
    x ^ (a * (d : ℝ)) * x ^ (-((d : ℝ) * a)) = 1 := by
  have hadd := Real.rpow_add (hx := hx) (x := x) (y := a * (d : ℝ))
    (z := (-((d : ℝ) * a)))
  have hexp : a * (d : ℝ) + (-(a * (d : ℝ))) = 0 := by ring
  simpa [mul_comm, hexp] using hadd.symm

lemma paperRate_middle_sum_le_of_paperRegime
    {n d : ℕ} {τ δ K Ip : ℝ}
    (hτ_nonneg : 0 ≤ τ)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hK_ge : (60 : ℝ) ≤ K)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hτ_paper : τ ≤ Ip ^ (-(d : ℝ)) * δ ^ K)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ K ≤ (n : ℝ)) :
    τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60) ≤
      (2 : ℝ) * δ * Ip ^ (-(d : ℝ) / 60) := by
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hτ_term :
      τ ^ ((1 : ℝ) / 30) ≤ Ip ^ (-(d : ℝ) / 30) * δ ^ (K / 30) :=
    paperRegime_tau_rpow_one_thirtieth_le (d := d) (τ := τ) (δ := δ) (K := K) (Ip := Ip)
      hτ_nonneg hδ_pos hIp_ge_one hτ_paper
  have hn_term :
      (n : ℝ) ^ (-(1 : ℝ) / 60) ≤ δ ^ (K / 60) * Ip ^ (-(d : ℝ) / 60) :=
    paperRegime_nat_rpow_neg_one_sixtieth_le (n := n) (d := d) (δ := δ) (K := K) (Ip := Ip)
      hδ_pos hIp_ge_one hn_paper
  have hδK60_le : δ ^ (K / 60) ≤ δ :=
    delta_rpow_K_div_sixty_le_self hδ_pos hδ_le_one hK_ge
  have hδK30_le : δ ^ (K / 30) ≤ δ :=
    delta_rpow_K_div_thirty_le_self hδ_pos hδ_le_one hK_ge
  have hIp_pow_mono :
      Ip ^ (-(d : ℝ) / 30) ≤ Ip ^ (-(d : ℝ) / 60) :=
    Ip_rpow_neg_d_div_thirty_le_neg_d_div_sixty (d := d) (Ip := Ip) hIp_ge_one
  have hτ' : τ ^ ((1 : ℝ) / 30) ≤ δ * Ip ^ (-(d : ℝ) / 60) := by
    calc
      τ ^ ((1 : ℝ) / 30) ≤ Ip ^ (-(d : ℝ) / 30) * δ ^ (K / 30) := hτ_term
      _ ≤ Ip ^ (-(d : ℝ) / 60) * δ := by
            have hδ_nonneg' : 0 ≤ δ ^ (K / 30) := Real.rpow_nonneg hδ_nonneg _
            have hIp_nonneg' : 0 ≤ Ip ^ (-(d : ℝ) / 60) := Real.rpow_nonneg hIp_nonneg _
            have hmul : Ip ^ (-(d : ℝ) / 30) * δ ^ (K / 30) ≤
                Ip ^ (-(d : ℝ) / 60) * δ :=
              mul_le_mul hIp_pow_mono hδK30_le hδ_nonneg' hIp_nonneg'
            simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
      _ = δ * Ip ^ (-(d : ℝ) / 60) := by ring
  have hn' : (n : ℝ) ^ (-(1 : ℝ) / 60) ≤ δ * Ip ^ (-(d : ℝ) / 60) := by
    calc
      (n : ℝ) ^ (-(1 : ℝ) / 60) ≤ δ ^ (K / 60) * Ip ^ (-(d : ℝ) / 60) := hn_term
      _ ≤ δ * Ip ^ (-(d : ℝ) / 60) := by
            have hIp_nonneg' : 0 ≤ Ip ^ (-(d : ℝ) / 60) := Real.rpow_nonneg hIp_nonneg _
            have hmul : δ ^ (K / 60) * Ip ^ (-(d : ℝ) / 60) ≤
                δ * Ip ^ (-(d : ℝ) / 60) :=
              mul_le_mul_of_nonneg_right hδK60_le hIp_nonneg'
            simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  have hadd : τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60) ≤
      δ * Ip ^ (-(d : ℝ) / 60) + δ * Ip ^ (-(d : ℝ) / 60) :=
    add_le_add hτ' hn'
  calc
    τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60)
        ≤ δ * Ip ^ (-(d : ℝ) / 60) + δ * Ip ^ (-(d : ℝ) / 60) := hadd
    _ = (2 : ℝ) * δ * Ip ^ (-(d : ℝ) / 60) := by ring

lemma paperRate_product_le_one_of_paperRegime
    {d : ℕ} {p Ip : ℝ}
    (hd_pos : 0 < d)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60)) :
    (replaceOnK p) ^ ((d : ℝ) / 5) * (d : ℝ) ^ ((3 : ℝ) / 10) *
        Ip ^ (-(d : ℝ) / 60) ≤ 1 := by
  have hρIp :
      (replaceOnK p) ^ ((d : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) ≤ (1 : ℝ) / (2 : ℝ) ^ d :=
    replaceOnK_rpow_d_div_five_mul_Ip_rpow_neg_d_div_sixty_le_inv_two_pow
      (p := p) (Ip := Ip) (d := d) hIp_ge_one hIp_big
  have hd310 : (d : ℝ) ^ ((3 : ℝ) / 10) ≤ (2 : ℝ) ^ d :=
    d_rpow_three_tenths_le_two_pow (d := d) hd_pos
  have h2d_pos : 0 < (2 : ℝ) ^ d := by positivity
  have hInv : (1 : ℝ) / (2 : ℝ) ^ d * (2 : ℝ) ^ d = (1 : ℝ) := by
    field_simp [ne_of_gt h2d_pos]
  have hA : (replaceOnK p) ^ ((d : ℝ) / 5) * Ip ^ (-(d : ℝ) / 60) *
        (d : ℝ) ^ ((3 : ℝ) / 10) ≤ ((1 : ℝ) / (2 : ℝ) ^ d) * (2 : ℝ) ^ d := by
    have hB := mul_le_mul hρIp hd310 (by positivity) (by positivity)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hB
  simpa [mul_assoc, mul_left_comm, mul_comm, hInv] using le_trans hA (le_of_eq hInv)

lemma paperRate_le_two_mul_delta_of_sum_product
    {n d : ℕ} {p τ δ Ip : ℝ}
    (hδ_nonneg : 0 ≤ δ)
    (hsum :
      τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60) ≤
        (2 : ℝ) * δ * Ip ^ (-(d : ℝ) / 60))
    (hprod :
      (replaceOnK p) ^ ((d : ℝ) / 5) * (d : ℝ) ^ ((3 : ℝ) / 10) *
        Ip ^ (-(d : ℝ) / 60) ≤ 1) :
    paperRate p τ n d ≤ (2 : ℝ) * δ := by
  have hρ_nonneg : 0 ≤ (replaceOnK p) ^ ((d : ℝ) / 5) := by
    have hρ0 : 0 ≤ replaceOnK p :=
      le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (one_le_replaceOnK (p0 := p))
    exact Real.rpow_nonneg hρ0 _
  have hd_nonneg : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 10) :=
    Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le d)) _
  have hmain :
      paperRate p τ n d ≤ (replaceOnK p) ^ ((d : ℝ) / 5) *
          ((2 : ℝ) * δ * Ip ^ (-(d : ℝ) / 60)) *
        (d : ℝ) ^ ((3 : ℝ) / 10) := by
    dsimp [paperRate]
    have := mul_le_mul_of_nonneg_left hsum hρ_nonneg
    have := mul_le_mul_of_nonneg_right this hd_nonneg
    simpa [mul_assoc, mul_left_comm, mul_comm] using this
  calc
    paperRate p τ n d
        ≤ (replaceOnK p) ^ ((d : ℝ) / 5) * ((2 : ℝ) * δ * Ip ^ (-(d : ℝ) / 60)) *
            (d : ℝ) ^ ((3 : ℝ) / 10) := hmain
    _ = (2 : ℝ) * δ *
          ((replaceOnK p) ^ ((d : ℝ) / 5) * (d : ℝ) ^ ((3 : ℝ) / 10) *
            Ip ^ (-(d : ℝ) / 60)) := by
          ring_nf
    _ ≤ (2 : ℝ) * δ * 1 := by
          have htwo_delta_nonneg : 0 ≤ (2 : ℝ) * δ :=
            mul_nonneg (by norm_num) hδ_nonneg
          exact mul_le_mul_of_nonneg_left hprod htwo_delta_nonneg
    _ = (2 : ℝ) * δ := by ring

/-- Under `τ ≤ Ip^{-d} δ^K`, `Ip^d / δ^K ≤ n`, `0 < δ ≤ 1`, `K ≥ 60`, `d > 0` and
`2 K(p)^{1/5} ≤ Ip^{1/60}` (with `K(p) = replaceOnK p`), the rate `paperRate p τ n d` is at
most `2δ`. -/
lemma paperRate_le_two_mul_delta_of_paperRegime
    {n d : ℕ} {p τ δ K Ip : ℝ}
    (hd_pos : 0 < d)
    (hτ_nonneg : 0 ≤ τ)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hK_ge : (60 : ℝ) ≤ K)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hτ_paper : τ ≤ Ip ^ (-(d : ℝ)) * δ ^ K)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ K ≤ (n : ℝ)) :
    paperRate p τ n d ≤ (2 : ℝ) * δ := by
  have hsum :
      τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60) ≤
        (2 : ℝ) * δ * Ip ^ (-(d : ℝ) / 60) :=
    paperRate_middle_sum_le_of_paperRegime (n := n) (d := d) (τ := τ)
      (δ := δ) (K := K) (Ip := Ip)
      hτ_nonneg hδ_pos hδ_le_one hK_ge hIp_ge_one hτ_paper hn_paper
  have hprod :
      (replaceOnK p) ^ ((d : ℝ) / 5) * (d : ℝ) ^ ((3 : ℝ) / 10) *
        Ip ^ (-(d : ℝ) / 60) ≤ 1 :=
    paperRate_product_le_one_of_paperRegime (d := d) (p := p) (Ip := Ip)
      hd_pos hIp_ge_one hIp_big
  exact paperRate_le_two_mul_delta_of_sum_product (n := n) (d := d) (p := p)
    (τ := τ) (δ := δ) (Ip := Ip) (le_of_lt hδ_pos) hsum hprod

/-- Under the same assumptions as `paperRate_le_two_mul_delta_of_paperRegime`, the cutoff width
`sigmaPaper p d τ n` is at most `2δ`. -/
lemma sigmaPaper_le_two_mul_delta_of_paperRegime
    {n d : ℕ} {p τ δ K Ip : ℝ}
    (hd_pos : 0 < d)
    (hτ_nonneg : 0 ≤ τ)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hK_ge : (60 : ℝ) ≤ K)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hτ_paper : τ ≤ Ip ^ (-(d : ℝ)) * δ ^ K)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ K ≤ (n : ℝ)) :
    sigmaPaper p d τ n ≤ (2 : ℝ) * δ := by
  have hrate :
      paperRate p τ n d ≤ (2 : ℝ) * δ :=
    paperRate_le_two_mul_delta_of_paperRegime (n := n) (d := d) (p := p) (τ := τ) (δ := δ) (K := K) (Ip := Ip)
      hd_pos hτ_nonneg hδ_pos hδ_le_one hK_ge hIp_ge_one hIp_big hτ_paper hn_paper
  exact le_trans (sigmaPaper_le_paperRate (p := p) (τ := τ) (n := n) (d := d) hd_pos hτ_nonneg)
    hrate

/-- Under `Ip^d / δ^K ≤ n`, `0 < δ ≤ 1`, `K ≥ 60`, `d > 0` and `2 K(p)^{1/5} ≤ Ip^{1/60}`,
`d^{7/20} · n^{-23/240} ≤ δ`. -/
lemma d_rpow_seven_twentieth_mul_n_rpow_neg_le_delta_of_paperRegime
    {n d : ℕ} {p δ K Ip : ℝ}
    (hd_pos : 0 < d)
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hK_ge : (60 : ℝ) ≤ K)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hIp_big : (2 : ℝ) * (replaceOnK p) ^ ((1 : ℝ) / 5) ≤ Ip ^ ((1 : ℝ) / 60))
    (hn_paper : Ip ^ (d : ℝ) / δ ^ K ≤ (n : ℝ)) :
    (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240) ≤ δ := by
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)

  -- Abbreviate the exponent `α = 23/240`.
  set α : ℝ := (23 : ℝ) / 240
  have hα_nonneg : 0 ≤ α := by
    dsimp [α]; positivity

  have hIp_pos : 0 < Ip := lt_of_lt_of_le (by norm_num) hIp_ge_one
  have hn_term :
      (n : ℝ) ^ (-α) ≤ δ ^ (K * α) * Ip ^ (-((d : ℝ) * α)) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (paperRegimeNRpowNegLe (n := n) (d := d) (δ := δ) (K := K) (Ip := Ip) (a := α)
        hα_nonneg hδ_pos hIp_ge_one hn_paper)

  -- Bound `d^(7/20) ≤ Ip^(α*d)` using `hIp_big`.
  have hd_rpow_le_two_pow : (d : ℝ) ^ ((7 : ℝ) / 20) ≤ (2 : ℝ) ^ d :=
    d_rpow_seven_twentieth_le_two_pow (d := d) hd_pos
  have h2pow_le_d60 : (2 : ℝ) ^ d ≤ Ip ^ ((d : ℝ) / 60) :=
    two_pow_le_Ip_rpow_d_div_sixty_of_hIp_big (d := d) (p := p) (Ip := Ip)
      hIp_ge_one hIp_big
  have h2pow_le : (2 : ℝ) ^ d ≤ Ip ^ (α * (d : ℝ)) := by
    have hexp : (d : ℝ) / 60 ≤ α * (d : ℝ) := by
      -- since `α = 23/240 ≥ 1/60`
      have hcoef : (1 / 60 : ℝ) ≤ α := by
        dsimp [α]
        norm_num
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (mul_le_mul_of_nonneg_right hcoef hd_nonneg)
    have := Real.rpow_le_rpow_of_exponent_le hIp_ge_one hexp
    exact le_trans h2pow_le_d60 this
  have hd_rpow_le_Ip : (d : ℝ) ^ ((7 : ℝ) / 20) ≤ Ip ^ (α * (d : ℝ)) :=
    le_trans hd_rpow_le_two_pow h2pow_le

  -- Combine, cancel the `Ip`-factor, and bound by `δ`.
  have hmain0 :
      (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-α) ≤
        (d : ℝ) ^ ((7 : ℝ) / 20) * (δ ^ (K * α) * Ip ^ (-((d : ℝ) * α))) := by
    exact mul_le_mul_of_nonneg_left hn_term (Real.rpow_nonneg (by positivity : 0 ≤ (d : ℝ)) _)
  have hcancel :
      Ip ^ (α * (d : ℝ)) * Ip ^ (-((d : ℝ) * α)) = 1 := by
    exact rpow_mul_nat_neg_comm_cancel (x := Ip) (a := α) (d := d) hIp_pos
  have hδexp_ge_one : (1 : ℝ) ≤ K * α := by
    dsimp [α]
    exact K_mul_twenty_three_div_two_forty_ge_one hK_ge
  have hδ_final : δ ^ (K * α) ≤ δ := by
    simpa [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one hδexp_ge_one)
  have hnexp : (n : ℝ) ^ (-(23 : ℝ) / 240) = (n : ℝ) ^ (-α) := by
    refine congrArg (fun t : ℝ => (n : ℝ) ^ t) ?_
    dsimp [α]
    ring
  calc
    (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240)
        = (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-α) := by
            -- avoid `simp` producing side-goals around `(-23)/240` vs `-(23/240)`
            simp [hnexp]
    _ ≤ (d : ℝ) ^ ((7 : ℝ) / 20) * (δ ^ (K * α) * Ip ^ (-((d : ℝ) * α))) := hmain0
    _ ≤ Ip ^ (α * (d : ℝ)) * (δ ^ (K * α) * Ip ^ (-((d : ℝ) * α))) := by
          have hnonneg : 0 ≤ δ ^ (K * α) * Ip ^ (-((d : ℝ) * α)) := by
            exact mul_nonneg (Real.rpow_nonneg hδ_nonneg _) (Real.rpow_nonneg hIp_nonneg _)
          exact mul_le_mul_of_nonneg_right hd_rpow_le_Ip hnonneg
    _ = δ ^ (K * α) * (Ip ^ (α * (d : ℝ)) * Ip ^ (-((d : ℝ) * α))) := by
          ac_rfl
    _ = δ ^ (K * α) := by
          -- Cancel the `Ip`-factor.
          simp [hcancel]
    _ ≤ δ := hδ_final

end
end

end

end Invariance.FKMW
