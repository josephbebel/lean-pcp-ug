import Invariance.FKMW.Sigma.Choice
import Invariance.FKMW.ParameterChoice.ChooseKDen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset

/-!
# Bounds on the denominator-smoothing term at `σ = sigmaPaper`

This file bounds the quantity `x = xDenOf n σ = (√n / σ)^{1/4}` at the cutoff width
`σ = sigmaPaper p d τ n` of the proof of the invariance theorem of Filmus–Kindler–Mossel–Wimmer.
The input is the elementary bound `1/σ ≤ d^{1/5} n^{1/60}`, obtained by discarding the factor
`ρ_p^{d/5} ≥ 1` and the summand `τ^{1/12}`. It gives `x ≤ d^{1/20} n^{31/240}`, and the main
result `xDenOf_pow_seven_div_n_sigmaPaper_le`: `x⁷ / n ≤ d^{7/20} n^{-23/240}`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

private lemma rpow_neg_le_one_of_one_le {x a : ℝ} (hx : (1 : ℝ) ≤ x) (ha : a ≤ 0) :
    x ^ a ≤ 1 := by
  have := Real.rpow_le_rpow_of_exponent_le hx ha
  simpa using (le_trans this (by simp))

lemma pow_le_pow_of_le_left_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    x ^ k ≤ y ^ k := by
  induction k with
  | zero =>
      simp
  | succ k ih =>
      have hy : 0 ≤ y := le_trans hx hxy
      simpa [pow_succ, mul_assoc] using
        (mul_le_mul ih hxy hx (pow_nonneg hy k))

lemma inv_sigmaPaper_le_d_rpow_mul_n_rpow
    {p τ : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d) (hτ_nonneg : 0 ≤ τ) :
    (1 / Invariance.FKMW.sigmaPaper p d τ n : ℝ) ≤
      (d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
  have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p := le_trans (by norm_num : (0 : ℝ) ≤ 1) hρ_ge_one

  set s : ℝ := τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)
  have hs_pos : 0 < s := by
    have hn_term_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / 24) := by
      simpa using Real.rpow_pos_of_pos hn_posR (-(1 : ℝ) / 24)
    have hτ_term_nonneg : 0 ≤ τ ^ ((1 : ℝ) / 12) := by
      simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12)
    have hle :
        (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) := by
      simpa using
        (le_add_of_nonneg_left (a := (n : ℝ) ^ (-(1 : ℝ) / 24)) (b := τ ^ ((1 : ℝ) / 12)) hτ_term_nonneg)
    exact lt_of_lt_of_le (by simpa [s, zero_add] using hn_term_pos) (by simpa [s] using hle)
  -- Expand `1 / sigmaPaper` and bound each inverse factor separately.
  have hσ :
      (1 / Invariance.FKMW.sigmaPaper p d τ n : ℝ)
          =
        (d : ℝ) ^ ((1 : ℝ) / 5) *
          ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
          (s ^ ((2 : ℝ) / 5))⁻¹ := by
    simp [Invariance.FKMW.sigmaPaper, s, div_eq_mul_inv, mul_left_comm, mul_comm]

  -- `(replaceOnK p)^(d/5) ≥ 1`, hence its inverse is `≤ 1`.
  have hρpow_ge_one :
      (1 : ℝ) ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by
    have hd_nonneg : 0 ≤ (d : ℝ) / 5 := by
      have : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    exact Real.one_le_rpow hρ_ge_one hd_nonneg
  have hρinv_le_one :
      ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ ≤ (1 : ℝ) :=
    inv_le_one_of_one_le₀ hρpow_ge_one

  -- Since `s ≥ n^{-1/24}`, we have `s^(2/5) ≥ (n^{-1/24})^(2/5)`, hence inverses reverse.
  have hτ_term_nonneg : 0 ≤ τ ^ ((1 : ℝ) / 12) := by
    simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12)
  have hbase_le : (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ s := by
    have : (n : ℝ) ^ (-(1 : ℝ) / 24) ≤ τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) :=
      le_add_of_nonneg_left (a := (n : ℝ) ^ (-(1 : ℝ) / 24)) (b := τ ^ ((1 : ℝ) / 12)) hτ_term_nonneg
    simpa [s] using this
  have hn_term_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / 24) := by
    simpa using Real.rpow_pos_of_pos hn_posR (-(1 : ℝ) / 24)
  have hpow_le :
      ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) ≤ s ^ ((2 : ℝ) / 5) := by
    have hbase_nonneg : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) := Real.rpow_nonneg hn_nonneg _
    have he_nonneg : 0 ≤ ((2 : ℝ) / 5) := by norm_num
    exact Real.rpow_le_rpow hbase_nonneg hbase_le he_nonneg
  have hpow_pos : 0 < ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    simpa using Real.rpow_pos_of_pos hn_term_pos ((2 : ℝ) / 5)
  have hs_inv_le :
      (s ^ ((2 : ℝ) / 5))⁻¹ ≤ (((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5))⁻¹ := by
    have h := one_div_le_one_div_of_le hpow_pos hpow_le
    simpa [one_div] using h
  -- `((n^{-1/24})^{2/5})⁻¹ = n^{1/60}`.
  have hs_inv_simp :
      (((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5))⁻¹ = (n : ℝ) ^ ((1 : ℝ) / 60) := by
    have hmul : (-(1 : ℝ) / 24) * ((2 : ℝ) / 5) = (-(1 : ℝ) / 60) := by ring_nf
    have hpow :
        ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) = (n : ℝ) ^ (-(1 : ℝ) / 60) := by
      simpa [hmul] using
        (Real.rpow_mul (hx := hn_nonneg) (x := (n : ℝ)) (y := (-(1 : ℝ) / 24)) (z := ((2 : ℝ) / 5))).symm
    have hn_inv : ((n : ℝ) ^ (-(1 : ℝ) / 60))⁻¹ = (n : ℝ) ^ ((1 : ℝ) / 60) := by
      have h := Real.rpow_neg (x := (n : ℝ)) (hx := hn_nonneg) ((1 : ℝ) / 60)
      have h' := congrArg (fun t : ℝ => t⁻¹) h
      have hdiv : ((1 : ℝ) / 60) = ((60 : ℝ)⁻¹) := by ring_nf
      have hdivneg : (-(1 : ℝ) / 60) = (-((60 : ℝ)⁻¹)) := by ring_nf
      simpa [inv_inv, hdiv, hdivneg] using h'
    simp [hpow, hn_inv]

  have hs_inv_le' : (s ^ ((2 : ℝ) / 5))⁻¹ ≤ (n : ℝ) ^ ((1 : ℝ) / 60) := by
    simpa [hs_inv_simp] using hs_inv_le

  calc
    (1 / Invariance.FKMW.sigmaPaper p d τ n : ℝ)
        = (d : ℝ) ^ ((1 : ℝ) / 5) *
            ((CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5))⁻¹ *
            (s ^ ((2 : ℝ) / 5))⁻¹ := by simp [hσ, mul_assoc]
    _ ≤ (d : ℝ) ^ ((1 : ℝ) / 5) * (1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 60) := by
          gcongr
    _ = (d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60) := by ring

lemma xDenOf_sigmaPaper_le_d_rpow_mul_n_rpow
    {p τ : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d) (hτ_nonneg : 0 ≤ τ) :
    xDenOf n (Invariance.FKMW.sigmaPaper p d τ n) ≤
      (d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  set σ : ℝ := Invariance.FKMW.sigmaPaper p d τ n
  have hσ_pos : 0 < σ := Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τ) (n := n) (d := d)
    hn_pos hd_pos hτ_nonneg
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos

  -- First bound `1/σ`.
  have hinvσ :
      (1 / σ : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60) := by
    simpa [σ] using inv_sigmaPaper_le_d_rpow_mul_n_rpow (p := p) (τ := τ) (n := n) (d := d)
      hn_pos hd_pos hτ_nonneg

  -- Then bound the inner argument `u := (sqrt n) / σ`.
  set u : ℝ := Real.sqrt (n : ℝ) / σ
  have hu_nonneg : 0 ≤ u := by
    have : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    exact div_nonneg this hσ_nonneg
  have hu_le :
      u ≤ (d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((31 : ℝ) / 60) := by
    have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 2) := by
      simp [Real.sqrt_eq_rpow]
    have hn31 :
        (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 60) = (n : ℝ) ^ ((31 : ℝ) / 60) := by
      have hmul :
          (n : ℝ) ^ (((1 : ℝ) / 2) + ((1 : ℝ) / 60)) =
            (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 60) := by
        simpa [mul_assoc] using (Real.rpow_add hn_posR ((1 : ℝ) / 2) ((1 : ℝ) / 60))
      have hexp : ((1 : ℝ) / 2) + ((1 : ℝ) / 60) = (31 : ℝ) / 60 := by ring_nf
      calc
        (n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 60)
            = (n : ℝ) ^ (((1 : ℝ) / 2) + ((1 : ℝ) / 60)) := hmul.symm
        _ = (n : ℝ) ^ ((31 : ℝ) / 60) := by rw [hexp]
    calc
      u = Real.sqrt (n : ℝ) * (1 / σ : ℝ) := by simp [u, div_eq_mul_inv]
      _ ≤ Real.sqrt (n : ℝ) * ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 60)) := by
            gcongr
      _ = (d : ℝ) ^ ((1 : ℝ) / 5) * (Real.sqrt (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 60)) := by
            ring
      _ = (d : ℝ) ^ ((1 : ℝ) / 5) * ((n : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 60)) := by
            simp [hsqrt_eq, mul_left_comm]
      _ = (d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((31 : ℝ) / 60) := by
            exact congrArg (fun t : ℝ => (d : ℝ) ^ ((1 : ℝ) / 5) * t) hn31

  -- Push the bound through two square-roots.
  have hsqrt1 :
      Real.sqrt (Real.sqrt u) ≤ Real.sqrt (Real.sqrt ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((31 : ℝ) / 60))) := by
    have h1 : Real.sqrt u ≤ Real.sqrt ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((31 : ℝ) / 60)) :=
      Real.sqrt_le_sqrt hu_le
    exact Real.sqrt_le_sqrt h1

  have hx :
      xDenOf n σ = Real.sqrt (Real.sqrt u) := by
    simp [xDenOf, σ, u]
  -- `√√(d^{1/5} n^{31/60}) = d^{1/20} n^{31/240}`.
  have hrhs :
      Real.sqrt (Real.sqrt ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((31 : ℝ) / 60)))
        = (d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240) := by
    have hd_term_nonneg : 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 5) :=
      Real.rpow_nonneg hd_nonneg ((1 : ℝ) / 5)
    have hn_term_nonneg : 0 ≤ (n : ℝ) ^ ((31 : ℝ) / 60) :=
      Real.rpow_nonneg hn_nonneg ((31 : ℝ) / 60)
    set x : ℝ := (d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((31 : ℝ) / 60)
    have hx_nonneg : 0 ≤ x := by
      simpa [x] using (mul_nonneg hd_term_nonneg hn_term_nonneg)
    have hsqrt2 : Real.sqrt (Real.sqrt x) = x ^ ((4 : ℝ)⁻¹) := by
      have hmul : ((2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹) = ((4 : ℝ)⁻¹) := by ring_nf
      calc
        Real.sqrt (Real.sqrt x) = (x ^ ((2 : ℝ)⁻¹)) ^ ((2 : ℝ)⁻¹) := by
          simp [Real.sqrt_eq_rpow, one_div]
        _ = x ^ (((2 : ℝ)⁻¹) * ((2 : ℝ)⁻¹)) := by
          simpa using
            (Real.rpow_mul (hx := hx_nonneg) (x := x) (y := ((2 : ℝ)⁻¹)) (z := ((2 : ℝ)⁻¹))).symm
        _ = x ^ ((4 : ℝ)⁻¹) := by simp [hmul]
    have hsplit :
        x ^ ((4 : ℝ)⁻¹) =
          ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ ((4 : ℝ)⁻¹) * ((n : ℝ) ^ ((31 : ℝ) / 60)) ^ ((4 : ℝ)⁻¹) := by
      simpa [x] using (Real.mul_rpow hd_term_nonneg hn_term_nonneg (z := ((4 : ℝ)⁻¹)))
    have hd_s :
        ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ ((4 : ℝ)⁻¹) = (d : ℝ) ^ ((1 : ℝ) / 20) := by
      have hexp : ((5 : ℝ)⁻¹) * ((4 : ℝ)⁻¹) = ((20 : ℝ)⁻¹) := by ring_nf
      simpa [one_div, hexp] using
        (Real.rpow_mul (hx := hd_nonneg) (x := (d : ℝ)) (y := ((5 : ℝ)⁻¹)) (z := ((4 : ℝ)⁻¹))).symm
    have hn_s :
        ((n : ℝ) ^ ((31 : ℝ) / 60)) ^ ((4 : ℝ)⁻¹) = (n : ℝ) ^ ((31 : ℝ) / 240) := by
      have hexp : ((31 : ℝ) / 60) * ((4 : ℝ)⁻¹) = (31 : ℝ) / 240 := by ring_nf
      simpa [hexp] using
        (Real.rpow_mul (hx := hn_nonneg) (x := (n : ℝ)) (y := ((31 : ℝ) / 60)) (z := ((4 : ℝ)⁻¹))).symm
    calc
      Real.sqrt (Real.sqrt ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((31 : ℝ) / 60)))
          = Real.sqrt (Real.sqrt x) := by simp [x]
      _ = x ^ ((4 : ℝ)⁻¹) := hsqrt2
      _ = ((d : ℝ) ^ ((1 : ℝ) / 5)) ^ ((4 : ℝ)⁻¹) * ((n : ℝ) ^ ((31 : ℝ) / 60)) ^ ((4 : ℝ)⁻¹) := hsplit
      _ = (d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240) := by
        rw [hd_s, hn_s]

  rw [hx]
  calc
    Real.sqrt (Real.sqrt u) ≤
        Real.sqrt (Real.sqrt ((d : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((31 : ℝ) / 60))) := hsqrt1
    _ = (d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240) := hrhs

/-- For `n, d > 0` and `τ ≥ 0`, with `σ = sigmaPaper p d τ n`:
`(xDenOf n σ)⁷ / n ≤ d^{7/20} n^{-23/240}`. -/
lemma xDenOf_pow_seven_div_n_sigmaPaper_le
    {p τ : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d) (hτ_nonneg : 0 ≤ τ) :
    (xDenOf n (Invariance.FKMW.sigmaPaper p d τ n)) ^ (7 : ℕ) / (n : ℝ) ≤
      (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240) := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_nonneg : 0 ≤ (n : ℝ) := hn_posR.le
  have hd_nonneg : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  set σ : ℝ := Invariance.FKMW.sigmaPaper p d τ n
  have hσ_pos : 0 < σ := Invariance.FKMW.sigmaPaper_pos (p := p) (τ := τ) (n := n) (d := d)
    hn_pos hd_pos hτ_nonneg
  have hx :
      xDenOf n σ ≤ (d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240) := by
    simpa [σ] using xDenOf_sigmaPaper_le_d_rpow_mul_n_rpow (p := p) (τ := τ) (n := n) (d := d)
      hn_pos hd_pos hτ_nonneg
  have hx_nonneg : 0 ≤ xDenOf n σ := xDenOf_nonneg n σ
  have hrhs_nonneg :
      0 ≤ (d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240) := by
    have hd' : 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_nonneg hd_nonneg _
    have hn' : 0 ≤ (n : ℝ) ^ ((31 : ℝ) / 240) := Real.rpow_nonneg hn_nonneg _
    exact mul_nonneg hd' hn'
  have hx7 :
      (xDenOf n σ) ^ (7 : ℕ) ≤ ((d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240)) ^ (7 : ℕ) := by
    exact pow_le_pow_of_le_left_of_nonneg hx_nonneg hx _
  have hn0 : 0 < (n : ℝ) := hn_posR
  have hdiv :
      (xDenOf n σ) ^ (7 : ℕ) / (n : ℝ) ≤
        (((d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240)) ^ (7 : ℕ)) / (n : ℝ) := by
    exact div_le_div_of_nonneg_right hx7 hn0.le
  refine le_trans hdiv ?_
  have hd7 :
      ((d : ℝ) ^ ((20 : ℝ)⁻¹)) ^ (7 : ℕ) = (d : ℝ) ^ ((7 : ℝ) / 20) := by
    have hnat :
        ((d : ℝ) ^ ((20 : ℝ)⁻¹)) ^ (7 : ℕ) =
          ((d : ℝ) ^ ((20 : ℝ)⁻¹)) ^ (7 : ℝ) := by
      simp
    have hmul :
        ((d : ℝ) ^ ((20 : ℝ)⁻¹)) ^ (7 : ℝ) = (d : ℝ) ^ (((20 : ℝ)⁻¹) * (7 : ℝ)) := by
      simpa using (Real.rpow_mul (hx := hd_nonneg) (x := (d : ℝ)) (y := ((20 : ℝ)⁻¹)) (z := (7 : ℝ))).symm
    have hexp : ((20 : ℝ)⁻¹) * (7 : ℝ) = (7 : ℝ) / 20 := by ring_nf
    calc
      ((d : ℝ) ^ ((20 : ℝ)⁻¹)) ^ (7 : ℕ) = ((d : ℝ) ^ ((20 : ℝ)⁻¹)) ^ (7 : ℝ) := hnat
      _ = (d : ℝ) ^ (((20 : ℝ)⁻¹) * (7 : ℝ)) := hmul
      _ = (d : ℝ) ^ ((7 : ℝ) / 20) := by rw [hexp]
  have hn7 :
      ((n : ℝ) ^ ((31 : ℝ) / 240)) ^ (7 : ℕ) = (n : ℝ) ^ ((217 : ℝ) / 240) := by
    have hnat : ((n : ℝ) ^ ((31 : ℝ) / 240)) ^ (7 : ℕ) =
        ((n : ℝ) ^ ((31 : ℝ) / 240)) ^ (7 : ℝ) := by
      simp
    have hmul :
        ((n : ℝ) ^ ((31 : ℝ) / 240)) ^ (7 : ℝ) = (n : ℝ) ^ (((31 : ℝ) / 240) * (7 : ℝ)) := by
      simpa using (Real.rpow_mul (hx := hn_nonneg) (x := (n : ℝ)) (y := ((31 : ℝ) / 240)) (z := (7 : ℝ))).symm
    have hexp : ((31 : ℝ) / 240) * (7 : ℝ) = (217 : ℝ) / 240 := by ring_nf
    simp [hnat, hmul, hexp]
  have hn_div :
      (n : ℝ) ^ ((217 : ℝ) / 240) / (n : ℝ) = (n : ℝ) ^ (-(23 : ℝ) / 240) := by
    have hn_inv :
        (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) := by
      have := (Real.rpow_neg (x := (n : ℝ)) (hx := hn_nonneg) (1 : ℝ))
      simpa using this.symm
    calc
      (n : ℝ) ^ ((217 : ℝ) / 240) / (n : ℝ)
          = (n : ℝ) ^ ((217 : ℝ) / 240) * (n : ℝ)⁻¹ := by simp [div_eq_mul_inv]
      _ = (n : ℝ) ^ ((217 : ℝ) / 240) * (n : ℝ) ^ (-(1 : ℝ)) := by simp [hn_inv]
      _ = (n : ℝ) ^ (((217 : ℝ) / 240) + (-(1 : ℝ))) := by
            simp [Real.rpow_add hn_posR]
      _ = (n : ℝ) ^ (-(23 : ℝ) / 240) := by ring_nf
  have hd_term_nonneg : 0 ≤ (d : ℝ) ^ ((1 : ℝ) / 20) := Real.rpow_nonneg hd_nonneg _
  have hn_term_nonneg : 0 ≤ (n : ℝ) ^ ((31 : ℝ) / 240) := Real.rpow_nonneg hn_nonneg _
  have hRHS :
      (((d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240)) ^ (7 : ℕ)) / (n : ℝ)
        = (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240) := by
    calc
      (((d : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((31 : ℝ) / 240)) ^ (7 : ℕ)) / (n : ℝ)
          =
          (((d : ℝ) ^ ((1 : ℝ) / 20)) ^ (7 : ℕ) * ((n : ℝ) ^ ((31 : ℝ) / 240)) ^ (7 : ℕ)) / (n : ℝ) := by
            simp [mul_pow]
      _ = ((d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ ((217 : ℝ) / 240)) / (n : ℝ) := by
            simp [hd7, hn7, one_div]
      _ = (d : ℝ) ^ ((7 : ℝ) / 20) * ((n : ℝ) ^ ((217 : ℝ) / 240) / (n : ℝ)) := by
            simp [mul_div_assoc]
      _ = (d : ℝ) ^ ((7 : ℝ) / 20) * (n : ℝ) ^ (-(23 : ℝ) / 240) := by
            simp [hn_div]
  exact le_of_eq hRHS

end

end

end

end Invariance.FKMW
